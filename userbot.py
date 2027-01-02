"""Юзербот на аккаунте с NFT: автодеп и выдача через MTProto."""
import asyncio
import logging
import os
import time

from telethon import errors, functions, types

from fg import make_client

SESSION = os.environ.get("USERBOT_SESSION", "").strip()
client = None


async def _load_peers(c):
    """Запоминает собеседников. Не get_dialogs(): он падает на папке архива этого сервера."""
    try:
        await c(functions.messages.GetDialogsRequest(
            offset_date=None, offset_id=0, offset_peer=types.InputPeerEmpty(), limit=100, hash=0))
    except Exception:
        logging.exception("юзербот: список диалогов не загружен")


async def _saved():
    offset = ""
    while True:
        page = await client(functions.payments.GetSavedStarGiftsRequest(
            peer=types.InputPeerSelf(), offset=offset, limit=100))
        for g in page.gifts:
            if isinstance(g.gift, types.StarGiftUnique) and g.msg_id:
                yield g
        offset = page.next_offset
        if not offset:
            return


def _model(gift):
    return next((a.name for a in gift.attributes
                 if isinstance(a, types.StarGiftAttributeModel)), "")


async def run(pool, credit_nft):
    """Раз в 15 секунд зачисляет новые NFT, присланные на аккаунт."""
    global client
    await pool.execute("INSERT INTO settings(key, value) VALUES('ub_since',$1) ON CONFLICT DO NOTHING",
                       str(int(time.time())))
    since = int(await pool.fetchval("SELECT value FROM settings WHERE key='ub_since'"))
    done = set()
    while True:
        try:
            if client is None or not client.is_connected():
                c = make_client(os.environ["FG_API_ID"], os.environ["FG_API_HASH"], SESSION)
                await c.connect()
                if not await c.is_user_authorized():
                    logging.error("юзербот: сессия не авторизована")
                    return
                await _load_peers(c)           # чтобы знать получателей по ID
                client = c
                logging.info("юзербот подключён")
            async for g in _saved():
                if g.msg_id in done or g.date.timestamp() < since:
                    continue
                msg = await client.get_messages(None, ids=g.msg_id)
                a = getattr(msg, "action", None)
                # только присланные другим: передача или перепродажа, не апгрейд и не выкуп
                if (msg and not msg.out and isinstance(msg.peer_id, types.PeerUser)
                        and isinstance(a, types.MessageActionStarGiftUnique) and not a.upgrade
                        and not getattr(a, "from_offer", False)
                        and (a.transferred or getattr(a, "resale_amount", None))):
                    await credit_nft(
                        {"from": {"id": msg.peer_id.user_id}, "message_id": g.msg_id},
                        {"gift": {"base_name": a.gift.title, "model": {"name": _model(a.gift)}},
                         "owned_gift_id": f"ub{g.msg_id}"})
                done.add(g.msg_id)
        except Exception:
            logging.exception("юзербот: проверка подарков")
        await asyncio.sleep(15)


async def transfer(uid, gift, prices, key, manual):
    """Передаёт NFT игроку. manual: исключение «ничего не отправлено»."""
    if client is None or not client.is_connected():
        raise manual("юзербот не подключён")
    try:
        found = [g async for g in _saved() if key(g.gift.title) == key(gift)
                 and (not g.can_transfer_at or g.can_transfer_at.timestamp() <= time.time())]
        if not found:
            raise manual(f"на аккаунте нет {gift}, доступного для передачи")
        # модель не важна: отдаём самую дешёвую из коллекции
        g = min(found, key=lambda x: prices.get(key(_model(x.gift)), float("inf")))
        try:
            to = await client.get_input_entity(types.PeerUser(uid))
        except ValueError:
            await _load_peers(client)
            try:
                to = await client.get_input_entity(types.PeerUser(uid))
            except ValueError:
                raise manual("игрок должен сначала написать аккаунту выдачи")
        item = types.InputSavedStarGiftUser(msg_id=g.msg_id)
        if g.transfer_stars:
            invoice = types.InputInvoiceStarGiftTransfer(stargift=item, to_id=to)
            form = await client(functions.payments.GetPaymentFormRequest(invoice=invoice))
            await client(functions.payments.SendStarsFormRequest(form_id=form.form_id, invoice=invoice))
        else:
            await client(functions.payments.TransferStarGiftRequest(stargift=item, to_id=to))
    except errors.RPCError as e:      # сервер отказал: ничего не ушло
        raise RuntimeError(str(e))
