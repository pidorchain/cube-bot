import asyncio
import csv
import hashlib
import io
import logging
import os
import re
from collections import defaultdict
from datetime import datetime, timezone
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode

import aiohttp
import asyncpg
from aiohttp import web
from aiogram import Bot, Dispatcher, F
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.filters import Command, CommandObject
from aiogram.types import (Message, CallbackQuery, BufferedInputFile, BotCommand,
                           InlineKeyboardMarkup, InlineKeyboardButton,
                           ReplyKeyboardMarkup, KeyboardButton)
from aiogram.webhook.aiohttp_server import SimpleRequestHandler, setup_application

logging.basicConfig(level=logging.INFO)


def clean_db_url(url: str) -> str:
    u = urlsplit(url)
    q = [(k, v) for k, v in parse_qsl(u.query) if k != "channel_binding"]
    return urlunsplit((u.scheme, u.netloc, u.path, urlencode(q), u.fragment))


TOKEN = os.environ["BOT_TOKEN"]
DATABASE_URL = clean_db_url(os.environ["DATABASE_URL"])
ADMIN_ID = int(os.environ.get("ADMIN_ID", "0"))
BASE_URL = os.environ.get("BASE_URL") or os.environ.get("RENDER_EXTERNAL_URL")
PORT = int(os.environ.get("PORT", "10000"))
WEBHOOK_PATH = "/webhook"
SECRET = hashlib.sha256(TOKEN.encode()).hexdigest()

# Crypto Pay (@CryptoBot). Тест: CRYPTO_PAY_HOST=https://testnet-pay.crypt.bot
CP_TOKEN = os.environ.get("CRYPTO_PAY_TOKEN")
CP_HOST = os.environ.get("CRYPTO_PAY_HOST", "https://pay.crypt.bot").rstrip("/")
CP_SECRET = (os.environ.get("CRYPTO_WEBHOOK_SECRET")
             or hashlib.sha256((TOKEN + ":cryptopay").encode()).hexdigest()[:32])
MIN_DEP, MAX_DEP = 1, 1000          # пополнение в долларах
DEP_AMOUNTS = (1, 5, 10, 25, 50)

RTP = 0.96          # возврат игрокам; 1 - RTP = преимущество заведения
MAX_MULT = 1000
MIN_BET_C, MAX_BET_C = 10, 10_000   # в центах: 0.10 $ .. 100 $

bot = Bot(TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
dp = Dispatcher()
pool: asyncpg.Pool = None


# ---------- тексты (ru / en) ----------
TXT = {
    "ru": {
        "welcome": "👋 Добро пожаловать! Кнопки управления внизу.",
        "main": "🏠 Главное меню",
        "play": "🎮 Играть", "wallet": "💰 Кошелёк", "bonus": "🎁 Бонус спин",
        "ref": "👥 Реф. программа", "checks": "🧾 Чеки", "top": "🏆 Топ",
        "settings": "⚙️ Настройки", "deposit": "📥 Пополнить", "withdraw": "📤 Вывести",
        "tx": "💼 Транзакции", "back": "< Назад",
        "r_bal": "💰 Баланс", "r_play": "🎮 Играть", "r_menu": "☰ Меню",
        "wallet_text": "👛 Баланс: {bal} $",
        "header": "🎮 Выберите исход игры, на который хотите сделать ставку!\n\n"
                  "➕ Ставка: {bet} $\n👛 Баланс: {bal} $",
        "settings_text": "⚙️ Настройки\n\nЯзык: Русский\nСтавка: {bet} $\n\n"
                         "Изменить ставку: напишите «ставка 0.5»",
        "lang_ok": "✅ Язык изменён",
        "soon": "Скоро будет доступно",
        "no_funds": "Недостаточно средств",
        "wait": "Дождитесь окончания броска",
        "win": "🎉 «{o}» — победа! +{p} $",
        "lose": "😔 «{o}» не сыграло. −{b} $",
        "err": "Ошибка, ставка возвращена",
        "bet_ok": "✅ Ставка: {b} $",
        "bet_range": "Ставка от {lo} до {hi} $",
        "bet_prompt": "Отправьте ставку, например: ставка 0.5\nТекущая ставка: {b} $",
        "tx_title": "💼 Последние транзакции (UTC)",
        "tx_empty": "Транзакций пока нет",
        "k_bet": "Ставка", "k_win": "Выигрыш", "k_give": "Пополнение", "k_refund": "Возврат",
        "one": "1 Бросок", "two": "2 Броска",
        "k_deposit": "Пополнение",
        "dep_title": "📥 Пополнение\n\nВыберите сумму или напишите: пополнить 15\n"
                     "От {lo} до {hi} $. Оплата криптовалютой через @CryptoBot, "
                     "зачисление в долларах.",
        "dep_invoice": "📥 Счёт на {a} $\n\nОплатите по кнопке ниже. Баланс пополнится "
                       "автоматически, счёт действует 1 час.",
        "pay_btn": "💳 Оплатить", "check_btn": "🔄 Проверить оплату",
        "dep_ok": "✅ Баланс пополнен на {a} $\n👛 Баланс: {bal} $",
        "dep_wait": "Оплата ещё не поступила", "dep_done": "Этот счёт уже зачислен",
        "dep_range": "Сумма от {lo} до {hi} $",
        "dep_err": "Не удалось создать счёт, попробуйте позже",
    },
    "en": {
        "welcome": "👋 Welcome! Controls are at the bottom.",
        "main": "🏠 Main menu",
        "play": "🎮 Play", "wallet": "💰 Wallet", "bonus": "🎁 Bonus spin",
        "ref": "👥 Referrals", "checks": "🧾 Checks", "top": "🏆 Top",
        "settings": "⚙️ Settings", "deposit": "📥 Deposit", "withdraw": "📤 Withdraw",
        "tx": "💼 Transactions", "back": "< Back",
        "r_bal": "💰 Balance", "r_play": "🎮 Play", "r_menu": "☰ Menu",
        "wallet_text": "👛 Balance: {bal} $",
        "header": "🎮 Choose the outcome you want to bet on!\n\n"
                  "➕ Stake: {bet} $\n👛 Balance: {bal} $",
        "settings_text": "⚙️ Settings\n\nLanguage: English\nStake: {bet} $\n\n"
                         "Change stake: write «stake 0.5»",
        "lang_ok": "✅ Language changed",
        "soon": "Coming soon",
        "no_funds": "Insufficient funds",
        "wait": "Wait for the throw to finish",
        "win": "🎉 «{o}» — you win! +{p} $",
        "lose": "😔 «{o}» did not hit. −{b} $",
        "err": "Error, stake refunded",
        "bet_ok": "✅ Stake: {b} $",
        "bet_range": "Stake from {lo} to {hi} $",
        "bet_prompt": "Send a stake, e.g.: stake 0.5\nCurrent stake: {b} $",
        "tx_title": "💼 Recent transactions (UTC)",
        "tx_empty": "No transactions yet",
        "k_bet": "Bet", "k_win": "Win", "k_give": "Deposit", "k_refund": "Refund",
        "one": "1 Throw", "two": "2 Throws",
        "k_deposit": "Deposit",
        "dep_title": "📥 Deposit\n\nChoose an amount or write: deposit 15\n"
                     "From {lo} to {hi} $. Pay with crypto via @CryptoBot, "
                     "credited in dollars.",
        "dep_invoice": "📥 Invoice for {a} $\n\nPay with the button below. Your balance is "
                       "credited automatically, the invoice is valid for 1 hour.",
        "pay_btn": "💳 Pay", "check_btn": "🔄 Check payment",
        "dep_ok": "✅ Balance topped up by {a} $\n👛 Balance: {bal} $",
        "dep_wait": "Payment not received yet", "dep_done": "This invoice is already credited",
        "dep_range": "Amount from {lo} to {hi} $",
        "dep_err": "Could not create an invoice, try again later",
    },
}


def T(lang, key, **kw):
    s = TXT.get(lang, TXT["ru"])[key]
    return s.format(**kw) if kw else s


ACTION_BY_TEXT = {TXT[l][k]: k for l in TXT for k in ("r_bal", "r_play", "r_menu")}


# ---------- игры и исходы ----------
# Для каждого исхода: значения dice.value, при которых ставка выигрывает.
# Проверьте соответствие картинкам командой /test и при необходимости поправьте.

def slot_syms(v):             # 1..64 -> три барабана, каждый 0..3
    n = v - 1                 # 0=BAR, 1=виноград, 2=лимон, 3=семёрка
    return (n % 4, n // 4 % 4, n // 16)


# name: (значения dice.value, множитель) — множители как в оригинале (скриншоты)
_RAW = {
    "dice": {"emoji": "🎲", "size": 6, "outcomes": {
        "Чётное": ({2, 4, 6}, 2), "Нечётное": ({1, 3, 5}, 2),
        "Больше (4-6)": ({4, 5, 6}, 2), "Меньше (1-3)": ({1, 2, 3}, 2),
        "Число 6": ({6}, 6), "Число 1": ({1}, 6),
    }},
    "soccer": {"emoji": "⚽", "size": 5, "outcomes": {
        "Гол в центр": ({3}, 5), "Гол в угол": ({4}, 5),
        "Гол от штанги": ({5}, 5), "Любой гол": ({3, 4, 5}, 1.66),
        "Удар об штангу": ({2, 5}, 2.5), "Промах": ({1, 2}, 2.5),
    }},
    "basket": {"emoji": "🏀", "size": 5, "outcomes": {
        "Чистый гол": ({4}, 5), "Прокрут": ({3, 5}, 2.5),
        "Застрял мяч": ({3}, 5), "Любой гол": ({4, 5}, 2.5),
        "Отскок": ({2}, 5), "Промах": ({1, 2, 3}, 1.66),
    }},
    "darts": {"emoji": "🎯", "size": 6, "wide": 3, "outcomes": {
        "Центр": ({6}, 6), "🔴 Сектор": ({2, 4}, 3),
        "Отскок": ({1}, 6), "⚪ Сектор": ({3, 5}, 3),
        "Любой сектор": ({2, 3, 4, 5}, 1.5),
        "🔴 Сектор или Центр": ({2, 4, 6}, 2),
        "⚪ Сектор или Отскок": ({1, 3, 5}, 2),
    }},
    "bowl": {"emoji": "🎳", "size": 6, "outcomes": {
        "Страйк": ({6}, 6), "Промах": ({1}, 6),
        "Сбито 1 / 6": ({2}, 6), "Сбито 3 / 6": ({3}, 6),
        "Сбито 4 / 6": ({4}, 6), "Сбито 5 / 6": ({5}, 6),
    }},
    "slots": {"emoji": "🎰", "size": 64, "wide": 2, "outcomes": {
        "3 Семёрки": ({64}, 64), "3 Лимона": ({43}, 64),
        "3 Винограда": ({22}, 64), "3 Бара": ({1}, 64),
        "Любая комбинация": ({1, 22, 43, 64}, 16),
        "Уникальные символы": ({v for v in range(1, 65)
                                if len(set(slot_syms(v))) == 3}, 2.66),
    }},
}
GAMES = {
    g: {**d,
        "outcomes": {n: v for n, (v, _) in d["outcomes"].items()},
        "mult": {n: m for n, (_, m) in d["outcomes"].items()}}
    for g, d in _RAW.items()
}


def mult(game, outcome, n):
    # 1 бросок: множитель как в списке; n бросков: должны выиграть все -> x**n
    return min(round(GAMES[game]["mult"][outcome] ** n, 2), MAX_MULT)


def fmt(cents: int) -> str:
    return f"{cents / 100:.2f}".rstrip("0").rstrip(".") if cents % 100 else str(cents // 100)


# ---------- база (деньги в центах) ----------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users(
    id BIGINT PRIMARY KEY,
    balance BIGINT NOT NULL DEFAULT 0 CHECK (balance >= 0),
    bet BIGINT NOT NULL DEFAULT 15
);
ALTER TABLE users ADD COLUMN IF NOT EXISTS lang TEXT NOT NULL DEFAULT 'ru';
CREATE TABLE IF NOT EXISTS tx(
    id BIGSERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    kind TEXT NOT NULL,
    amount BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS tx_user_idx ON tx(user_id, id DESC);
CREATE TABLE IF NOT EXISTS invoices(
    invoice_id BIGINT PRIMARY KEY,
    user_id BIGINT NOT NULL,
    amount BIGINT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    created TIMESTAMPTZ NOT NULL DEFAULT now(),
    paid_at TIMESTAMPTZ
);
"""


async def get_user(uid):
    return await pool.fetchrow(
        "INSERT INTO users(id) VALUES($1) "
        "ON CONFLICT(id) DO UPDATE SET id = EXCLUDED.id RETURNING balance, bet, lang", uid)


async def add_balance(uid, cents, kind):
    async with pool.acquire() as conn, conn.transaction():
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,$2,$3)",
                           uid, kind, cents)


async def try_take(uid, cents) -> bool:
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.execute(
            "UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1",
            cents, uid)
        if r != "UPDATE 1":
            return False        # атомарно: двойное списание невозможно
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'bet',$2)",
                           uid, -cents)
        return True


# ---------- интерфейс ----------
STATE = {}                       # uid -> {"game":..., "throws":...}
LOCKS = defaultdict(asyncio.Lock)


def st(uid):
    return STATE.setdefault(uid, {"game": "soccer", "throws": 1})


def reply_kb(lang):
    return ReplyKeyboardMarkup(
        keyboard=[[KeyboardButton(text=T(lang, "r_bal")),
                   KeyboardButton(text=T(lang, "r_play")),
                   KeyboardButton(text=T(lang, "r_menu"))]],
        resize_keyboard=True, is_persistent=True)


def ib(text, data):
    return InlineKeyboardButton(text=text, callback_data=data)


def main_kb(lang):
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "play"), "m:play"), ib(T(lang, "wallet"), "m:wallet")],
        [ib(T(lang, "bonus"), "soon"), ib(T(lang, "ref"), "soon")],
        [ib(T(lang, "checks"), "soon"), ib(T(lang, "top"), "soon")],
        [ib(T(lang, "settings"), "m:settings")],
    ])


def wallet_kb(lang):
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "deposit"), "m:deposit"), ib(T(lang, "withdraw"), "soon")],
        [ib(T(lang, "tx"), "m:tx")],
        [ib(T(lang, "back"), "m:main")],
    ])


def settings_kb(lang):
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib("🇷🇺 Русский" + (" ✓" if lang == "ru" else ""), "l:ru"),
         ib("🇺🇸 English" + (" ✓" if lang == "en" else ""), "l:en")],
        [ib(T(lang, "back"), "m:main")],
    ])


def game_kb(uid, lang):
    s = st(uid)
    g = GAMES[s["game"]]
    rows = [[ib(("✅" if k == s["game"] else "") + v["emoji"], f"g:{k}")
             for k, v in GAMES.items()]]
    rows.append([ib(("✅ " if s["throws"] == n else "") + T(lang, key), f"t:{n}")
                 for n, key in ((1, "one"), (2, "two"))])
    btns = [ib(f"{name} (x{mult(s['game'], name, s['throws']):g})", f"o:{i}")
            for i, name in enumerate(g["outcomes"])]
    wide = g.get("wide", 0)           # последние N кнопок — на всю ширину
    paired, singles = btns[:len(btns) - wide], btns[len(btns) - wide:]
    rows += [paired[i:i + 2] for i in range(0, len(paired), 2)]
    rows += [[b] for b in singles]
    rows.append([ib(T(lang, "back"), "m:main")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def show(ev, text, markup):
    """Callback -> редактируем сообщение, обычное сообщение -> новый ответ."""
    if isinstance(ev, CallbackQuery):
        try:
            await ev.message.edit_text(text, reply_markup=markup)
        except Exception:
            pass                  # "message is not modified"
        await ev.answer()
    else:
        await ev.answer(text, reply_markup=markup)


async def screen_main(ev, uid):
    u = await get_user(uid)
    await show(ev, T(u["lang"], "main"), main_kb(u["lang"]))


async def screen_game(ev, uid):
    u = await get_user(uid)
    text = T(u["lang"], "header", bet=fmt(u["bet"]), bal=fmt(u["balance"]))
    await show(ev, text, game_kb(uid, u["lang"]))


async def screen_wallet(ev, uid):
    u = await get_user(uid)
    await show(ev, T(u["lang"], "wallet_text", bal=fmt(u["balance"]), bet=fmt(u["bet"])),
               wallet_kb(u["lang"]))


async def screen_settings(ev, uid):
    u = await get_user(uid)
    await show(ev, T(u["lang"], "settings_text", bet=fmt(u["bet"])), settings_kb(u["lang"]))


async def screen_tx(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    rows = await pool.fetch("SELECT kind, amount, created FROM tx WHERE user_id=$1 "
                            "ORDER BY id DESC LIMIT 10", uid)
    if rows:
        lines = [f"{r['created']:%d.%m %H:%M}  {T(lang, 'k_' + r['kind'])}  "
                 f"{'+' if r['amount'] > 0 else '−'}{fmt(abs(r['amount']))} $" for r in rows]
        text = T(lang, "tx_title") + "\n\n" + "\n".join(lines)
    else:
        text = T(lang, "tx_empty")
    await show(ev, text, InlineKeyboardMarkup(
        inline_keyboard=[[ib(T(lang, "back"), "m:wallet")]]))


# ---------- команды и кнопки ----------
@dp.message(Command("start"))
async def cmd_start(m: Message):
    u = await get_user(m.from_user.id)
    await m.answer(T(u["lang"], "welcome"), reply_markup=reply_kb(u["lang"]))
    await screen_main(m, m.from_user.id)


@dp.message(Command("wallet"))
async def cmd_wallet(m: Message):
    await screen_wallet(m, m.from_user.id)


@dp.message(Command("game"))
async def cmd_game(m: Message):
    await screen_game(m, m.from_user.id)


@dp.message(Command("lang"))
async def cmd_lang(m: Message):
    await screen_settings(m, m.from_user.id)


@dp.message(F.text.in_(set(ACTION_BY_TEXT)))
async def reply_buttons(m: Message):
    action = ACTION_BY_TEXT[m.text]
    uid = m.from_user.id
    if action == "r_bal":
        await screen_wallet(m, uid)
    elif action == "r_play":
        await screen_game(m, uid)
    else:
        await screen_main(m, uid)


@dp.callback_query(F.data.startswith("m:"))
async def nav(c: CallbackQuery):
    uid = c.from_user.id
    where = c.data[2:]
    screens = {"main": screen_main, "play": screen_game, "wallet": screen_wallet,
               "settings": screen_settings, "tx": screen_tx,
               "deposit": screen_deposit}
    await screens[where](c, uid)


@dp.callback_query(F.data == "soon")
async def soon(c: CallbackQuery):
    u = await get_user(c.from_user.id)
    await c.answer(T(u["lang"], "soon"), show_alert=True)


@dp.callback_query(F.data.startswith("l:"))
async def set_lang(c: CallbackQuery):
    uid = c.from_user.id
    lang = c.data[2:]
    if lang not in TXT:
        return await c.answer()
    await get_user(uid)
    await pool.execute("UPDATE users SET lang=$1 WHERE id=$2", lang, uid)
    await screen_settings(c, uid)
    await c.message.answer(T(lang, "lang_ok"), reply_markup=reply_kb(lang))


@dp.callback_query(F.data.startswith(("g:", "t:")))
async def choose(c: CallbackQuery):
    uid = c.from_user.id
    kind, val = c.data.split(":")
    if kind == "g":
        st(uid)["game"] = val
    else:
        st(uid)["throws"] = int(val)
    await screen_game(c, uid)


# ---------- ставка ----------
NUM = re.compile(r"(\d+(?:[.,]\d{1,2})?)")


async def apply_bet(m: Message, raw: str):
    u = await get_user(m.from_user.id)
    lang = u["lang"]
    mt = NUM.search(raw or "")
    if not mt:
        return await m.answer(T(lang, "bet_prompt", b=fmt(u["bet"])))
    cents = round(float(mt.group(1).replace(",", ".")) * 100)
    if not MIN_BET_C <= cents <= MAX_BET_C:
        return await m.answer(T(lang, "bet_range", lo=fmt(MIN_BET_C), hi=fmt(MAX_BET_C)))
    await pool.execute("UPDATE users SET bet=$1 WHERE id=$2", cents, m.from_user.id)
    await m.answer(T(lang, "bet_ok", b=fmt(cents)))


@dp.message(Command("bet"))
async def cmd_bet(m: Message, command: CommandObject):
    await apply_bet(m, command.args or "")


@dp.message(F.text.regexp(r"(?i)^(ставка|stake|bet)(\s|$)"))
async def text_bet(m: Message):
    await apply_bet(m, re.sub(r"(?i)^(ставка|stake|bet)\s*", "", m.text))


@dp.message(F.text.regexp(r"^\d+([.,]\d{1,2})?$"))
async def bare_number(m: Message):
    await apply_bet(m, m.text)


# ---------- ставка на исход ----------
@dp.callback_query(F.data.startswith("o:"))
async def place_bet(c: CallbackQuery):
    uid = c.from_user.id
    s = st(uid)
    game = GAMES[s["game"]]
    name = list(game["outcomes"])[int(c.data[2:])]
    if LOCKS[uid].locked():
        u = await get_user(uid)
        return await c.answer(T(u["lang"], "wait"))
    async with LOCKS[uid]:
        u = await get_user(uid)
        lang, bet = u["lang"], u["bet"]
        if not await try_take(uid, bet):            # списываем ДО броска
            return await c.answer(T(lang, "no_funds"), show_alert=True)
        await c.answer()
        try:
            values = []
            for _ in range(s["throws"]):
                msg = await bot.send_dice(c.message.chat.id, emoji=game["emoji"])
                values.append(msg.dice.value)
            await asyncio.sleep(4.5)                # ждём анимацию
        except Exception:
            logging.exception("dice failed")
            await add_balance(uid, bet, "refund")   # сбой Telegram: возврат ставки
            return await bot.send_message(c.message.chat.id, T(lang, "err"))

        if all(v in game["outcomes"][name] for v in values):
            prize = round(bet * mult(s["game"], name, s["throws"]))
            await add_balance(uid, prize, "win")
            text = T(lang, "win", o=name, p=fmt(prize))
        else:
            text = T(lang, "lose", o=name, b=fmt(bet))
        u = await get_user(uid)
        await bot.send_message(
            c.message.chat.id,
            f"{text}\n\n" + T(lang, "header", bet=fmt(u["bet"]), bal=fmt(u["balance"])),
            reply_markup=game_kb(uid, lang))


# ---------- Crypto Pay (CryptoBot) ----------
http: aiohttp.ClientSession = None


async def cp_call(method, params=None):
    async with http.post(f"{CP_HOST}/api/{method}", json=params or {},
                         headers={"Crypto-Pay-API-Token": CP_TOKEN},
                         timeout=aiohttp.ClientTimeout(total=15)) as r:
        data = await r.json(content_type=None)
    if not data.get("ok"):
        raise RuntimeError(f"CryptoPay {method}: {data}")
    return data["result"]


def cp_items(res):
    return res.get("items", []) if isinstance(res, dict) else res


async def alert(ev, text):
    if isinstance(ev, CallbackQuery):
        await ev.answer(text, show_alert=True)
    else:
        await ev.answer(text)


async def screen_deposit(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    if not CP_TOKEN:
        return await alert(ev, T(lang, "soon"))
    btns = [ib(f"{a} $", f"d:{a}") for a in DEP_AMOUNTS]
    kb = InlineKeyboardMarkup(inline_keyboard=[btns[:3], btns[3:],
                                               [ib(T(lang, "back"), "m:wallet")]])
    await show(ev, T(lang, "dep_title", lo=MIN_DEP, hi=MAX_DEP), kb)


async def start_deposit(ev, uid, usd: float):
    u = await get_user(uid)
    lang = u["lang"]
    if not CP_TOKEN:
        return await alert(ev, T(lang, "soon"))
    if not MIN_DEP <= usd <= MAX_DEP:
        return await alert(ev, T(lang, "dep_range", lo=MIN_DEP, hi=MAX_DEP))
    cents = round(usd * 100)
    try:
        inv = await cp_call("createInvoice", {
            "currency_type": "fiat", "fiat": "USD", "amount": f"{usd:.2f}",
            "description": "Balance top-up", "payload": str(uid),
            "expires_in": 3600, "allow_comments": False, "allow_anonymous": True})
        await pool.execute("INSERT INTO invoices(invoice_id, user_id, amount) "
                           "VALUES($1,$2,$3)", inv["invoice_id"], uid, cents)
    except Exception:
        logging.exception("createInvoice failed")
        return await alert(ev, T(lang, "dep_err"))
    url = inv.get("bot_invoice_url") or inv.get("pay_url")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=T(lang, "pay_btn"), url=url)],
        [ib(T(lang, "check_btn"), f"chk:{inv['invoice_id']}")],
        [ib(T(lang, "back"), "m:wallet")]])
    await show(ev, T(lang, "dep_invoice", a=fmt(cents)), kb)


async def settle(invoice_id: int, inv: dict = None) -> bool:
    """Зачисляет оплаченный счёт. Статус всегда сверяется с API Crypto Pay
    нашим токеном, поэтому подделать вебхук нельзя. Идемпотентно."""
    row = await pool.fetchrow(
        "SELECT user_id, amount, status FROM invoices WHERE invoice_id=$1", invoice_id)
    if not row or row["status"] != "pending":
        return False
    if inv is None:
        items = cp_items(await cp_call("getInvoices", {"invoice_ids": str(invoice_id)}))
        inv = next((i for i in items if i.get("invoice_id") == invoice_id), None)
    if not inv:
        return False
    if inv.get("status") == "expired":
        await pool.execute("UPDATE invoices SET status='expired' "
                           "WHERE invoice_id=$1 AND status='pending'", invoice_id)
        return False
    if inv.get("status") != "paid":
        return False
    uid, cents = row["user_id"], row["amount"]       # сумму берём из нашей БД
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.execute("UPDATE invoices SET status='paid', paid_at=now() "
                               "WHERE invoice_id=$1 AND status='pending'", invoice_id)
        if r != "UPDATE 1":
            return False
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'deposit',$2)",
                           uid, cents)
    u = await get_user(uid)
    try:
        await bot.send_message(uid, T(u["lang"], "dep_ok", a=fmt(cents), bal=fmt(u["balance"])))
    except Exception:
        logging.exception("deposit notify failed")
    return True


async def cp_poll_loop():
    """Запасной вариант на случай пропущенного вебхука."""
    while True:
        await asyncio.sleep(30)
        try:
            rows = await pool.fetch("SELECT invoice_id FROM invoices WHERE status='pending' "
                                    "AND created > now() - interval '3 days'")
            if not rows:
                continue
            ids = ",".join(str(r["invoice_id"]) for r in rows)
            items = cp_items(await cp_call("getInvoices", {"invoice_ids": ids, "count": 1000}))
            for inv in items:
                if inv.get("status") in ("paid", "expired"):
                    await settle(inv["invoice_id"], inv)
        except Exception:
            logging.exception("cp poll")


async def cp_webhook(request: web.Request):
    try:
        data = await request.json()
        if data.get("update_type") == "invoice_paid":
            await settle(int((data.get("payload") or {})["invoice_id"]))
    except Exception:
        logging.exception("cp webhook")
    return web.Response(text="ok")


@dp.callback_query(F.data.startswith("d:"))
async def cb_deposit(c: CallbackQuery):
    await start_deposit(c, c.from_user.id, float(c.data[2:]))


@dp.message(F.text.regexp(r"(?i)^(пополнить|deposit)$"))
async def text_deposit_menu(m: Message):
    await screen_deposit(m, m.from_user.id)


@dp.message(F.text.regexp(r"(?i)^(пополнить|deposit)\s+\d+([.,]\d{1,2})?$"))
async def text_deposit(m: Message):
    await start_deposit(m, m.from_user.id, float(NUM.search(m.text).group(1).replace(",", ".")))


@dp.callback_query(F.data.startswith("chk:"))
async def cb_check(c: CallbackQuery):
    uid = c.from_user.id
    inv_id = int(c.data[4:])
    u = await get_user(uid)
    lang = u["lang"]
    row = await pool.fetchrow("SELECT user_id, status FROM invoices WHERE invoice_id=$1", inv_id)
    if not row or row["user_id"] != uid:
        return await c.answer()
    if row["status"] == "paid":
        return await c.answer(T(lang, "dep_done"), show_alert=True)
    try:
        ok = await settle(inv_id)
    except Exception:
        logging.exception("check failed")
        return await c.answer(T(lang, "dep_err"), show_alert=True)
    if ok:
        await c.answer()
    else:
        await c.answer(T(lang, "dep_wait"), show_alert=True)


@dp.message(Command("cpurl"))
async def cpurl(m: Message):
    """Админ: адрес вебхука для настроек Crypto Pay."""
    if m.from_user.id == ADMIN_ID:
        await m.answer(f"{BASE_URL}/cryptopay/{CP_SECRET}", parse_mode=None)


# ---------- служебные команды (админ) ----------
@dp.message(Command("test"))
async def test(m: Message, command: CommandObject):
    """/test ⚽ — бросок + значение value (для сопоставления с анимацией)."""
    emoji = (command.args or "⚽").strip()
    d = await m.answer_dice(emoji=emoji)
    await asyncio.sleep(4.5)
    await m.answer(f"{emoji} value = {d.dice.value}")


@dp.message(Command("give"))
async def give(m: Message, command: CommandObject):
    """/give 10 — тестовое пополнение, только для ADMIN_ID."""
    if m.from_user.id != ADMIN_ID:
        return
    await get_user(m.from_user.id)
    await add_balance(m.from_user.id, round(float(command.args or 0) * 100), "give")
    await m.answer("ok")


# ---------- бэкапы ----------
async def send_backup():
    rows = await pool.fetch("SELECT id, balance, bet FROM users ORDER BY id")
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["id", "balance", "bet"])
    for r in rows:
        w.writerow([r["id"], r["balance"], r["bet"]])
    name = f"users_{datetime.now(timezone.utc):%Y%m%d_%H%M}.csv"
    await bot.send_document(ADMIN_ID, BufferedInputFile(buf.getvalue().encode(), name),
                            caption=f"backup, пользователей: {len(rows)}")


async def backup_loop():
    while True:
        await asyncio.sleep(6 * 3600)           # каждые 6 часов
        try:
            await send_backup()
        except Exception:
            logging.exception("backup failed")


@dp.message(Command("backup"))
async def backup_cmd(m: Message):
    """/backup — прислать CSV с балансами прямо сейчас (делайте перед деплоем)."""
    if m.from_user.id == ADMIN_ID:
        await send_backup()


@dp.message(F.document, F.caption == "/restore")
async def restore(m: Message):
    """Отправьте боту CSV-бэкап с подписью /restore — балансы вернутся."""
    if m.from_user.id != ADMIN_ID:
        return
    data = (await bot.download(m.document)).read().decode()
    async with pool.acquire() as conn, conn.transaction():
        for r in csv.DictReader(io.StringIO(data)):
            await conn.execute(
                "INSERT INTO users(id, balance, bet) VALUES($1,$2,$3) "
                "ON CONFLICT(id) DO UPDATE SET balance=EXCLUDED.balance, bet=EXCLUDED.bet",
                int(r["id"]), int(r["balance"]), int(r["bet"]))
    await m.answer("Восстановлено")


@dp.message(F.entities.func(lambda es: any(e.type == "custom_emoji" for e in es)))
async def emoji_ids(m: Message):
    """Пришлите боту премиум-эмодзи — он ответит его ID (для <tg-emoji> и кнопок)."""
    await m.answer("\n".join(e.custom_emoji_id for e in m.entities
                             if e.type == "custom_emoji"), parse_mode=None)


# ---------- запуск (webhook) ----------
COMMANDS = {
    "ru": [BotCommand(command="start", description="Главное меню"),
           BotCommand(command="wallet", description="Кошелек"),
           BotCommand(command="game", description="Список игр"),
           BotCommand(command="bet", description="Изменить ставку"),
           BotCommand(command="lang", description="Сменить язык")],
    "en": [BotCommand(command="start", description="Main menu"),
           BotCommand(command="wallet", description="Wallet"),
           BotCommand(command="game", description="Games"),
           BotCommand(command="bet", description="Change stake"),
           BotCommand(command="lang", description="Change language")],
}


async def on_startup(app: web.Application):
    global pool, http
    pool = await asyncpg.create_pool(DATABASE_URL, min_size=1, max_size=5,
                                     statement_cache_size=0)
    await pool.execute(SCHEMA)
    http = aiohttp.ClientSession()
    await bot.set_my_commands(COMMANDS["ru"])                      # по умолчанию
    await bot.set_my_commands(COMMANDS["en"], language_code="en")
    await bot.set_webhook(f"{BASE_URL}{WEBHOOK_PATH}", secret_token=SECRET,
                          allowed_updates=dp.resolve_used_update_types())
    logging.info("Webhook set: %s%s", BASE_URL, WEBHOOK_PATH)
    app["backup_task"] = asyncio.create_task(backup_loop())
    if CP_TOKEN:
        app["cp_task"] = asyncio.create_task(cp_poll_loop())


async def on_shutdown(app: web.Application):
    app["backup_task"].cancel()
    if "cp_task" in app:
        app["cp_task"].cancel()
    await http.close()
    await bot.session.close()
    await pool.close()


def main():
    app = web.Application()
    app.router.add_get("/", lambda r: web.Response(text="ok"))   # health check
    app.router.add_post(f"/cryptopay/{CP_SECRET}", cp_webhook)
    SimpleRequestHandler(dispatcher=dp, bot=bot, secret_token=SECRET).register(
        app, path=WEBHOOK_PATH)
    setup_application(app, dp, bot=bot)
    app.on_startup.append(on_startup)
    app.on_shutdown.append(on_shutdown)
    web.run_app(app, host="0.0.0.0", port=PORT)


if __name__ == "__main__":
    main()
