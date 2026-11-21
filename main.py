import asyncio
import hashlib
import logging
import os
from collections import defaultdict

import asyncpg
from aiohttp import web
from aiogram import Bot, Dispatcher, F
from aiogram.filters import Command, CommandObject
from aiogram.types import (Message, CallbackQuery,
                           InlineKeyboardMarkup, InlineKeyboardButton)
from aiogram.webhook.aiohttp_server import SimpleRequestHandler, setup_application

logging.basicConfig(level=logging.INFO)

TOKEN = os.environ["BOT_TOKEN"]
DATABASE_URL = os.environ["DATABASE_URL"]
ADMIN_ID = int(os.environ.get("ADMIN_ID", "0"))
BASE_URL = os.environ.get("BASE_URL") or os.environ.get("RENDER_EXTERNAL_URL")
PORT = int(os.environ.get("PORT", "10000"))
WEBHOOK_PATH = "/webhook"
# секрет вебхука выводится из токена (Telegram принимает только [A-Za-z0-9_-])
SECRET = hashlib.sha256(TOKEN.encode()).hexdigest()

RTP = 0.96          # возврат игрокам; 1 - RTP = преимущество заведения
MAX_MULT = 1000
MIN_BET_C, MAX_BET_C = 10, 10_000   # в центах: 0.10 $ .. 100 $

bot = Bot(TOKEN)
dp = Dispatcher()
pool: asyncpg.Pool = None  # создаётся при старте


# ---------- игры и исходы ----------
# Для каждого исхода: значения dice.value, при которых ставка выигрывает.
# Проверьте соответствие картинкам командой /test (см. README) и при
# необходимости поправьте цифры.

def slot_syms(v):             # 1..64 -> три барабана, каждый 0..3
    n = v - 1                 # 0=BAR, 1=виноград, 2=лимон, 3=семёрка
    return (n % 4, n // 4 % 4, n // 16)


GAMES = {
    "dice": {"emoji": "🎲", "size": 6, "outcomes": {
        "Чётное": {2, 4, 6}, "Нечётное": {1, 3, 5},
        "Больше (4-6)": {4, 5, 6}, "Меньше (1-3)": {1, 2, 3},
        "Число 6": {6}, "Число 1": {1},
    }},
    "soccer": {"emoji": "⚽", "size": 5, "outcomes": {
        "Гол в центр": {3}, "Гол в угол": {4}, "Гол от штанги": {5},
        "Любой гол": {3, 4, 5}, "Удар об штангу": {2}, "Промах": {1},
    }},
    "basket": {"emoji": "🏀", "size": 5, "outcomes": {
        "Чистый гол": {4}, "Прокрут": {5}, "Застрял мяч": {3},
        "Любой гол": {4, 5}, "Отскок": {2}, "Промах": {1, 2, 3},
    }},
    "darts": {"emoji": "🎯", "size": 6, "outcomes": {
        "Центр": {6}, "Отскок": {1},
        "Красный сектор": {2, 4}, "Белый сектор": {3, 5},
        "Любой сектор": {2, 3, 4, 5},
        "Красный сектор или центр": {2, 4, 6},
        "Белый сектор или отскок": {1, 3, 5},
    }},
    "bowl": {"emoji": "🎳", "size": 6, "outcomes": {
        "Страйк": {6}, "Промах": {1}, "Сбито 1/6": {2},
        "Сбито 3/6": {3}, "Сбито 4/6": {4}, "Сбито 5/6": {5},
    }},
    "slots": {"emoji": "🎰", "size": 64, "outcomes": {
        "3 Семёрки": {64}, "3 Лимона": {43}, "3 Винограда": {22}, "3 Бара": {1},
        "Любая комбинация": {1, 22, 43, 64},
        "Уникальные символы": {v for v in range(1, 65) if len(set(slot_syms(v))) == 3},
    }},
}


def mult(game, outcome, n):
    p = len(GAMES[game]["outcomes"][outcome]) / GAMES[game]["size"]
    return min(round(RTP / p ** n, 2), MAX_MULT)   # при n бросках выиграть должны все


def fmt(cents: int) -> str:
    return f"{cents / 100:.2f}".rstrip("0").rstrip(".") if cents % 100 else str(cents // 100)


# ---------- база (деньги хранятся в центах) ----------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users(
    id BIGINT PRIMARY KEY,
    balance BIGINT NOT NULL DEFAULT 0 CHECK (balance >= 0),
    bet BIGINT NOT NULL DEFAULT 15
);
"""


async def get_user(uid):
    row = await pool.fetchrow(
        "INSERT INTO users(id) VALUES($1) "
        "ON CONFLICT(id) DO UPDATE SET id = EXCLUDED.id RETURNING balance, bet", uid)
    return row["balance"], row["bet"]


async def add_balance(uid, cents):
    await pool.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)


async def try_take(uid, cents) -> bool:
    r = await pool.execute(
        "UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1", cents, uid)
    return r == "UPDATE 1"      # атомарно: двойное списание невозможно


# ---------- интерфейс ----------
STATE = {}                       # uid -> {"game":..., "throws":...}
LOCKS = defaultdict(asyncio.Lock)


def st(uid):
    return STATE.setdefault(uid, {"game": "soccer", "throws": 1})


async def header(uid):
    bal, bet = await get_user(uid)
    return ("🎮 Выберите исход игры, на который хотите сделать ставку!\n\n"
            f"➕ Ставка: {fmt(bet)} $\n👛 Баланс: {fmt(bal)} $")


def kb(uid):
    s = st(uid)
    g = GAMES[s["game"]]
    rows = [[InlineKeyboardButton(
        text=("✅" if k == s["game"] else "") + v["emoji"], callback_data=f"g:{k}")
        for k, v in GAMES.items()]]
    rows.append([InlineKeyboardButton(
        text=("✅ " if s["throws"] == n else "") + t, callback_data=f"t:{n}")
        for n, t in ((1, "1 Бросок"), (2, "2 Броска"))])
    btns = [InlineKeyboardButton(text=f"{name} (x{mult(s['game'], name, s['throws'])})",
                                 callback_data=f"o:{i}")
            for i, name in enumerate(g["outcomes"])]
    rows += [btns[i:i + 2] for i in range(0, len(btns), 2)]
    return InlineKeyboardMarkup(inline_keyboard=rows)


@dp.message(Command("start"))
@dp.message(F.text == "Играть")
async def menu(m: Message):
    uid = m.from_user.id
    await m.answer(await header(uid), reply_markup=kb(uid))


@dp.callback_query(F.data.startswith(("g:", "t:")))
async def choose(c: CallbackQuery):
    uid = c.from_user.id
    kind, val = c.data.split(":")
    if kind == "g":
        st(uid)["game"] = val
    else:
        st(uid)["throws"] = int(val)
    try:
        await c.message.edit_text(await header(uid), reply_markup=kb(uid))
    except Exception:
        pass                      # "message is not modified"
    await c.answer()


@dp.message(F.text.regexp(r"^\d+([.,]\d{1,2})?$"))
async def set_bet(m: Message):
    cents = round(float(m.text.replace(",", ".")) * 100)
    if not MIN_BET_C <= cents <= MAX_BET_C:
        return await m.answer(f"Ставка от {fmt(MIN_BET_C)} до {fmt(MAX_BET_C)} $")
    await get_user(m.from_user.id)
    await pool.execute("UPDATE users SET bet=$1 WHERE id=$2", cents, m.from_user.id)
    await m.answer(f"Ставка: {fmt(cents)} $")


@dp.callback_query(F.data.startswith("o:"))
async def place_bet(c: CallbackQuery):
    uid = c.from_user.id
    s = st(uid)
    game = GAMES[s["game"]]
    name = list(game["outcomes"])[int(c.data[2:])]
    if LOCKS[uid].locked():
        return await c.answer("Дождитесь окончания броска")
    async with LOCKS[uid]:
        _, bet = await get_user(uid)
        if not await try_take(uid, bet):            # списываем ДО броска
            return await c.answer("Недостаточно средств", show_alert=True)
        await c.answer()
        try:
            values = []
            for _ in range(s["throws"]):
                msg = await bot.send_dice(c.message.chat.id, emoji=game["emoji"])
                values.append(msg.dice.value)
            await asyncio.sleep(4.5)                # ждём анимацию
        except Exception:
            logging.exception("dice failed")
            await add_balance(uid, bet)             # сбой Telegram: возврат ставки
            return await bot.send_message(c.message.chat.id, "Ошибка, ставка возвращена")

        if all(v in game["outcomes"][name] for v in values):
            prize = round(bet * mult(s["game"], name, s["throws"]))
            await add_balance(uid, prize)
            text = f"🎉 «{name}» — победа! +{fmt(prize)} $"
        else:
            text = f"😔 «{name}» не сыграло. −{fmt(bet)} $"
        await bot.send_message(c.message.chat.id, f"{text}\n\n{await header(uid)}",
                               reply_markup=kb(uid))


# ---------- служебные команды ----------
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
    await add_balance(m.from_user.id, round(float(command.args or 0) * 100))
    await m.answer("ok")


# ---------- запуск (webhook) ----------
async def on_startup(app: web.Application):
    global pool
    pool = await asyncpg.create_pool(DATABASE_URL, min_size=1, max_size=5)
    await pool.execute(SCHEMA)
    await bot.set_webhook(f"{BASE_URL}{WEBHOOK_PATH}", secret_token=SECRET,
                          allowed_updates=dp.resolve_used_update_types())
    logging.info("Webhook set: %s%s", BASE_URL, WEBHOOK_PATH)


async def on_shutdown(app: web.Application):
    await bot.session.close()
    await pool.close()


def main():
    app = web.Application()
    app.router.add_get("/", lambda r: web.Response(text="ok"))   # health check
    SimpleRequestHandler(dispatcher=dp, bot=bot, secret_token=SECRET).register(
        app, path=WEBHOOK_PATH)
    setup_application(app, dp, bot=bot)
    app.on_startup.append(on_startup)
    app.on_shutdown.append(on_shutdown)
    web.run_app(app, host="0.0.0.0", port=PORT)


if __name__ == "__main__":
    main()
