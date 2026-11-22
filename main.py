import asyncio
import csv
import html
import hashlib
import io
import logging
import os
import re
import secrets
from collections import defaultdict
from functools import lru_cache
from itertools import product
import time
from datetime import datetime, timedelta, timezone
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode, quote

import aiohttp
import asyncpg
from aiohttp import web
from aiogram import Bot, Dispatcher, F, BaseMiddleware
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramRetryAfter
from aiogram.filters import Command, CommandObject
from aiogram.types import (Message, CallbackQuery, ChatMemberUpdated, Update, BufferedInputFile, BotCommand,
                           InlineQuery, InlineQueryResultArticle, InputTextMessageContent,
                           InlineQueryResultsButton,
                           InlineKeyboardMarkup, InlineKeyboardButton,
                           ReplyKeyboardMarkup, KeyboardButton,
                           LabeledPrice, PreCheckoutQuery)
from aiogram.webhook.aiohttp_server import SimpleRequestHandler, setup_application
try:
    from aiogram.types import CopyTextButton
except ImportError:                       # старый aiogram: кнопка пришлёт ссылку сообщением
    CopyTextButton = None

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
# Ссылка на канал для главного меню (необязательно)
ALERTS_URL = os.environ.get("ALERTS_URL", "")
# Канал «Прямой эфир ставок»: LIVE_CHANNEL — @username или -100..., бот должен быть админом канала.
# LIVE_URL — публичная ссылка на канал для кнопки в меню (необязательно).
LIVE_CHANNEL = os.environ.get("LIVE_CHANNEL", "").strip()
if LIVE_CHANNEL.lstrip("-").isdigit():
    LIVE_CHANNEL = int(LIVE_CHANNEL)
LIVE_URL = os.environ.get("LIVE_URL", "").strip()
# Лимиты под размер банка (в центах). Меняются переменными окружения на Render.
MAX_WIN_C = int(os.environ.get("MAX_WIN_C", "200"))    # макс. чистый выигрыш за ставку (2 $)
MIN_WD_C = int(os.environ.get("MIN_WD_C", "100"))      # минимальный вывод (1 $)
# Обязательная подписка: REQUIRED_CHANNEL — @username или -100..., бот должен быть админом канала.
# SUB_URL — ссылка для кнопки «Подписаться» (для @username подставится сама).
REQUIRED_CHANNEL = os.environ.get("REQUIRED_CHANNEL", "").strip()
if REQUIRED_CHANNEL.lstrip("-").isdigit():
    REQUIRED_CHANNEL = int(REQUIRED_CHANNEL)
SUB_URL = os.environ.get("SUB_URL", "").strip() or (
    f"https://t.me/{REQUIRED_CHANNEL[1:]}"
    if isinstance(REQUIRED_CHANNEL, str) and REQUIRED_CHANNEL.startswith("@") else "")
MIN_DEP, MAX_DEP = 1, 1000          # пополнение в долларах
DEP_AMOUNTS = (1, 5, 10, 25, 50)
# Пополнение Telegram Stars (XTR): курс 10 ⭐ = 50 $ -> 1 ⭐ = 500 центов. Меняется переменной STAR_C.
STAR_C = int(os.environ.get("STAR_C", "500"))
STAR_PACKS = (1, 2, 5, 10, 20)
STAR_MAX = max(1, MAX_DEP * 100 // STAR_C)         # потолок за один счёт (в звёздах)

# Рейкбек: оценочная прибыль казино = 5% оборота, игроку возвращается 15% от неё
# (как в видео: оборот 11.59 $ -> доступно 0.09 $). Копится в 1/10000 цента.
EDGE_EST, RB_PCT = 0.05, 0.15
RB_UNITS_PER_CENT = round(EDGE_EST * RB_PCT * 10000)      # 75 на каждый цент ставки
RB_UNIT = 10000
CHECK_MIN_C, CHECK_MAX_C, CHECK_MAX_N = 10, 100_000, 1000   # центы за активацию, макс. активаций
REF_PCT = 0.50                    # доля реферера от оценочной прибыли казино
REF_UNITS_PER_CENT = round(EDGE_EST * REF_PCT * 10000)    # 250 на каждый цент ставки

RTP = 0.96          # возврат игрокам; 1 - RTP = преимущество заведения
MAX_MULT = float(os.environ.get("MAX_MULT", "20"))   # потолок множителя выигрыша (xN)
COMMISSION = 0.15   # комиссия с каждого выигрыша (от суммы выплаты)
MIN_BET_C = 10                                          # 0.10 $
MAX_BET_C = int(os.environ.get("MAX_BET_C", "1000"))   # макс. ставка, по умолчанию 10 $

bot = Bot(TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
dp = Dispatcher()
pool: asyncpg.Pool = None


# ---------- тексты (ru / en) ----------
TXT = {
    "ru": {
        "welcome": "👋 Добро пожаловать! Кнопки управления внизу.",
        "main": "🎰 Канал, где публикуются крупные ставки, депозиты и выводы{alerts}\n\n"
                "🧑‍💼 Появилась возможность добавлять дилеров в чат для комфортной игры!",
        "play": "🎮 Играть", "wallet": "💰 Кошелёк", "bonus": "Бонус спин",
        "ref": "Реф. программа", "checks": "Чеки", "top": "Топ",
        "earn": "Заработать на чате", "vip": "VIP клуб",
        "profile": "Профиль",
        "profile_text": "👤 Имя: {name}\n🆔 Ваш ID: <code>{id}</code>\n🕒 Регистрация: {reg}\n\n"
                        "💰 Баланс: {bal} $\n📊 Оборот: {turn} $\n🎁 Бонусов выдано: {bonus} $\n\n"
                        "📥 Пополнений: {dep} $\n📤 Выводов: {wd} $",
        "vip_home": "Ранг - {icon} {name}\n\nВаш VIP прогресс - {pct}%\n{bar}\n\n"
                    "{icon} {name} → {nicon} {nname}\n\n"
                    "📊 Оборот: {turn} $\n🔼 До след. ранга: {left} $",
        "vip_max": "Ранг - {icon} {name}\n\nВы достигли максимального ранга!\n\n📊 Оборот: {turn} $",
        "vip_card": "Ранг - {icon} {name}\n\n📊 Необходимый оборот: {need} $\n\n"
                    "✅ Рейкбек\n✅ Награда до {reward}$\n✅ Релоад на {reload} дн.\n"
                    "✅ Еженедельный бонус\n{monthly} Ежемесячный бонус",
        "rb_btn": "Рейкбек", "reload_btn": "Релоад", "weekly_btn": "Еженедельный",
        "monthly_btn": "Ежемесячный", "more_btn": "Подробнее",
        "locked": "Этот бонус открывается на ранге — {rank}",
        "rb_text": "💸 Рейкбек — бонус, который моментально возвращает часть ставки игроку.\n\n"
                   "💵 Доступно: {a} $",
        "rb_claim": "Забрать {a}$", "rb_none": "Пока нечего забирать",
        "rb_got": "✅ Получено {a} $",
        "vip_more": "💰 Возвращай 40% с каждой ставки от оборота в виде бонусов!\n\n"
                    "Рейкбек - 15%\nРелоад за ранг - 10%\nНаграда за ранг - 5%\n"
                    "Еженедельный бонус - 7%\nЕжемесячный бонус - 3%\n\n"
                    "<b>Пример:</b> <i>игрок сделал 100$ оборота, комиссия за выигрыш 5%, "
                    "казино заработало 5$. От этой прибыли бонусами вернётся 2$ (40%)</i>",
        "k_rakeback": "Рейкбек", "k_refbonus": "Реф. доход",
        "k_take": "Списание", "k_check_out": "Создан чек", "k_check_in": "Чек", "k_check_back": "Возврат чека",
        "checks_text": "🧾 Создайте чек или мульти-чек для мгновенной отправки средств "
                       "любому игроку или группе пользователей.\n\n"
                       "🔗 В каждый чек прошита реф. ссылка, при активации новым игроком "
                       "он станет вашим рефералом.",
        "ck_create": "Создать чек", "ck_chat": "Создать из чата", "ck_mine": "Мои чеки",
        "ck_ask_amount": "🧾 Отправьте сумму одной активации (от {lo} до {hi} $), например: 5",
        "ck_ask_count": "💵 {a} $ за активацию.\n\nСколько активаций? Выберите или отправьте "
                        "число (1–{mx}). 1 — обычный чек, больше — мульти-чек.",
        "ck_bad": "Некорректное значение, попробуйте ещё раз",
        "ck_cancel": "Отмена",
        "ck_done": "✅ Чек создан!\n\n💵 {a} $ × {n} = {tot} $\n\n🔗 Ссылка:\n<code>{link}</code>",
        "ck_view": "🧾 Чек\n\n💵 {a} $ × {n} = {tot} $\n✅ Активировано: {u}/{n}\n"
                   "📌 Статус: {st}\n\n🔗 Ссылка:\n<code>{link}</code>",
        "ck_st_active": "активен", "ck_st_done": "использован", "ck_st_revoked": "отозван",
        "ck_share": "Поделиться", "ck_revoke": "Отозвать чек",
        "ck_revoked": "✅ Чек отозван, возвращено {a} $",
        "ck_list_empty": "У вас пока нет чеков", "ck_list_title": "🧾 Ваши чеки",
        "ck_ok": "✅ Чек активирован! +{a} $\n👛 Баланс: {bal} $",
        "ck_used": "Вы уже активировали этот чек", "ck_gone": "Чек недействителен или закончился",
        "ck_own": "Нельзя активировать свой чек",
        "ck_creator_note": "🧾 Ваш чек активирован ({u}/{n}).",
        "ck_msg": "🧾 Чек на {a} $. Нажмите кнопку, чтобы получить.",
        "ck_get": "Получить {a} $", "ck_inline_none": "Нет активных чеков — создайте в боте",
        "top_choose": "🏆 Выберите категорию топа",
        "top_players": "Топ игроков", "top_chats": "Топ чатов",
        "p_all": "За всё время", "p_today": "За сегодня", "p_yday": "Вчера",
        "p_week": "Неделя", "p_month": "Месяц",
        "pt_all": "всё время", "pt_today": "сегодня", "pt_yday": "вчера",
        "pt_week": "неделю", "pt_month": "месяц",
        "top_title": "⭐ Топ игроков по обороту за «{p}»",
        "top_upd": "Обновление каждые 5 мин. UTC+0",
        "top_you": "👤 Ваш оборот: {t} $, место в топе: {n}",
        "top_empty": "Пока никого нет", "top_anon": "Аноним",
        "ref_text": "🤝 Зарабатывайте 50% с каждой ставки от прибыли казино!\n\n"
                    "🔗 Ваша реф. ссылка:\n<code>{link}</code>\n\n"
                    "👥 Приглашено: {n}\n💰 Общий доход: {total} $\n💵 Доступно: {avail} $",
        "ref_invite": "Отправить приглашение", "ref_copy": "Копировать реф. ссылку",
        "ref_list": "Список игроков", "ref_claim": "Забрать {a}$",
        "ref_invite_text": "Играй в кубики со мной!",
        "ref_list_title": "👥 Ваши рефералы (по обороту, до 20)",
        "ref_list_empty": "Пока никого нет", "ref_anon": "Аноним",
        "ref_more": "🤝 Реф. программа\n\nПриглашайте друзей по своей ссылке и получайте 50% от "
                    "прибыли казино с каждой их ставки.\n\n"
                    "<b>Пример:</b> <i>друг сделал 100$ оборота, казино заработало 5$ — "
                    "вам начислится 2.5$ (50%)</i>",
        "back2": "<< Назад",
        "name_text": "🕵️ Выберите имя, которое будет отображаться в топе. Крупные ставки "
                     "публикуются в отдельном канале и видны всем!",
        "anon": "Анонимность", "tgname": "Имя TG", "nick": "Никнейм",
        "add_nick": "Добавить никнейм", "nick_first": "Сначала добавьте никнейм!",
        "nick_prompt": "Отправьте никнейм (3–20 символов: буквы, цифры, _ - .)",
        "nick_bad": "Некорректный никнейм. 3–20 символов: буквы, цифры, _ - .",
        "games_header": "🎮 Выберите игру, на которую хотите сделать ставку!\n\n"
                        "➕ Ставка: {bet} $\n👛 Баланс: {bal} $",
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
        "win": "🎉 «{o}» — победа! +{p} $\n💸 Комиссия {pc}%: −{f} $",
        "lose": "😔 «{o}» не сыграло. −{b} $",
        "err": "Ошибка, ставка возвращена",
        "bet_ok": "✅ Ставка: {b} $",
        "bet_range": "Ставка от {lo} до {hi} $",
        "bet_prompt": "Отправьте ставку, например: ставка 0.5\nТекущая ставка: {b} $",
        "tx_title": "💼 Последние транзакции (UTC)",
        "tx_empty": "Транзакций пока нет",
        "k_bet": "Ставка", "k_win": "Выигрыш", "k_give": "Пополнение", "k_refund": "Возврат",
        "one": "1 Бросок", "two": "2 Броска", "three": "3 Броска",
        "k_deposit": "Пополнение",
        "k_reload": "Релоад", "k_weekly": "Еженедельный бонус", "k_monthly": "Ежемесячный бонус",
        "vb_text": "🎁 {title} — {pct}% от оценочной прибыли казино с вашего оборота, "
                   "выдаётся раз в {days} дн.\n\n📊 Оборот с прошлой выдачи: {turn} $\n"
                   "💵 Доступно: {a} $",
        "vb_wait": "⏳ Следующая выдача через {t}",
        "vb_none": "Пока нечего забирать — играйте!",
        "vb_got": "✅ Получено {a} $",
        "live_btn": "📡 Прямой эфир ставок",
        "sub_text": "Чтобы пользоваться ботом, подпишитесь на наш официальный канал, "
                    "затем нажмите «Я подписался».",
        "sub_btn": "📢 Подписаться", "sub_check": "✅ Я подписался",
        "sub_no": "Подписка не найдена. Подпишитесь на канал и нажмите кнопку ещё раз.",
        "k_withdraw": "Вывод",
        "max_win": "Лимит выигрыша за одну ставку — {w} $. Для этого исхода максимальная "
                   "ставка на бросок — {b} $.",
        "max_win_na": "Этот исход сейчас недоступен: выигрыш превысит лимит {w} $ за ставку.",
        "wd_ask": "Введите сумму вывода в $ (минимум {m} $). Доступно: {bal} $.",
        "wd_bad": "Введите сумму числом, не меньше {m} $.",
        "wd_details": "Сумма: {a} $. Теперь напишите реквизиты для выплаты "
                      "(например, @username в Telegram).",
        "wd_bad_details": "Реквизиты слишком короткие, напишите ещё раз.",
        "wd_sent": "✅ Заявка #{id} на вывод {a} $ принята. Сумма списана с баланса, "
                   "выплата вручную. Мы напишем, когда она будет готова.",
        "wd_paid": "✅ Вывод #{id} на {a} $ выплачен.",
        "wd_rejected": "❌ Вывод #{id} отклонён, {a} $ возвращены на баланс.",
        "k_spin": "Бонус спин",
        "earn_text": "🤑 Зарабатывай на чатах 50% с прибыли казино!\n\n"
                     "Новые пользователи, которые не заходили в бота, автоматически "
                     "становятся вашими рефералами, как только вступят в чат.",
        "earn_chats": "💬 Ваши чаты (рефералов из чата):",
        "earn_none": "У вас пока нет чатов. Добавьте бота в чат, чтобы начать зарабатывать.",
        "earn_add": "➕ Добавить бота в чат",
        "earn_refs": "🤝 Реф. программа",
        "grp_added": "👋 Бот добавлен в чат!\n\nИграть прямо здесь: /game\n"
                     "Изменить ставку: /bet 1\nКошелёк, пополнение и профиль — в боте.",
        "grp_open": "🎰 Открыть бота",
        "ctop_btn": "🏆 Топ чатов", "ctop_title": "🏆 Топ чатов по обороту игроков из чата:",
        "ctop_empty": "Пока нет чатов с игроками.",
        "spin_text": "🎰 Бонус спин\n\nРаз в сутки бесплатная крутка!\n\n"
                     "🍋🍋🍋 — {p1} $\n🍇🍇🍇 — {p2} $\n🅱️🅱️🅱️ (BAR) — {p3} $\n7️⃣7️⃣7️⃣ — {p4} $",
        "spin_wait": "⏳ Следующий спин через {t}",
        "spin_btn": "🎰 Крутить",
        "spin_used": "Сегодня спин уже использован",
        "spin_win": "🎉 Бонус спин: выпало {c}! +{p} $",
        "spin_lose": "😔 Бонус спин: ничего не выпало. Приходите через сутки!",
        "spin_err": "Не удалось крутить, попробуйте ещё раз",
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
        "dep_stars_btn": "⭐ Telegram Stars",
        "stars_title": "⭐ Пополнение звёздами\n\nКурс: 1 ⭐ = {r} $ (10 ⭐ = {r10} $).\n"
                         "Выберите пакет или напишите: звезды 3 (от 1 до {mx} ⭐).",
        "stars_inv_title": "Пополнение баланса",
        "stars_inv_desc": "Зачисление {a} $ на игровой баланс",
        "stars_range": "Количество звёзд от 1 до {mx}",
    },
    "en": {
        "welcome": "👋 Welcome! Controls are at the bottom.",
        "main": "🎰 Channel with big bets, deposits and withdrawals{alerts}\n\n"
                "🧑‍💼 You can now add dealers to a chat for comfortable play!",
        "play": "🎮 Play", "wallet": "💰 Wallet", "bonus": "Bonus spin",
        "ref": "Referrals", "checks": "Checks", "top": "Top",
        "earn": "Earn in chat", "vip": "VIP club",
        "profile": "Profile",
        "profile_text": "👤 Name: {name}\n🆔 Your ID: <code>{id}</code>\n🕒 Registered: {reg}\n\n"
                        "💰 Balance: {bal} $\n📊 Turnover: {turn} $\n🎁 Bonuses given: {bonus} $\n\n"
                        "📥 Deposits: {dep} $\n📤 Withdrawals: {wd} $",
        "vip_home": "Rank - {icon} {name}\n\nYour VIP progress - {pct}%\n{bar}\n\n"
                    "{icon} {name} → {nicon} {nname}\n\n"
                    "📊 Turnover: {turn} $\n🔼 To next rank: {left} $",
        "vip_max": "Rank - {icon} {name}\n\nYou have reached the top rank!\n\n📊 Turnover: {turn} $",
        "vip_card": "Rank - {icon} {name}\n\n📊 Required turnover: {need} $\n\n"
                    "✅ Rakeback\n✅ Reward up to {reward}$\n✅ Reload for {reload} days\n"
                    "✅ Weekly bonus\n{monthly} Monthly bonus",
        "rb_btn": "Rakeback", "reload_btn": "Reload", "weekly_btn": "Weekly",
        "monthly_btn": "Monthly", "more_btn": "Details",
        "locked": "This bonus unlocks at rank — {rank}",
        "rb_text": "💸 Rakeback — a bonus that instantly returns part of your stake.\n\n"
                   "💵 Available: {a} $",
        "rb_claim": "Claim {a}$", "rb_none": "Nothing to claim yet",
        "rb_got": "✅ Received {a} $",
        "vip_more": "💰 Get 40% back from every bet's turnover as bonuses!\n\n"
                    "Rakeback - 15%\nReload per rank - 10%\nRank reward - 5%\n"
                    "Weekly bonus - 7%\nMonthly bonus - 3%\n\n"
                    "<b>Example:</b> <i>a player made $100 turnover, win commission 5%, "
                    "the casino earned $5. From that profit $2 (40%) returns as bonuses</i>",
        "k_rakeback": "Rakeback", "k_refbonus": "Referral income",
        "k_take": "Debit", "k_check_out": "Check created", "k_check_in": "Check", "k_check_back": "Check refund",
        "checks_text": "🧾 Create a check or multi-check to instantly send funds to any "
                       "player or a group of users.\n\n"
                       "🔗 Every check carries your referral link: a new player who activates "
                       "it becomes your referral.",
        "ck_create": "Create check", "ck_chat": "Create from chat", "ck_mine": "My checks",
        "ck_ask_amount": "🧾 Send the amount of one activation ({lo} to {hi} $), e.g.: 5",
        "ck_ask_count": "💵 {a} $ per activation.\n\nHow many activations? Choose or send a "
                        "number (1–{mx}). 1 is a regular check, more is a multi-check.",
        "ck_bad": "Invalid value, try again",
        "ck_cancel": "Cancel",
        "ck_done": "✅ Check created!\n\n💵 {a} $ × {n} = {tot} $\n\n🔗 Link:\n<code>{link}</code>",
        "ck_view": "🧾 Check\n\n💵 {a} $ × {n} = {tot} $\n✅ Activated: {u}/{n}\n"
                   "📌 Status: {st}\n\n🔗 Link:\n<code>{link}</code>",
        "ck_st_active": "active", "ck_st_done": "used up", "ck_st_revoked": "revoked",
        "ck_share": "Share", "ck_revoke": "Revoke check",
        "ck_revoked": "✅ Check revoked, refunded {a} $",
        "ck_list_empty": "You have no checks yet", "ck_list_title": "🧾 Your checks",
        "ck_ok": "✅ Check activated! +{a} $\n👛 Balance: {bal} $",
        "ck_used": "You have already activated this check", "ck_gone": "Check is invalid or used up",
        "ck_own": "You can't activate your own check",
        "ck_creator_note": "🧾 Your check was activated ({u}/{n}).",
        "ck_msg": "🧾 Check for {a} $. Press the button to receive.",
        "ck_get": "Get {a} $", "ck_inline_none": "No active checks — create one in the bot",
        "top_choose": "🏆 Choose a top category",
        "top_players": "Top players", "top_chats": "Top chats",
        "p_all": "All time", "p_today": "Today", "p_yday": "Yesterday",
        "p_week": "Week", "p_month": "Month",
        "pt_all": "all time", "pt_today": "today", "pt_yday": "yesterday",
        "pt_week": "the week", "pt_month": "the month",
        "top_title": "⭐ Top players by turnover for «{p}»",
        "top_upd": "Updated every 5 min. UTC+0",
        "top_you": "👤 Your turnover: {t} $, place in top: {n}",
        "top_empty": "Nobody yet", "top_anon": "Anonymous",
        "ref_text": "🤝 Earn 50% of the casino's profit from every bet!\n\n"
                    "🔗 Your referral link:\n<code>{link}</code>\n\n"
                    "👥 Invited: {n}\n💰 Total income: {total} $\n💵 Available: {avail} $",
        "ref_invite": "Send invitation", "ref_copy": "Copy referral link",
        "ref_list": "Players list", "ref_claim": "Claim {a}$",
        "ref_invite_text": "Play dice with me!",
        "ref_list_title": "👥 Your referrals (by turnover, up to 20)",
        "ref_list_empty": "Nobody yet", "ref_anon": "Anonymous",
        "ref_more": "🤝 Referral program\n\nInvite friends with your link and get 50% of the "
                    "casino's profit from each of their bets.\n\n"
                    "<b>Example:</b> <i>a friend made $100 turnover, the casino earned $5 — "
                    "you get $2.5 (50%)</i>",
        "back2": "<< Back",
        "name_text": "🕵️ Choose the name shown in the top. Big bets are published "
                     "in a separate channel and visible to everyone!",
        "anon": "Anonymity", "tgname": "TG name", "nick": "Nickname",
        "add_nick": "Add nickname", "nick_first": "Add a nickname first!",
        "nick_prompt": "Send a nickname (3–20 chars: letters, digits, _ - .)",
        "nick_bad": "Invalid nickname. 3–20 chars: letters, digits, _ - .",
        "games_header": "🎮 Choose a game to bet on!\n\n"
                        "➕ Stake: {bet} $\n👛 Balance: {bal} $",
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
        "win": "🎉 «{o}» — you win! +{p} $\n💸 Fee {pc}%: −{f} $",
        "lose": "😔 «{o}» did not hit. −{b} $",
        "err": "Error, stake refunded",
        "bet_ok": "✅ Stake: {b} $",
        "bet_range": "Stake from {lo} to {hi} $",
        "bet_prompt": "Send a stake, e.g.: stake 0.5\nCurrent stake: {b} $",
        "tx_title": "💼 Recent transactions (UTC)",
        "tx_empty": "No transactions yet",
        "k_bet": "Bet", "k_win": "Win", "k_give": "Deposit", "k_refund": "Refund",
        "one": "1 Throw", "two": "2 Throws", "three": "3 Throws",
        "k_deposit": "Deposit",
        "k_reload": "Reload", "k_weekly": "Weekly bonus", "k_monthly": "Monthly bonus",
        "vb_text": "🎁 {title} — {pct}% of the casino's estimated profit from your turnover, "
                   "paid once every {days} days.\n\n📊 Turnover since last payout: {turn} $\n"
                   "💵 Available: {a} $",
        "vb_wait": "⏳ Next payout in {t}",
        "vb_none": "Nothing to claim yet — keep playing!",
        "vb_got": "✅ Received {a} $",
        "live_btn": "📡 Live bets",
        "sub_text": "To use the bot, subscribe to our official channel, "
                    "then tap \"I subscribed\".",
        "sub_btn": "📢 Subscribe", "sub_check": "✅ I subscribed",
        "sub_no": "Subscription not found. Subscribe to the channel and tap the button again.",
        "k_withdraw": "Withdrawal",
        "max_win": "Max win per bet is {w} $. For this outcome the maximum stake per throw is {b} $.",
        "max_win_na": "This outcome is unavailable right now: the win would exceed the {w} $ limit.",
        "wd_ask": "Enter the withdrawal amount in $ (minimum {m} $). Available: {bal} $.",
        "wd_bad": "Enter the amount as a number, at least {m} $.",
        "wd_details": "Amount: {a} $. Now send the payout details (e.g. your Telegram @username).",
        "wd_bad_details": "Details are too short, please send them again.",
        "wd_sent": "✅ Withdrawal #{id} for {a} $ accepted. The amount was deducted from your "
                   "balance; payouts are manual. We will message you when it is paid.",
        "wd_paid": "✅ Withdrawal #{id} for {a} $ has been paid.",
        "wd_rejected": "❌ Withdrawal #{id} was rejected, {a} $ returned to your balance.",
        "k_spin": "Bonus spin",
        "earn_text": "🤑 Earn from chats: 50% of the casino's profit!\n\n"
                     "New users who have never opened the bot automatically become "
                     "your referrals as soon as they join the chat.",
        "earn_chats": "💬 Your chats (referrals from the chat):",
        "earn_none": "You have no chats yet. Add the bot to a chat to start earning.",
        "earn_add": "➕ Add the bot to a chat",
        "earn_refs": "🤝 Referral program",
        "grp_added": "👋 The bot has been added to the chat!\n\nPlay right here: /game\n"
                     "Change stake: /bet 1\nWallet, deposits and profile are in the bot.",
        "grp_open": "🎰 Open the bot",
        "ctop_btn": "🏆 Top chats", "ctop_title": "🏆 Top chats by turnover of its players:",
        "ctop_empty": "No chats with players yet.",
        "spin_text": "🎰 Bonus spin\n\nOne free spin per day!\n\n"
                     "🍋🍋🍋 — {p1} $\n🍇🍇🍇 — {p2} $\n🅱️🅱️🅱️ (BAR) — {p3} $\n7️⃣7️⃣7️⃣ — {p4} $",
        "spin_wait": "⏳ Next spin in {t}",
        "spin_btn": "🎰 Spin",
        "spin_used": "Today's spin is already used",
        "spin_win": "🎉 Bonus spin: {c}! +{p} $",
        "spin_lose": "😔 Bonus spin: no luck. Come back tomorrow!",
        "spin_err": "Could not spin, please try again",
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
        "dep_stars_btn": "⭐ Telegram Stars",
        "stars_title": "⭐ Deposit with Stars\n\nRate: 1 ⭐ = {r} $ (10 ⭐ = {r10} $).\n"
                         "Choose a pack or write: stars 3 (from 1 to {mx} ⭐).",
        "stars_inv_title": "Balance top-up",
        "stars_inv_desc": "{a} $ credited to your game balance",
        "stars_range": "Stars amount from 1 to {mx}",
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


# Исход = (название, предикат от списка выпавших значений).
# Множитель считается по точной вероятности перебором всех комбинаций
# и обрезается до сотых (как в оригинале: 1/0.36 -> x2.77).
def S(name, values):
    """Выигрывает, если ВСЕ броски попали в набор values."""
    vs = set(values)
    return (name, lambda v: all(x in vs for x in v))


def P(name, fn):
    return (name, fn)


DICE_NUMS = [[S(str(i), {i}) for i in (1, 2, 3)], [S(str(i), {i}) for i in (4, 5, 6)]]
EVEN, ODD, LOW, HIGH = {2, 4, 6}, {1, 3, 5}, {1, 2, 3}, {4, 5, 6}
# ⚽ ПРОВЕРЬТЕ через /test ⚽ и поправьте номера под анимацию:
SOC_CENTER, SOC_CORNER, SOC_POST_GOAL, SOC_POST_MISS = 3, 5, 4, 2
SOCCER_GOAL, SOCCER_MISS = {3, 4, 5}, {1, 2}
BASKET_GOAL, BASKET_MISS = {4, 5}, {1, 2, 3}
SLOT_COMBO = {1, 22, 43, 64}
SLOT_UNIQUE = {v for v in range(1, 65) if len(set(slot_syms(v))) == 3}


def goal_miss(goal, miss):
    """Строки «Любой дубль / Гол-Промах / Промах-Гол / 1 Гол и 1 Промах» для 2 бросков."""
    return [
        [P("Любой дубль", lambda v: v[0] == v[1])],
        [P("Гол-Промах", lambda v: v[0] in goal and v[1] in miss),
         P("Промах-Гол", lambda v: v[0] in miss and v[1] in goal)],
        [P("1 Гол и 1 Промах",
           lambda v: (v[0] in goal) != (v[1] in goal))],
    ]


_RAW = {
    "dice": {"emoji": "🎲", "size": 6, "layouts": {
        1: [[S("Чёт", EVEN), S("Нечёт", ODD)],
            [S("Меньше", LOW), S("Больше", HIGH)]] + DICE_NUMS,
        2: [[S("Оба чётных", EVEN), S("Оба нечёт", ODD)],
            [S("Оба меньше", LOW), S("Оба больше", HIGH)],
            [P("Куб 1 > 2", lambda v: v[0] > v[1]), P("Куб 1 < 2", lambda v: v[0] < v[1])]]
           + DICE_NUMS
           + [[P("Любой дубль", lambda v: v[0] == v[1]),
               P("Произвед > 18", lambda v: v[0] * v[1] > 18)]],
        3: [[S("Три чётных", EVEN), S("Три нечёт", ODD)],
            [S("Три меньше", LOW), S("Три больше", HIGH)],
            [P("Убывание", lambda v: v[0] > v[1] > v[2]),
             P("Возрастание", lambda v: v[0] < v[1] < v[2])]]
           + DICE_NUMS
           + [[P("Любой трипл", lambda v: v[0] == v[1] == v[2]),
               P("Стрит", lambda v: max(v) - min(v) == 2 and len(set(v)) == 3)],
              [P("Произвед > 108", lambda v: v[0] * v[1] * v[2] > 108)]],
    }},
    "soccer": {"emoji": "⚽", "size": 5, "layouts": {
        1: [[S("Гол в центр", {SOC_CENTER}), S("Гол в угол", {SOC_CORNER})],
            [S("Гол от штанги", {SOC_POST_GOAL}), S("Любой гол", SOCCER_GOAL)],
            [S("Удар об штангу", {SOC_POST_MISS, SOC_POST_GOAL}), S("Промах", SOCCER_MISS)]],
        2: [[S("Гол в центр", {SOC_CENTER}), S("Гол в угол", {SOC_CORNER})],
            [S("Гол от штанги", {SOC_POST_GOAL}), S("Любой гол", SOCCER_GOAL)],
            [S("Удар об штангу", {SOC_POST_MISS, SOC_POST_GOAL}), S("Промах", SOCCER_MISS)]]
           + goal_miss(SOCCER_GOAL, SOCCER_MISS),
    }},
    "basket": {"emoji": "🏀", "size": 5, "layouts": {
        1: [[S("Чистый гол", {4}), S("Прокрут", {3, 5})],
            [S("Застрял мяч", {3}), S("Любой гол", BASKET_GOAL)],
            [S("Отскок", {2}), S("Промах", BASKET_MISS)]],
        2: [[S("Чистый гол", {4}), S("Прокрут", {3, 5})],
            [S("Застрял мяч", {3}), S("Любой гол", BASKET_GOAL)],
            [S("Отскок", {2}), S("Промах", BASKET_MISS)]]
           + goal_miss(BASKET_GOAL, BASKET_MISS),
    }},
    "darts": {"emoji": "🎯", "size": 6, "layouts": {
        n: [[S("Центр", {6}), S("🔴 Сектор", {2, 4})],
            [S("Отскок", {1}), S("⚪ Сектор", {3, 5})],
            [S("Любой сектор", {2, 3, 4, 5})],
            [S("🔴 Сектор или Центр", {2, 4, 6})],
            [S("⚪ Сектор или Отскок", {1, 3, 5})]]
        for n in (1, 2)}},
    "bowl": {"emoji": "🎳", "size": 6, "layouts": {
        n: [[S("Страйк", {6}), S("Промах", {1})],
            [S("Сбито 1 / 6", {2}), S("Сбито 3 / 6", {3})],
            [S("Сбито 4 / 6", {4}), S("Сбито 5 / 6", {5})]]
        for n in (1, 2)}},
    "slots": {"emoji": "🎰", "size": 64, "layouts": {
        1: [[S("3 Семёрки", {64}), S("3 Лимона", {43})],
            [S("3 Винограда", {22}), S("3 Бара", {1})],
            [S("Любая комбинация", SLOT_COMBO)],
            [S("Уникальные символы", SLOT_UNIQUE)]],
        2: [[S("Уникальные символы", SLOT_UNIQUE)],
            [P("1-2 Любые комбинации", lambda v: any(x in SLOT_COMBO for x in v))],
            [S("2 Любые комбинации", SLOT_COMBO)]],
    }},
}

# сколько бросков доступно в игре и «до xN» для списка игр
MAX_X = {"dice": 216, "soccer": 25, "basket": 25, "darts": 36, "bowl": 36, "slots": 400}
GAMES = {
    g: {**d, "max_throws": max(d["layouts"]), "max_x": min(MAX_X[g], MAX_MULT),
        "outcomes": {n: [o for row in rows for o in row] for n, rows in d["layouts"].items()}}
    for g, d in _RAW.items()
}


@lru_cache(maxsize=None)
def mult(game, n, idx):
    """Множитель = 1 / точная вероятность исхода, обрезанный до сотых."""
    g = GAMES[game]
    pred = g["outcomes"][n][idx][1]
    total = g["size"] ** n
    hits = sum(1 for vs in product(range(1, g["size"] + 1), repeat=n) if pred(vs))
    return min(total * 100 // hits / 100, MAX_MULT)


def stake_label(bet: int, n: int) -> str:
    """Ставка на бросок и общая сумма списания: «0.5 ×2 = 1»."""
    return fmt(bet) if n == 1 else f"{fmt(bet)} ×{n} = {fmt(bet * n)}"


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
ALTER TABLE users ADD COLUMN IF NOT EXISTS created TIMESTAMPTZ NOT NULL DEFAULT now();
ALTER TABLE users ADD COLUMN IF NOT EXISTS turnover BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS bonus_total BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS name_mode TEXT NOT NULL DEFAULT 'tg';
ALTER TABLE users ADD COLUMN IF NOT EXISTS nick TEXT;
ALTER TABLE users ADD COLUMN IF NOT EXISTS rb_units BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS referrer BIGINT;
ALTER TABLE users ADD COLUMN IF NOT EXISTS ref_units BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS ref_claimed BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS full_name TEXT;
ALTER TABLE users ADD COLUMN IF NOT EXISTS spin_at TIMESTAMPTZ;
ALTER TABLE users ADD COLUMN IF NOT EXISTS ref_chat BIGINT;
CREATE TABLE IF NOT EXISTS rolls(
    id BIGSERIAL PRIMARY KEY,
    game TEXT NOT NULL,
    value INT NOT NULL,
    ts TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS rolls_game_idx ON rolls(game, value);
CREATE TABLE IF NOT EXISTS withdrawals(
    id BIGSERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    amount BIGINT NOT NULL,
    details TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
ALTER TABLE users ADD COLUMN IF NOT EXISTS rl_at TIMESTAMPTZ;
ALTER TABLE users ADD COLUMN IF NOT EXISTS rl_turn BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS wk_at TIMESTAMPTZ;
ALTER TABLE users ADD COLUMN IF NOT EXISTS wk_turn BIGINT NOT NULL DEFAULT 0;
ALTER TABLE users ADD COLUMN IF NOT EXISTS mo_at TIMESTAMPTZ;
ALTER TABLE users ADD COLUMN IF NOT EXISTS mo_turn BIGINT NOT NULL DEFAULT 0;
CREATE TABLE IF NOT EXISTS chats(
    chat_id BIGINT PRIMARY KEY,
    title TEXT,
    owner BIGINT NOT NULL,
    active BOOLEAN NOT NULL DEFAULT TRUE,
    added TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS chats_owner_idx ON chats(owner);
CREATE INDEX IF NOT EXISTS users_referrer_idx ON users(referrer);
CREATE TABLE IF NOT EXISTS tx(
    id BIGSERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    kind TEXT NOT NULL,
    amount BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS tx_user_idx ON tx(user_id, id DESC);
CREATE TABLE IF NOT EXISTS checks(
    code TEXT PRIMARY KEY,
    creator BIGINT NOT NULL,
    amount BIGINT NOT NULL,
    total INT NOT NULL,
    used INT NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT 'active',
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS checks_creator_idx ON checks(creator, created DESC);
CREATE TABLE IF NOT EXISTS check_claims(
    code TEXT NOT NULL,
    user_id BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now(),
    PRIMARY KEY (code, user_id)
);
CREATE TABLE IF NOT EXISTS star_payments(
    charge_id TEXT PRIMARY KEY,
    user_id BIGINT NOT NULL,
    stars INT NOT NULL,
    amount BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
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
        "ON CONFLICT(id) DO UPDATE SET id = EXCLUDED.id "
        "RETURNING balance, bet, lang, created, turnover, bonus_total, name_mode, nick", uid)


async def add_balance(uid, cents, kind):
    async with pool.acquire() as conn, conn.transaction():
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,$2,$3)",
                           uid, kind, cents)


async def try_take(uid, cents) -> bool:
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.execute(
            "UPDATE users SET balance = balance - $1, turnover = turnover + $1, "
            "rb_units = rb_units + $1::bigint * $3::bigint WHERE id=$2 AND balance >= $1",
            cents, uid, RB_UNITS_PER_CENT)
        if r != "UPDATE 1":
            return False        # атомарно: двойное списание невозможно
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'bet',$2)",
                           uid, -cents)
        await conn.execute(            # реферер (если есть) получает долю от оборота
            "UPDATE users SET ref_units = ref_units + $1::bigint * $3::bigint "
            "WHERE id = (SELECT referrer FROM users WHERE id=$2::bigint)",
            cents, uid, REF_UNITS_PER_CENT)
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
    rows = [
        [ib(T(lang, "earn"), "m:earn")],
        [ib(T(lang, "vip"), "m:vip"), ib(T(lang, "profile"), "m:profile")],
        [ib(T(lang, "bonus"), "m:bonus"), ib(T(lang, "ref"), "m:ref")],
        [ib(T(lang, "checks"), "m:checks"), ib(T(lang, "top"), "m:top")],
    ]
    if LIVE_URL:
        rows.append([InlineKeyboardButton(text=T(lang, "live_btn"), url=LIVE_URL)])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def games_kb(lang):
    btns = [ib(f"{d['emoji']} (до x{d['max_x']:g})", f"g:{k}") for k, d in GAMES.items()]
    return InlineKeyboardMarkup(inline_keyboard=[btns[:3], btns[3:]])


def wallet_kb(lang):
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "deposit"), "m:deposit"), ib(T(lang, "withdraw"), "wd:start")],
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
    n = s["throws"]
    rows = [[ib(("✅" if k == s["game"] else "") + v["emoji"], f"g:{k}")
             for k, v in GAMES.items()]]
    rows.append([ib(("✅ " if n == i else "") + T(lang, key), f"t:{i}")
                 for i, key in ((1, "one"), (2, "two"), (3, "three"))
                 if i <= g["max_throws"]])
    # в callback зашиты игра, число бросков и исход: старые сообщения с кнопками
    # играют ровно то, что на них написано, а не текущее состояние
    idx = 0
    for row in g["layouts"][n]:
        line = []
        for name, _ in row:
            line.append(ib(f"{name} (x{mult(s['game'], n, idx):g})",
                           f"o:{s['game']}:{n}:{idx}"))
            idx += 1
        rows.append(line)
    rows.append([ib(T(lang, "back"), "m:play")])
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
    alerts = f" - {ALERTS_URL}" if ALERTS_URL else ""
    await show(ev, T(u["lang"], "main", alerts=alerts), main_kb(u["lang"]))


async def screen_games(ev, uid):
    """Список игр (до xN)."""
    u = await get_user(uid)
    text = T(u["lang"], "games_header", bet=fmt(u["bet"]), bal=fmt(u["balance"]))
    await show(ev, text, games_kb(u["lang"]))


async def screen_game(ev, uid):
    u = await get_user(uid)
    s = st(uid)
    s["throws"] = min(s["throws"], GAMES[s["game"]]["max_throws"])
    text = T(u["lang"], "header", bet=stake_label(u["bet"], st(uid)["throws"]),
             bal=fmt(u["balance"]))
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


NICK_RE = re.compile(r"^[\w.\- ]{3,20}$")
AWAIT_NICK = set()               # uid, от которых ждём никнейм


async def screen_profile(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    tot = await pool.fetchrow(
        "SELECT COALESCE(SUM(amount) FILTER (WHERE kind='deposit'), 0) AS dep, "
        "COALESCE(-SUM(amount) FILTER (WHERE kind='withdraw'), 0) AS wd "
        "FROM tx WHERE user_id=$1", uid)
    name = html.escape(ev.from_user.full_name or str(uid))
    text = T(lang, "profile_text",
             name=f'<a href="tg://user?id={uid}">{name}</a>', id=uid,
             reg=f"{u['created']:%d.%m.%Y}", bal=fmt(u["balance"]), turn=fmt(u["turnover"]),
             bonus=fmt(u["bonus_total"]), dep=fmt(tot["dep"]), wd=fmt(tot["wd"]))
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "deposit"), "m:deposit"), ib(T(lang, "withdraw"), "wd:start")],
        [ib(T(lang, "tx"), "m:tx")],
        [ib(T(lang, "settings"), "m:pset")],
        [ib("🇷🇺 Русский" + (" ✓" if lang == "ru" else ""), "pl:ru"),
         ib("🇺🇸 English" + (" ✓" if lang == "en" else ""), "pl:en")],
        [ib(T(lang, "back2"), "m:main")],
    ])
    await show(ev, text, kb)


async def screen_name_settings(ev, uid):
    u = await get_user(uid)
    lang, mode = u["lang"], u["name_mode"]
    mark = lambda k: "✅ " if mode == k else ""
    nick_label = T(lang, "nick") + (f": {u['nick']}" if u["nick"] else "")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib(mark("anon") + T(lang, "anon"), "pn:anon")],
        [ib(mark("tg") + T(lang, "tgname"), "pn:tg"),
         ib(mark("nick") + nick_label, "pn:nick")],
        [ib(T(lang, "add_nick"), "pnick")],
        [ib(T(lang, "back2"), "m:profile")],
    ])
    await show(ev, T(lang, "name_text"), kb)


RANKS = [
    {"ru": "Нет ранга", "en": "No rank", "icon": "✨", "need": 0},
    {"ru": "Бронза", "en": "Bronze", "icon": "🥉", "need": 100_000,
     "reward": 5, "reload": 3, "monthly": False},
    {"ru": "Серебро", "en": "Silver", "icon": "🥈", "need": 500_000,
     "reward": 20, "reload": 5, "monthly": False},
    {"ru": "Платина I", "en": "Platinum I", "icon": "💠", "need": 2_500_000,
     "reward": 75, "reload": 14, "monthly": True},
]
UNLOCK = {"reload": 1, "weekly": 1, "monthly": 3}     # с какого ранга доступен бонус


def rank_of(turnover_cents):
    return max(i for i, r in enumerate(RANKS) if turnover_cents >= r["need"])


def fmt_big(cents):
    ip, _, fp = fmt(cents).partition(".")
    return f"{int(ip):,}".replace(",", " ") + (f".{fp}" if fp else "")


async def screen_vip(ev, uid, i=0):
    """i = 0: ваш прогресс; 1..3: карточки рангов (стрелки < >)."""
    u = await get_user(uid)
    lang, turn = u["lang"], u["turnover"]
    cur = rank_of(turn)
    if i == 0:
        r = RANKS[cur]
        if cur + 1 < len(RANKS):
            nr = RANKS[cur + 1]
            span = nr["need"] - r["need"]
            pct = min(100.0, (turn - r["need"]) / span * 100)
            f = int(pct // 10)
            text = T(lang, "vip_home", icon=r["icon"], name=r[lang], pct=f"{pct:.2f}",
                     bar="▰" * f + "▱" * (10 - f), nicon=nr["icon"], nname=nr[lang],
                     turn=fmt_big(turn), left=fmt_big(nr["need"] - turn))
        else:
            text = T(lang, "vip_max", icon=r["icon"], name=r[lang], turn=fmt_big(turn))
    else:
        r = RANKS[i]
        text = T(lang, "vip_card", icon=r["icon"], name=r[lang], need=fmt_big(r["need"]),
                 reward=r["reward"], reload=r["reload"], monthly="✅" if r["monthly"] else "➖")
    last = len(RANKS) - 1
    lock = lambda k: "🔒 " if cur < UNLOCK[k] else ""
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib("<", f"vip:{max(i - 1, 0)}"), ib(RANKS[cur if i == 0 else i]["icon"], "noop"),
         ib(">", f"vip:{min(i + 1, last)}")],
        [ib(T(lang, "rb_btn"), "rb"), ib(lock("reload") + T(lang, "reload_btn"), "vb:reload")],
        [ib(lock("weekly") + T(lang, "weekly_btn"), "vb:weekly"),
         ib(lock("monthly") + T(lang, "monthly_btn"), "vb:monthly")],
        [ib(T(lang, "more_btn"), "vipmore")],
        [ib(T(lang, "back"), "m:main")],
    ])
    await show(ev, text, kb)


async def rb_available(uid):
    units = await pool.fetchval("SELECT rb_units FROM users WHERE id=$1", uid)
    return (units or 0) // RB_UNIT


async def screen_rakeback(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    cents = await rb_available(uid)
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "rb_claim", a=fmt(cents)), "rb:claim")],
        [ib(T(lang, "back"), "vip:0")],
    ])
    await show(ev, T(lang, "rb_text", a=fmt(cents)), kb)


async def claim_rakeback(uid) -> int:
    """Атомарно переводит накопленный рейкбек (целые центы) на баланс."""
    async with pool.acquire() as conn, conn.transaction():
        units = await conn.fetchval("SELECT rb_units FROM users WHERE id=$1 FOR UPDATE", uid)
        cents = (units or 0) // RB_UNIT
        if cents <= 0:
            return 0
        await conn.execute("UPDATE users SET rb_units = rb_units - $1, balance = balance + $2, "
                           "bonus_total = bonus_total + $2 WHERE id=$3",
                           cents * RB_UNIT, cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'rakeback',$2)",
                           uid, cents)
        return cents


BOT_USERNAME = None


async def bot_username():
    global BOT_USERNAME
    if not BOT_USERNAME:
        BOT_USERNAME = (await bot.me()).username
    return BOT_USERNAME


async def ref_link(uid):
    return f"https://t.me/{await bot_username()}?start=U{uid}"


async def screen_ref(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    row = await pool.fetchrow(
        "SELECT ref_units, ref_claimed, (SELECT count(*) FROM users WHERE referrer=$1) AS n "
        "FROM users WHERE id=$1", uid)
    avail = row["ref_units"] // RB_UNIT
    total = row["ref_claimed"] + avail
    link = await ref_link(uid)
    share = (f"https://t.me/share/url?url={quote(link, safe='')}"
             f"&text={quote(T(lang, 'ref_invite_text'))}")
    copy_btn = (InlineKeyboardButton(text=T(lang, "ref_copy"), copy_text=CopyTextButton(text=link))
                if CopyTextButton else ib(T(lang, "ref_copy"), "refcopy"))
    rows = [[InlineKeyboardButton(text=T(lang, "ref_invite"), url=share)], [copy_btn],
            [ib(T(lang, "ref_list"), "reflist")]]
    if avail > 0:
        rows.append([ib(T(lang, "ref_claim", a=fmt(avail)), "ref:claim")])
    rows += [[ib(T(lang, "more_btn"), "refmore")], [ib(T(lang, "back"), "m:main")]]
    await show(ev, T(lang, "ref_text", link=link, n=row["n"], total=fmt(total), avail=fmt(avail)),
               InlineKeyboardMarkup(inline_keyboard=rows))


async def claim_ref(uid) -> int:
    async with pool.acquire() as conn, conn.transaction():
        units = await conn.fetchval("SELECT ref_units FROM users WHERE id=$1 FOR UPDATE", uid)
        cents = (units or 0) // RB_UNIT
        if cents <= 0:
            return 0
        await conn.execute("UPDATE users SET ref_units = ref_units - $1, "
                           "ref_claimed = ref_claimed + $2, balance = balance + $2 WHERE id=$3",
                           cents * RB_UNIT, cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'refbonus',$2)",
                           uid, cents)
        return cents


# ---------- топ игроков ----------
TOP_PERIODS = ("all", "today", "yday", "week", "month")
TOP_TTL = 300                                  # кэш топ-10: 5 минут
_top_cache = {}                                # period -> (время, [(id, оборот)])
MEDALS = ["🥇", "🥈", "🥉", "4️⃣", "5️⃣", "6️⃣", "7️⃣", "8️⃣", "9️⃣", "🔟"]


def top_source(period):
    """SQL-подзапрос s(user_id, t) с оборотом за период (UTC) и его аргументы."""
    if period == "all":
        return "SELECT id AS user_id, turnover AS t FROM users WHERE turnover > 0", []
    now = datetime.now(timezone.utc)
    day = now.replace(hour=0, minute=0, second=0, microsecond=0)
    lo, hi = {"today": (day, None), "yday": (day - timedelta(days=1), day),
              "week": (now - timedelta(days=7), None),
              "month": (now - timedelta(days=30), None)}[period]
    hi = hi or now + timedelta(days=1)
    return ("SELECT user_id, -SUM(amount) AS t FROM tx WHERE kind='bet' "
            "AND created >= $1 AND created < $2 GROUP BY user_id"), [lo, hi]


async def top_rows(period):
    ts, rows = _top_cache.get(period, (0, None))
    if rows is None or time.time() - ts > TOP_TTL:
        src, args = top_source(period)
        got = await pool.fetch(f"WITH s AS ({src}) SELECT user_id, t FROM s "
                               "ORDER BY t DESC, user_id LIMIT 10", *args)
        rows = [(r["user_id"], r["t"]) for r in got]
        _top_cache[period] = (time.time(), rows)
    return rows


async def top_me(period, uid):
    src, args = top_source(period)
    k = len(args) + 1
    r = await pool.fetchrow(
        f"WITH s AS ({src}), m AS (SELECT COALESCE((SELECT t FROM s WHERE user_id=${k}), 0) "
        "AS mine) SELECT mine, (SELECT count(*) FROM s WHERE t > mine) + 1 AS place FROM m",
        *args, uid)
    return r["mine"], r["place"]


def public_name(r, lang):
    """Имя в топе по настройке игрока: аноним / никнейм / имя Telegram."""
    if r["name_mode"] == "anon":
        return T(lang, "top_anon")
    if r["name_mode"] == "nick" and r["nick"]:
        return r["nick"]
    return r["full_name"] or T(lang, "top_anon")


async def screen_top(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "top_players"), "top:players:all"), ib(T(lang, "top_chats"), "top:chats")],
        [ib(T(lang, "back2"), "m:main")],
    ])
    await show(ev, T(lang, "top_choose"), kb)


async def screen_top_players(ev, uid, period="all"):
    u = await get_user(uid)
    lang = u["lang"]
    rows = await top_rows(period)
    names = {}
    if rows:
        for r in await pool.fetch("SELECT id, name_mode, nick, full_name FROM users "
                                  "WHERE id = ANY($1::bigint[])", [i for i, _ in rows]):
            names[r["id"]] = public_name(r, lang)
    lines = [f"{MEDALS[i]} {html.escape(names.get(pid, T(lang, 'top_anon')))}: {fmt_big(t)} $"
             for i, (pid, t) in enumerate(rows)]
    mine, place = await top_me(period, uid)
    text = (T(lang, "top_title", p=T(lang, "pt_" + period)) + "\n\n"
            f"<blockquote>{T(lang, 'top_upd')}</blockquote>\n\n"
            + ("\n".join(lines) if lines else T(lang, "top_empty"))
            + "\n\n" + T(lang, "top_you", t=fmt_big(mine), n=place))
    lab = lambda p: f"• {T(lang, 'p_' + p)} •" if p == period else T(lang, "p_" + p)
    cb = lambda p: ib(lab(p), f"top:players:{p}")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib("✅ " + T(lang, "top_players"), "noop"), ib(T(lang, "top_chats"), "top:chats")],
        [cb("all"), cb("today")],
        [cb("yday"), cb("week"), cb("month")],
        [ib(T(lang, "back2"), "m:top")],
    ])
    await show(ev, text, kb)


# ---------- чеки ----------
CHECK_STATE = {}                 # uid -> {"step": "amount"|"count", "amount": cents}


async def check_link(code):
    return f"https://t.me/{await bot_username()}?start=C{code}"


async def create_check(uid, amount, n) -> str | None:
    """Резервирует amount*n с баланса и создаёт чек. None — не хватает средств."""
    total = amount * n
    code = secrets.token_urlsafe(8)
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.execute("UPDATE users SET balance = balance - $1 "
                               "WHERE id=$2 AND balance >= $1", total, uid)
        if r != "UPDATE 1":
            return None
        await conn.execute("INSERT INTO checks(code, creator, amount, total) VALUES($1,$2,$3,$4)",
                           code, uid, amount, n)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'check_out',$2)",
                           uid, -total)
    return code


async def activate_check(uid, code):
    """Возвращает ('ok', amount, creator, used, total) или ('used'|'gone'|'own',)."""
    async with pool.acquire() as conn, conn.transaction():
        ch = await conn.fetchrow("SELECT * FROM checks WHERE code=$1 FOR UPDATE", code)
        if not ch or ch["status"] != "active" or ch["used"] >= ch["total"]:
            return ("gone",)
        if ch["creator"] == uid:
            return ("own",)
        ins = await conn.execute("INSERT INTO check_claims(code, user_id) VALUES($1,$2) "
                                 "ON CONFLICT DO NOTHING", code, uid)
        if ins != "INSERT 0 1":
            return ("used",)
        used = ch["used"] + 1
        await conn.execute("UPDATE checks SET used=$1, status=$2 WHERE code=$3", used,
                           "done" if used >= ch["total"] else "active", code)
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2",
                           ch["amount"], uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'check_in',$2)",
                           uid, ch["amount"])
    return ("ok", ch["amount"], ch["creator"], used, ch["total"])


async def revoke_check(uid, code) -> int:
    """Отзывает активный чек создателя, возвращает остаток на баланс. 0 — нечего отзывать."""
    async with pool.acquire() as conn, conn.transaction():
        ch = await conn.fetchrow("SELECT * FROM checks WHERE code=$1 AND creator=$2 FOR UPDATE",
                                 code, uid)
        if not ch or ch["status"] != "active":
            return 0
        back = (ch["total"] - ch["used"]) * ch["amount"]
        await conn.execute("UPDATE checks SET status='revoked' WHERE code=$1", code)
        if back > 0:
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", back, uid)
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'check_back',$2)",
                               uid, back)
        return back


async def screen_checks(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "ck_create"), "ck:new")],
        [InlineKeyboardButton(text=T(lang, "ck_chat"), switch_inline_query="")],
        [ib(T(lang, "ck_mine"), "ck:list")],
        [ib(T(lang, "back"), "m:main")],
    ])
    await show(ev, T(lang, "checks_text"), kb)


async def screen_check_view(ev, uid, code):
    u = await get_user(uid)
    lang = u["lang"]
    ch = await pool.fetchrow("SELECT * FROM checks WHERE code=$1 AND creator=$2", code, uid)
    if not ch:
        return await ev.answer()
    link = await check_link(code)
    share = (f"https://t.me/share/url?url={quote(link, safe='')}"
             f"&text={quote(T(lang, 'ck_msg', a=fmt(ch['amount'])))}")
    rows = []
    if ch["status"] == "active":
        rows.append([InlineKeyboardButton(text=T(lang, "ck_share"), url=share)])
        rows.append([ib(T(lang, "ck_revoke"), f"ck:rv:{code}")])
    rows.append([ib(T(lang, "back"), "ck:list")])
    text = T(lang, "ck_view", a=fmt(ch["amount"]), n=ch["total"], tot=fmt(ch["amount"] * ch["total"]),
             u=ch["used"], st=T(lang, "ck_st_" + ch["status"]), link=link)
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=rows))


# ---------- команды и кнопки ----------
@dp.message(Command("start"))
async def cmd_start(m: Message, command: CommandObject):
    if m.chat.type != "private":              # в чате — только ссылка на бота
        u = await get_user(m.from_user.id)
        return await m.answer(T(u["lang"], "grp_added"), reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[InlineKeyboardButton(
                text=T(u["lang"], "grp_open"),
                url=f"https://t.me/{await bot_username()}?start=")]]))
    uid = m.from_user.id
    arg = (command.args or "").strip()
    ref = None
    mt = re.fullmatch(r"U(\d+)", arg)
    if mt:
        ref = int(mt.group(1))
    elif re.fullmatch(r"C[\w-]{4,32}", arg):       # ссылка чека: реферер — создатель чека
        ref = await pool.fetchval("SELECT creator FROM checks WHERE code=$1", arg[1:])
    if ref:                                 # реферал засчитывается только новому игроку
        if (ref != uid and not await pool.fetchval("SELECT 1 FROM users WHERE id=$1", uid)
                and await pool.fetchval("SELECT 1 FROM users WHERE id=$1", ref)):
            await pool.execute("INSERT INTO users(id, referrer) VALUES($1,$2) "
                               "ON CONFLICT DO NOTHING", uid, ref)
    u = await get_user(uid)
    lang = u["lang"]
    await pool.execute("UPDATE users SET full_name=$1 WHERE id=$2", m.from_user.full_name, uid)
    await m.answer(T(lang, "welcome"), reply_markup=reply_kb(lang))
    if arg.startswith("C") and len(arg) > 4:
        res = await activate_check(uid, arg[1:])
        if res[0] == "ok":
            u = await get_user(uid)
            await m.answer(T(lang, "ck_ok", a=fmt(res[1]), bal=fmt(u["balance"])))
            try:
                cu = await get_user(res[2])
                await bot.send_message(res[2], T(cu["lang"], "ck_creator_note", u=res[3], n=res[4]))
            except Exception:
                logging.exception("check notify failed")
        else:
            await m.answer(T(lang, "ck_" + res[0]))
        return await screen_main(m, uid)
    if arg == "checks":
        return await screen_checks(m, uid)
    await screen_main(m, uid)


@dp.message(Command("wallet"))
async def cmd_wallet(m: Message):
    await screen_wallet(m, m.from_user.id)


@dp.message(Command("game"))
async def cmd_game(m: Message):
    await screen_games(m, m.from_user.id)


@dp.message(Command("lang"))
async def cmd_lang(m: Message):
    await screen_settings(m, m.from_user.id)


@dp.message(F.text.in_(set(ACTION_BY_TEXT)))
async def reply_buttons(m: Message):
    action = ACTION_BY_TEXT[m.text]
    uid = m.from_user.id
    AWAIT_NICK.discard(uid)
    CHECK_STATE.pop(uid, None)
    WD_STATE.pop(uid, None)
    ADMIN_STATE.pop(uid, None)
    if action == "r_bal":
        await screen_wallet(m, uid)
    elif action == "r_play":
        await screen_games(m, uid)
    else:
        await screen_main(m, uid)


@dp.callback_query(F.data.startswith("m:"))
async def nav(c: CallbackQuery):
    uid = c.from_user.id
    where = c.data[2:]
    AWAIT_NICK.discard(uid)
    CHECK_STATE.pop(uid, None)
    WD_STATE.pop(uid, None)
    ADMIN_STATE.pop(uid, None)
    screens = {"main": screen_main, "play": screen_games, "wallet": screen_wallet,
               "settings": screen_settings, "tx": screen_tx,
               "deposit": screen_deposit, "stars": screen_stars, "profile": screen_profile, "vip": screen_vip, "ref": screen_ref, "top": screen_top, "checks": screen_checks,
               "pset": screen_name_settings, "bonus": screen_bonus, "earn": screen_earn, "ctop": screen_chat_top}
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
    s = st(uid)
    if kind == "g":
        if val not in GAMES:
            return await c.answer()
        s["game"] = val
    else:
        s["throws"] = int(val)
    s["throws"] = max(1, min(s["throws"], GAMES[s["game"]]["max_throws"]))
    await screen_game(c, uid)


@dp.callback_query(F.data == "refcopy")
async def ref_copy(c: CallbackQuery):
    await c.answer()
    await c.message.answer(f"<code>{await ref_link(c.from_user.id)}</code>")


@dp.callback_query(F.data == "refmore")
async def ref_more(c: CallbackQuery):
    u = await get_user(c.from_user.id)
    await show(c, T(u["lang"], "ref_more"), InlineKeyboardMarkup(
        inline_keyboard=[[ib(T(u["lang"], "back"), "m:ref")]]))


@dp.callback_query(F.data == "reflist")
async def ref_list(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    rows = await pool.fetch("SELECT id, turnover, name_mode, nick, full_name FROM users "
                            "WHERE referrer=$1 ORDER BY turnover DESC, id LIMIT 20", uid)
    lines = []
    for i, r in enumerate(rows, 1):
        if r["name_mode"] == "anon":
            name = T(lang, "ref_anon")
        elif r["name_mode"] == "nick" and r["nick"]:
            name = r["nick"]
        else:
            name = r["full_name"] or str(r["id"])
        lines.append(f"{i}. {html.escape(name)} — {fmt_big(r['turnover'])} $")
    text = T(lang, "ref_list_title") + "\n\n" + ("\n".join(lines) if lines
                                                 else T(lang, "ref_list_empty"))
    await show(c, text, InlineKeyboardMarkup(
        inline_keyboard=[[ib(T(lang, "back"), "m:ref")]]))


@dp.callback_query(F.data == "ref:claim")
async def ref_claim(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    got = await claim_ref(uid)
    if not got:
        return await c.answer(T(u["lang"], "rb_none"), show_alert=True)
    await c.answer(T(u["lang"], "rb_got", a=fmt(got)), show_alert=True)
    await screen_ref(c, uid)


@dp.callback_query(F.data.startswith("top:"))
async def top_nav(c: CallbackQuery):
    parts = c.data.split(":")
    if parts[1] == "players" and len(parts) == 3 and parts[2] in TOP_PERIODS:
        return await screen_top_players(c, c.from_user.id, parts[2])
    u = await get_user(c.from_user.id)           # «Топ чатов» — пока без чатов в боте
    await c.answer(T(u["lang"], "soon"), show_alert=True)


def waiting_check(m: Message) -> bool:
    t = m.text or ""
    return (m.from_user.id in CHECK_STATE and not t.startswith("/")
            and t not in ACTION_BY_TEXT)


def parse_money(text):
    mt = re.fullmatch(r"\s*(\d+(?:[.,]\d{1,2})?)\s*\$?\s*", text or "")
    return round(float(mt.group(1).replace(",", ".")) * 100) if mt else None


async def finish_check(ev, uid, n):
    """ev — CallbackQuery или Message; создаёт чек и показывает ссылку."""
    u = await get_user(uid)
    lang = u["lang"]
    st_ = CHECK_STATE.get(uid)
    if not st_ or st_.get("step") != "count" or not 1 <= n <= CHECK_MAX_N:
        return await alert(ev, T(lang, "ck_bad"))
    amount = st_["amount"]
    code = await create_check(uid, amount, n)
    if not code:
        return await alert(ev, T(lang, "no_funds"))
    CHECK_STATE.pop(uid, None)
    link = await check_link(code)
    share = (f"https://t.me/share/url?url={quote(link, safe='')}"
             f"&text={quote(T(lang, 'ck_msg', a=fmt(amount)))}")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=T(lang, "ck_share"), url=share)],
        [ib(T(lang, "ck_mine"), "ck:list")], [ib(T(lang, "back"), "m:checks")]])
    await show(ev, T(lang, "ck_done", a=fmt(amount), n=n, tot=fmt(amount * n), link=link), kb)


@dp.callback_query(F.data.startswith("ck:"))
async def ck_nav(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    parts = c.data.split(":")
    act = parts[1]
    cancel_kb = InlineKeyboardMarkup(inline_keyboard=[[ib(T(lang, "ck_cancel"), "m:checks")]])
    if act == "new":
        AWAIT_NICK.discard(uid)
        CHECK_STATE[uid] = {"step": "amount"}
        return await show(c, T(lang, "ck_ask_amount", lo=fmt(CHECK_MIN_C), hi=fmt(CHECK_MAX_C)),
                          cancel_kb)
    if act == "n" and len(parts) == 3 and parts[2].isdigit():
        return await finish_check(c, uid, int(parts[2]))
    if act == "list":
        rows = await pool.fetch("SELECT code, amount, total, used, status FROM checks "
                                "WHERE creator=$1 ORDER BY created DESC LIMIT 10", uid)
        kb_rows = [[ib(f"{'🟢' if r['status'] == 'active' else '⚪'} {fmt(r['amount'])} $ × "
                       f"{r['total']} ({r['used']}/{r['total']})", f"ck:v:{r['code']}")]
                   for r in rows]
        kb_rows.append([ib(T(lang, "back"), "m:checks")])
        text = T(lang, "ck_list_title") if rows else T(lang, "ck_list_empty")
        return await show(c, text, InlineKeyboardMarkup(inline_keyboard=kb_rows))
    if act == "v" and len(parts) == 3:
        return await screen_check_view(c, uid, parts[2])
    if act == "rv" and len(parts) == 3:
        back = await revoke_check(uid, parts[2])
        if not back:
            return await c.answer(T(lang, "ck_gone"), show_alert=True)
        await c.answer(T(lang, "ck_revoked", a=fmt(back)), show_alert=True)
        return await screen_check_view(c, uid, parts[2])
    await c.answer()


@dp.message(F.text, waiting_check)
async def check_input(m: Message):
    uid = m.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    st_ = CHECK_STATE[uid]
    if st_["step"] == "amount":
        cents = parse_money(m.text)
        if cents is None or not CHECK_MIN_C <= cents <= CHECK_MAX_C:
            return await m.answer(T(lang, "ck_bad"), parse_mode=None)
        st_.update(step="count", amount=cents)
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [ib(str(n), f"ck:n:{n}") for n in (1, 5, 10)],
            [ib(str(n), f"ck:n:{n}") for n in (25, 50, 100)],
            [ib(T(lang, "ck_cancel"), "m:checks")]])
        return await m.answer(T(lang, "ck_ask_count", a=fmt(cents), mx=CHECK_MAX_N),
                              reply_markup=kb)
    if not m.text.strip().isdigit():
        return await m.answer(T(lang, "ck_bad"), parse_mode=None)
    await finish_check(m, uid, int(m.text.strip()))


@dp.inline_query()
async def inline_checks(q: InlineQuery):
    """«Создать из чата»: в любом чате @бот выдаёт ваши активные чеки для отправки.
    Нужно включить inline-режим у бота в @BotFather (/setinline)."""
    uid = q.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    rows = await pool.fetch("SELECT code, amount, total, used FROM checks WHERE creator=$1 "
                            "AND status='active' ORDER BY created DESC LIMIT 20", uid)
    results = []
    for r in rows:
        link = await check_link(r["code"])
        left = r["total"] - r["used"]
        results.append(InlineQueryResultArticle(
            id=r["code"], title=f"🧾 {fmt(r['amount'])} $ × {left}",
            description=T(lang, "ck_msg", a=fmt(r["amount"])),
            input_message_content=InputTextMessageContent(
                message_text=T(lang, "ck_msg", a=fmt(r["amount"])), parse_mode=None),
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text=T(lang, "ck_get", a=fmt(r["amount"])), url=link)]])))
    button = InlineQueryResultsButton(text=T(lang, "ck_create"), start_parameter="checks")
    await q.answer(results, cache_time=0, is_personal=True, button=button)


# ---------- админка (только ADMIN_ID) ----------
# ---------- вывод (заявки, выплата вручную) ----------
WD_STATE = {}                    # uid -> {"step": "amount"|"details", "amount": cents}


def waiting_wd(m: Message) -> bool:
    t = m.text or ""
    return (m.from_user.id in WD_STATE and not t.startswith("/")
            and t not in ACTION_BY_TEXT)


@dp.callback_query(F.data == "wd:start")
async def wd_start(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    if u["balance"] < MIN_WD_C:
        return await c.answer(T(lang, "wd_bad", m=fmt(MIN_WD_C)), show_alert=True)
    CHECK_STATE.pop(uid, None)
    AWAIT_NICK.discard(uid)
    WD_STATE[uid] = {"step": "amount"}
    await c.answer()
    await c.message.answer(T(lang, "wd_ask", m=fmt(MIN_WD_C), bal=fmt(u["balance"])))


async def create_withdrawal(uid, cents, details):
    """Атомарно списываем баланс и создаём заявку. None — не хватило средств."""
    async with pool.acquire() as conn, conn.transaction():
        ok = await conn.fetchval(
            "UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1 RETURNING 1",
            cents, uid)
        if not ok:
            return None
        wid = await conn.fetchval(
            "INSERT INTO withdrawals(user_id, amount, details) VALUES($1,$2,$3) RETURNING id",
            uid, cents, details)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'withdraw',$2)",
                           uid, -cents)
        return wid


@dp.message(F.chat.type == "private", F.text, waiting_wd)
async def wd_input(m: Message):
    uid = m.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    s_ = WD_STATE[uid]
    if s_["step"] == "amount":
        cents = parse_money(m.text)
        if cents is None or cents < MIN_WD_C:
            return await m.answer(T(lang, "wd_bad", m=fmt(MIN_WD_C)))
        if cents > u["balance"]:
            return await m.answer(T(lang, "no_funds"))
        s_.update(step="details", amount=cents)
        return await m.answer(T(lang, "wd_details", a=fmt(cents)))
    details = (m.text or "").strip()[:200]
    if len(details) < 3:
        return await m.answer(T(lang, "wd_bad_details"))
    WD_STATE.pop(uid, None)
    wid = await create_withdrawal(uid, s_["amount"], details)
    if not wid:
        return await m.answer(T(lang, "no_funds"))
    await m.answer(T(lang, "wd_sent", id=wid, a=fmt(s_["amount"])))
    if ADMIN_ID:
        kb = InlineKeyboardMarkup(inline_keyboard=[[
            ib("✅ Выплачено", f"wdok:{wid}"), ib("❌ Отклонить", f"wdno:{wid}")]])
        try:
            await bot.send_message(
                ADMIN_ID,
                f"💸 Заявка на вывод #{wid}\nИгрок: <a href=\"tg://user?id={uid}\">"
                f"{html.escape(m.from_user.full_name)}</a> ({uid})\n"
                f"Сумма: <b>{fmt(s_['amount'])} $</b>\nРеквизиты: {html.escape(details)}",
                reply_markup=kb)
        except Exception:
            logging.exception("withdraw admin notify failed")


@dp.callback_query(F.data.startswith(("wdok:", "wdno:")))
async def wd_decide(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    kind, _, sid = c.data.partition(":")
    wid = int(sid)
    paid = kind == "wdok"
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.fetchrow(
            "UPDATE withdrawals SET status=$2 WHERE id=$1 AND status='pending' "
            "RETURNING user_id, amount", wid, "paid" if paid else "rejected")
        if r and not paid:                      # отказ: возвращаем деньги, вывод в истории гасим
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2",
                               r["amount"], r["user_id"])
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'withdraw',$2)",
                               r["user_id"], r["amount"])
    if not r:
        return await c.answer("Уже обработано", show_alert=True)
    await c.answer()
    try:
        await c.message.edit_text(c.message.html_text + ("\n\n✅ ВЫПЛАЧЕНО" if paid else "\n\n❌ ОТКЛОНЕНО"),
                                  reply_markup=None)
    except Exception:
        pass
    try:
        lang = (await get_user(r["user_id"]))["lang"]
        await bot.send_message(r["user_id"], T(lang, "wd_paid" if paid else "wd_rejected",
                                               id=wid, a=fmt(r["amount"])))
    except Exception:
        logging.exception("withdraw user notify failed")


@dp.message(Command("rtp"))
async def cmd_rtp(m: Message):
    """Админ: реальные частоты бросков и фактический возврат игрокам по исходам (1 бросок)."""
    if not is_admin(m.from_user.id):
        return
    lines = []
    for gkey, g in GAMES.items():
        rows = await pool.fetch("SELECT value, count(*) AS c FROM rolls WHERE game=$1 "
                                "GROUP BY value", gkey)
        cnt = {r["value"]: r["c"] for r in rows}
        total = sum(cnt.values())
        if total < 100:
            lines.append(f"{g['emoji']} мало данных ({total} бросков, нужно 100+)")
            continue
        res = []
        for i, (name, pred) in enumerate(g["outcomes"][1]):
            p = sum(c for v, c in cnt.items() if pred([v])) / total
            res.append((p * mult(gkey, 1, i) * (1 - COMMISSION), name, p))
        res.sort(reverse=True)
        top = "; ".join(f"{n} {r * 100:.0f}%" for r, n, _ in res[:3])
        lines.append(f"{g['emoji']} бросков {total}. Самые выгодные игроку: {top}")
    await m.answer("📊 Фактический возврат игрокам (100% = казино в ноль, ниже = вы в плюсе; "
                   "ожидаем около 85%)\n\n" + "\n".join(lines), parse_mode=None)


@dp.message(Command("resetbalances"))
async def cmd_reset_balances(m: Message):
    """Админ: обнулить баланс у всех игроков (с подтверждением)."""
    if not is_admin(m.from_user.id):
        return
    r = await pool.fetchrow(
        "SELECT COUNT(*) FILTER (WHERE balance > 0) AS n, COALESCE(SUM(balance), 0) AS s FROM users")
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        ib("✅ Да, обнулить всем", "resetbal:yes"), ib("Отмена", "resetbal:no")]])
    await m.answer(
        f"⚠️ Обнулить ВСЁ у ВСЕХ игроков?\n\nИгроков с балансом: {r['n']}\n"
        f"Общая сумма балансов: {fmt(r['s'])} $\n\n"
        "Будет сброшено: баланс, оборот и VIP-ранг, накопленный рейкбек и реф. доход, "
        "счётчик выданных бонусов, прогресс релоада/еженедельного/ежемесячного.\n"
        "Не затрагиваются: рефералы (кто кого привёл), история операций, заявки на вывод.\n\n"
        "Действие необратимо. Перед этим сделайте /backup.", reply_markup=kb)


@dp.callback_query(F.data.in_({"resetbal:yes", "resetbal:no"}))
async def reset_balances_confirm(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    if c.data == "resetbal:no":
        await c.answer()
        return await c.message.edit_text("Отменено.", reply_markup=None)
    async with pool.acquire() as conn, conn.transaction():
        # в истории каждого игрока остаётся запись «Списание» на сумму баланса
        await conn.execute(
            "INSERT INTO tx(user_id, kind, amount) SELECT id, 'take', -balance "
            "FROM users WHERE balance > 0")
        res = await conn.execute(
            "UPDATE users SET balance = 0, turnover = 0, rb_units = 0, ref_units = 0, "
            "bonus_total = 0, rl_at = NULL, rl_turn = 0, wk_at = NULL, wk_turn = 0, "
            "mo_at = NULL, mo_turn = 0")
    await c.answer()
    await c.message.edit_text(f"✅ Всё обнулено ({res}).", reply_markup=None)


@dp.message(Command("bank"))
async def cmd_bank(m: Message):
    """Админ: сколько вы должны игрокам и в плюсе ли казино."""
    if not is_admin(m.from_user.id):
        return
    b = await pool.fetchrow(
        "SELECT COALESCE(SUM(balance),0) AS liab, COUNT(*) FILTER (WHERE balance > 0) AS n "
        "FROM users")
    t = await pool.fetchrow(
        "SELECT COALESCE(SUM(amount) FILTER (WHERE kind='deposit'),0) AS dep, "
        "COALESCE(-SUM(amount) FILTER (WHERE kind='withdraw'),0) AS wd FROM tx")
    w = await pool.fetchrow(
        "SELECT COUNT(*) AS n, COALESCE(SUM(amount),0) AS s FROM withdrawals "
        "WHERE status='pending'")
    net = t["dep"] - t["wd"] - b["liab"]
    await m.answer(
        f"🏦 Банк\n\nДолг игрокам (сумма балансов): {fmt(b['liab'])} $ ({b['n']} игроков)\n"
        f"Пополнено всего: {fmt(t['dep'])} $\nВыведено и в заявках: {fmt(t['wd'])} $\n"
        f"Заявок ждут выплаты: {w['n']} на {fmt(w['s'])} $\n\n"
        f"Ваш результат, если все выведут баланс сейчас: {fmt(net)} $")


ADMIN_STATE = {}                 # uid -> "give" | "take" | "info"
ADMIN_ID_RE = re.compile(r"^\s*(\d{1,15})\s*$")
ADMIN_ID_AMOUNT_RE = re.compile(r"^\s*(\d{1,15})\s+(\d+(?:[.,]\d{1,2})?)\s*\$?\s*$")


def is_admin(uid) -> bool:
    return bool(ADMIN_ID) and uid == ADMIN_ID


def admin_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib("➕ Выдать валюту", "adm:give"), ib("➖ Списать валюту", "adm:take")],
        [ib("🔎 Игрок по ID", "adm:info")],
    ])


ADMIN_HINT = {
    "give": "➕ Выдача валюты\n\nОтправьте: ID сумма\nНапример: 8481502306 5.5",
    "take": "➖ Списание валюты\n\nОтправьте: ID сумма\nНапример: 8481502306 5.5",
    "info": "🔎 Отправьте ID игрока",
}


async def admin_adjust(target, cents, kind):
    """Выдача/списание по ID. Возвращает (ok, баланс_после | текущий_баланс | None)."""
    async with pool.acquire() as conn, conn.transaction():
        bal = await conn.fetchval("SELECT balance FROM users WHERE id=$1 FOR UPDATE", target)
        if bal is None:
            return False, None                       # игрок не найден
        delta = cents if kind == "give" else -cents
        if bal + delta < 0:
            return False, bal                        # нельзя уйти в минус
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", delta, target)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,$2,$3)",
                           target, kind, delta)
        return True, bal + delta


async def admin_player_card(target):
    r = await pool.fetchrow(
        "SELECT id, balance, turnover, bonus_total, created, full_name, nick, referrer, "
        "(SELECT count(*) FROM users WHERE referrer=$1) AS refs, "
        "COALESCE((SELECT SUM(amount) FROM tx WHERE user_id=$1 AND kind='deposit'), 0) AS dep "
        "FROM users WHERE id=$1", target)
    if not r:
        return None
    return (f"👤 {html.escape(r['full_name'] or '—')}"
            + (f" ({html.escape(r['nick'])})" if r["nick"] else "") + "\n"
            f"🆔 <code>{r['id']}</code>\n🕒 Регистрация: {r['created']:%d.%m.%Y}\n\n"
            f"💰 Баланс: {fmt(r['balance'])} $\n📊 Оборот: {fmt(r['turnover'])} $\n"
            f"📥 Пополнений: {fmt(r['dep'])} $\n🎁 Бонусов: {fmt(r['bonus_total'])} $\n"
            f"👥 Рефералов: {r['refs']}" + (f"\n🔗 Пригласил: {r['referrer']}" if r["referrer"] else ""))


async def admin_do(m: Message, kind, target, cents):
    ok, bal = await admin_adjust(target, cents, kind)
    if bal is None:
        return await m.answer("❌ Игрок с таким ID не найден (он должен хотя бы раз запустить бота)")
    if not ok:
        return await m.answer(f"❌ Недостаточно средств у игрока (баланс {fmt(bal)} $)")
    sign = "+" if kind == "give" else "−"
    await m.answer(f"✅ {target}: {sign}{fmt(cents)} $\n👛 Баланс: {fmt(bal)} $",
                   reply_markup=admin_kb())
    if kind == "give":                               # уведомляем игрока
        try:
            u = await get_user(target)
            await bot.send_message(target, T(u["lang"], "wallet_text", bal=fmt(bal)))
        except Exception:
            logging.info("admin notify failed for %s", target)


@dp.message(Command("admin"))
async def cmd_admin(m: Message):
    if not is_admin(m.from_user.id):
        return
    ADMIN_STATE.pop(m.from_user.id, None)
    await m.answer("🛠 Админка", reply_markup=admin_kb())


@dp.callback_query(F.data.startswith("adm:"))
async def adm_nav(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    act = c.data[4:]
    if act not in ADMIN_HINT:
        return await c.answer()
    AWAIT_NICK.discard(c.from_user.id)
    CHECK_STATE.pop(c.from_user.id, None)
    ADMIN_STATE[c.from_user.id] = act
    await c.answer()
    await c.message.answer(ADMIN_HINT[act], parse_mode=None)


def waiting_admin(m: Message) -> bool:
    t = m.text or ""
    return (is_admin(m.from_user.id) and m.from_user.id in ADMIN_STATE
            and not t.startswith("/") and t not in ACTION_BY_TEXT)


@dp.message(F.text, waiting_admin)
async def admin_input(m: Message):
    uid = m.from_user.id
    mode = ADMIN_STATE[uid]
    if mode == "info":
        mt = ADMIN_ID_RE.match(m.text)
        if not mt:
            return await m.answer("Отправьте числовой ID", parse_mode=None)
        card = await admin_player_card(int(mt.group(1)))
        return await m.answer(card or "❌ Игрок не найден", reply_markup=admin_kb())
    mt = ADMIN_ID_AMOUNT_RE.match(m.text)
    cents = round(float(mt.group(2).replace(",", ".")) * 100) if mt else 0
    if not mt or cents <= 0:
        return await m.answer("Формат: ID сумма, например 8481502306 5.5", parse_mode=None)
    await admin_do(m, mode, int(mt.group(1)), cents)


@dp.callback_query(F.data == "noop")
async def noop(c: CallbackQuery):
    await c.answer()


@dp.callback_query(F.data.startswith("vip:"))
async def vip_nav(c: CallbackQuery):
    try:
        i = int(c.data[4:])
    except ValueError:
        return await c.answer()
    await screen_vip(c, c.from_user.id, max(0, min(i, len(RANKS) - 1)))


@dp.callback_query(F.data == "vipmore")
async def vip_more(c: CallbackQuery):
    u = await get_user(c.from_user.id)
    await show(c, T(u["lang"], "vip_more"), InlineKeyboardMarkup(
        inline_keyboard=[[ib(T(u["lang"], "back"), "vip:0")]]))


# ---------- релоад / еженедельный / ежемесячный ----------
# вид -> (колонка, % от оценочной прибыли казино); прибыль = EDGE_EST от оборота
VB = {"reload": ("rl", 10), "weekly": ("wk", 7), "monthly": ("mo", 3)}
VB_DAYS = {"weekly": 7, "monthly": 30}          # у релоада срок зависит от ранга
EDGE_PCT = round(EDGE_EST * 100)                # 5


def left_str(td, lang) -> str:
    mins = max(1, int(td.total_seconds() // 60) + 1)
    d, rem = divmod(mins, 1440)
    h, m = divmod(rem, 60)
    u = ("д", "ч", "мин") if lang == "ru" else ("d", "h", "min")
    if d:
        return f"{d} {u[0]} {h} {u[1]}"
    return f"{h} {u[1]} {m} {u[2]}" if h else f"{m} {u[2]}"


async def vb_row(conn, uid, kind, lock=False):
    c = VB[kind][0]
    return await conn.fetchrow(
        f"SELECT turnover, {c}_at AS t_at, {c}_turn AS t_turn, now() AS t_now "
        f"FROM users WHERE id=$1" + (" FOR UPDATE" if lock else ""), uid)


def vb_calc(kind, row):
    """-> (доступно центов, оборот с прошлой выдачи, сколько ждать | None, срок в днях)."""
    days = RANKS[rank_of(row["turnover"])]["reload"] if kind == "reload" else VB_DAYS[kind]
    # до первой выдачи считаем оборот с момента открытия бонуса рангом
    base = row["t_turn"] if row["t_at"] is not None else RANKS[UNLOCK[kind]]["need"]
    delta = max(0, row["turnover"] - base)
    avail = delta * EDGE_PCT * VB[kind][1] // 10000
    wait = None
    if row["t_at"] is not None:
        left = row["t_at"] + timedelta(days=days) - row["t_now"]
        if left.total_seconds() > 0:
            wait = left
    return avail, delta, wait, days


async def screen_vbonus(ev, uid, kind):
    u = await get_user(uid)
    lang = u["lang"]
    need = UNLOCK[kind]
    if rank_of(u["turnover"]) < need:
        return await alert(ev, T(lang, "locked", rank=RANKS[need][lang]))
    avail, delta, wait, days = vb_calc(kind, await vb_row(pool, uid, kind))
    text = T(lang, "vb_text", title=T(lang, kind + "_btn"), pct=VB[kind][1], days=days,
             turn=fmt(delta), a=fmt(avail))
    rows = []
    if wait:
        text += "\n\n" + T(lang, "vb_wait", t=left_str(wait, lang))
    elif avail > 0:
        rows.append([ib(T(lang, "rb_claim", a=fmt(avail)), f"vbc:{kind}")])
    else:
        text += "\n\n" + T(lang, "vb_none")
    rows.append([ib(T(lang, "back"), "vip:0")])
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=rows))


@dp.callback_query(F.data.startswith("vbc:"))
async def vb_claim(c: CallbackQuery):
    uid = c.from_user.id
    kind = c.data[4:]
    if kind not in VB:
        return await c.answer()
    u = await get_user(uid)
    lang = u["lang"]
    need = UNLOCK[kind]
    col = VB[kind][0]
    got = 0
    async with pool.acquire() as conn, conn.transaction():
        row = await vb_row(conn, uid, kind, lock=True)      # блокировка: двойной клик не страшен
        if rank_of(row["turnover"]) >= need:
            avail, _, wait, _ = vb_calc(kind, row)
            if avail > 0 and not wait:
                got = avail
                await conn.execute(
                    f"UPDATE users SET balance = balance + $1, bonus_total = bonus_total + $1, "
                    f"{col}_at = now(), {col}_turn = $2 WHERE id=$3", got, row["turnover"], uid)
                await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,$2,$3)",
                                   uid, kind, got)
    if not got:
        await c.answer(T(lang, "rb_none"), show_alert=True)
    else:
        await c.answer(T(lang, "vb_got", a=fmt(got)), show_alert=True)
    await screen_vbonus(c, uid, kind)


@dp.callback_query(F.data.startswith("vb:"))
async def vip_bonus(c: CallbackQuery):
    """Релоад / еженедельный / ежемесячный: закрыты рангом.
    Сама выдача этих бонусов в видео не показана — пока «Скоро»."""
    kind = c.data[3:]
    if kind not in UNLOCK:
        return await c.answer()
    u = await get_user(c.from_user.id)
    lang = u["lang"]
    need = UNLOCK[kind]
    if rank_of(u["turnover"]) < need:
        return await c.answer(T(lang, "locked", rank=RANKS[need][lang]), show_alert=True)
    await screen_vbonus(c, c.from_user.id, kind)


@dp.callback_query(F.data == "rb")
async def rb_open(c: CallbackQuery):
    await screen_rakeback(c, c.from_user.id)


@dp.callback_query(F.data == "rb:claim")
async def rb_claim(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    got = await claim_rakeback(uid)
    if not got:
        return await c.answer(T(u["lang"], "rb_none"), show_alert=True)
    await c.answer(T(u["lang"], "rb_got", a=fmt(got)), show_alert=True)
    await screen_rakeback(c, uid)


@dp.callback_query(F.data.startswith("pl:"))
async def profile_lang(c: CallbackQuery):
    uid = c.from_user.id
    lang = c.data[3:]
    if lang not in TXT:
        return await c.answer()
    await get_user(uid)
    await pool.execute("UPDATE users SET lang=$1 WHERE id=$2", lang, uid)
    await screen_profile(c, uid)
    await c.message.answer(T(lang, "lang_ok"), reply_markup=reply_kb(lang))


@dp.callback_query(F.data.startswith("pn:"))
async def name_mode(c: CallbackQuery):
    uid = c.from_user.id
    mode = c.data[3:]
    u = await get_user(uid)
    if mode not in ("anon", "tg", "nick"):
        return await c.answer()
    if mode == "nick" and not u["nick"]:
        return await c.answer(T(u["lang"], "nick_first"), show_alert=True)
    await pool.execute("UPDATE users SET name_mode=$1 WHERE id=$2", mode, uid)
    await screen_name_settings(c, uid)


@dp.callback_query(F.data == "pnick")
async def nick_ask(c: CallbackQuery):
    u = await get_user(c.from_user.id)
    AWAIT_NICK.add(c.from_user.id)
    CHECK_STATE.pop(c.from_user.id, None)
    await c.answer()
    await c.message.answer(T(u["lang"], "nick_prompt"))


def waiting_nick(m: Message) -> bool:
    t = m.text or ""
    return (m.from_user.id in AWAIT_NICK and not t.startswith("/")
            and t not in ACTION_BY_TEXT)


@dp.message(F.text, waiting_nick)
async def nick_set(m: Message):
    uid = m.from_user.id
    u = await get_user(uid)
    nick = m.text.strip()
    if not NICK_RE.match(nick):
        return await m.answer(T(u["lang"], "nick_bad"), parse_mode=None)
    AWAIT_NICK.discard(uid)
    await pool.execute("UPDATE users SET nick=$1, name_mode='nick' WHERE id=$2", nick, uid)
    await screen_name_settings(m, uid)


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


@dp.message(F.chat.type == "private", F.text.regexp(r"(?i)^(ставка|stake|bet)(\s|$)"))
async def text_bet(m: Message):
    await apply_bet(m, re.sub(r"(?i)^(ставка|stake|bet)\s*", "", m.text))


@dp.message(F.chat.type == "private", F.text.regexp(r"^\d+([.,]\d{1,2})?$"))
async def bare_number(m: Message):
    await apply_bet(m, m.text)


# ---------- обязательная подписка на официальный канал ----------
SUB_OK: dict = {}              # uid -> до какого времени подписка считается проверенной
PENDING_START: dict = {}       # uid -> /start с реф. ссылкой, пришедший до подписки


async def is_subscribed(uid: int) -> bool:
    if time.time() < SUB_OK.get(uid, 0):
        return True
    try:
        mem = await bot.get_chat_member(REQUIRED_CHANNEL, uid)
    except Exception as e:
        # неверный канал / бот не админ: не блокируем всех, но пишем в лог
        logging.warning("sub check failed (бот админ канала? REQUIRED_CHANNEL верный?): %s", e)
        return True
    ok = mem.status in ("member", "administrator", "creator") or (
        mem.status == "restricted" and getattr(mem, "is_member", False))
    if ok:
        SUB_OK[uid] = time.time() + 600
    return ok


async def gate_lang(user) -> str:
    lang = await pool.fetchval("SELECT lang FROM users WHERE id=$1", user.id)
    if lang:
        return lang
    return "ru" if (user.language_code or "ru")[:2] in ("ru", "uk", "be", "kk") else "en"


def gate_kb(lang):
    rows = []
    if SUB_URL:
        rows.append([InlineKeyboardButton(text=T(lang, "sub_btn"), url=SUB_URL)])
    rows.append([ib(T(lang, "sub_check"), "subcheck")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


class SubGate(BaseMiddleware):
    async def __call__(self, handler, event, data):
        user = event.from_user
        if isinstance(event, Message) and event.successful_payment:
            return await handler(event, data)         # оплата не должна теряться из-за подписки
        if not REQUIRED_CHANNEL or user is None or user.is_bot or is_admin(user.id):
            return await handler(event, data)
        if isinstance(event, CallbackQuery):
            if event.data == "subcheck":
                return await handler(event, data)
            chat = event.message.chat if event.message else None
        else:
            chat = event.chat
            if chat.type != "private":                # в чатах молча не мешаем
                return await handler(event, data)
        if await is_subscribed(user.id):
            return await handler(event, data)
        lang = await gate_lang(user)
        if isinstance(event, CallbackQuery):
            await event.answer(T(lang, "sub_no"), show_alert=True)
            if chat and chat.type == "private":
                await event.message.answer(T(lang, "sub_text"), reply_markup=gate_kb(lang))
            return
        if (event.text or "").startswith("/start") and len(PENDING_START) < 5000:
            PENDING_START[user.id] = event        # запомним реф. ссылку / чек
        await event.answer(T(lang, "sub_text"), reply_markup=gate_kb(lang))


dp.message.outer_middleware(SubGate())
dp.callback_query.outer_middleware(SubGate())


@dp.callback_query(F.data == "subcheck")
async def sub_check(c: CallbackQuery):
    user = c.from_user
    lang = await gate_lang(user)
    if REQUIRED_CHANNEL and not is_admin(user.id):
        SUB_OK.pop(user.id, None)                     # проверяем заново
        if not await is_subscribed(user.id):
            return await c.answer(T(lang, "sub_no"), show_alert=True)
    await c.answer()
    try:
        await c.message.delete()
    except Exception:
        pass
    pending = PENDING_START.pop(user.id, None)
    if pending:                                       # вернёмся к /start с реф. ссылкой
        try:
            return await dp.feed_update(bot, Update(update_id=0, message=pending))
        except Exception:
            logging.exception("pending start replay failed")
    u = await get_user(user.id)
    await pool.execute("UPDATE users SET full_name=$1 WHERE id=$2", user.full_name, user.id)
    await c.message.answer(T(u["lang"], "welcome"), reply_markup=reply_kb(u["lang"]))
    await screen_main(c.message, user.id)


# ---------- заработок на чатах ----------
GROUP_TYPES = ("group", "supergroup")
JOINED = ("member", "administrator", "creator", "restricted")
LEFT = ("left", "kicked")


async def screen_earn(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    rows = await pool.fetch(
        "SELECT c.chat_id, c.title, (SELECT count(*) FROM users WHERE ref_chat=c.chat_id) AS n "
        "FROM chats c WHERE c.owner=$1 AND c.active ORDER BY c.added DESC LIMIT 20", uid)
    text = T(lang, "earn_text") + "\n\n"
    if rows:
        text += T(lang, "earn_chats") + "\n" + "\n".join(
            f"• {html.escape(r['title'] or str(r['chat_id']))} — {r['n']}" for r in rows)
    else:
        text += T(lang, "earn_none")
    add_url = f"https://t.me/{await bot_username()}?startgroup=true&admin=invite_users"
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=T(lang, "earn_add"), url=add_url)],
        [ib(T(lang, "earn_refs"), "m:ref"), ib(T(lang, "ctop_btn"), "m:ctop")],
        [ib(T(lang, "back"), "m:main")]]))


async def screen_chat_top(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    rows = await pool.fetch(
        "SELECT c.title, c.chat_id, count(u.id) AS n, coalesce(sum(u.turnover), 0) AS t "
        "FROM chats c LEFT JOIN users u ON u.ref_chat = c.chat_id WHERE c.active "
        "GROUP BY c.chat_id, c.title HAVING coalesce(sum(u.turnover), 0) > 0 "
        "ORDER BY t DESC, n DESC LIMIT 10")
    if rows:
        lines = [f"{MEDALS[i]} {html.escape((r['title'] or str(r['chat_id']))[:30])} — "
                 f"{fmt(r['t'])} $ · 👥 {r['n']}" for i, r in enumerate(rows)]
        text = T(lang, "ctop_title") + "\n\n" + "\n".join(lines)
    else:
        text = T(lang, "ctop_empty")
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "back"), "m:earn")]]))


@dp.my_chat_member()
async def bot_chat_status(ev: ChatMemberUpdated):
    """Бота добавили в чат / убрали из чата."""
    if ev.chat.type not in GROUP_TYPES:
        return
    new, old = ev.new_chat_member.status, ev.old_chat_member.status
    if new in JOINED and not ev.from_user.is_bot:
        owner = ev.from_user.id
        u = await get_user(owner)
        # владелец — тот, кто добавил; при повторном добавлении после удаления — новый
        await pool.execute(
            "INSERT INTO chats(chat_id, title, owner) VALUES($1,$2,$3) "
            "ON CONFLICT(chat_id) DO UPDATE SET title=EXCLUDED.title, active=TRUE, "
            "owner = CASE WHEN chats.active THEN chats.owner ELSE EXCLUDED.owner END",
            ev.chat.id, ev.chat.title, owner)
        if old in LEFT:
            try:
                await bot.send_message(
                    ev.chat.id, T(u["lang"], "grp_added"),
                    reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
                        text=T(u["lang"], "grp_open"),
                        url=f"https://t.me/{await bot_username()}?start=")]]))
            except Exception:
                logging.exception("chat welcome failed")
    elif new in LEFT:
        await pool.execute("UPDATE chats SET active=FALSE WHERE chat_id=$1", ev.chat.id)


async def chat_join(chat, user):
    """Новый участник чата, которого нет в боте, становится рефералом владельца чата."""
    if user.is_bot or chat.type not in GROUP_TYPES:
        return
    owner = await pool.fetchval("SELECT owner FROM chats WHERE chat_id=$1 AND active", chat.id)
    if not owner or owner == user.id:
        return
    await pool.execute(
        "INSERT INTO users(id, referrer, ref_chat, full_name) VALUES($1,$2,$3,$4) "
        "ON CONFLICT DO NOTHING", user.id, owner, chat.id, user.full_name)


@dp.chat_member()
async def on_chat_member(ev: ChatMemberUpdated):
    """Работает, если бот — админ чата."""
    if ev.old_chat_member.status in LEFT and ev.new_chat_member.status in JOINED:
        await chat_join(ev.chat, ev.new_chat_member.user)


@dp.message(F.new_chat_members)
async def on_new_members(m: Message):
    """Служебное сообщение «вступил в чат» (приходит и без прав админа)."""
    for user in m.new_chat_members:
        await chat_join(m.chat, user)


# ---------- бонус спин (раз в сутки) ----------
SPIN_COOLDOWN = timedelta(hours=24)
# значение 🎰 -> (название, приз в центах)
SPIN_PRIZES = {43: ("🍋🍋🍋", 100), 22: ("🍇🍇🍇", 200), 1: ("🅱️🅱️🅱️ BAR", 500), 64: ("7️⃣7️⃣7️⃣", 1000)}


def fmt_left(td) -> str:
    mins = max(1, int(td.total_seconds() // 60) + 1)
    h, m = divmod(mins, 60)
    return f"{h} ч {m} мин" if h else f"{m} мин"


async def screen_bonus(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    row = await pool.fetchrow(
        "SELECT spin_at, now() AS now FROM users WHERE id=$1", uid)
    text = T(lang, "spin_text", p1=fmt(SPIN_PRIZES[43][1]), p2=fmt(SPIN_PRIZES[22][1]),
             p3=fmt(SPIN_PRIZES[1][1]), p4=fmt(SPIN_PRIZES[64][1]))
    rows = []
    left = row["spin_at"] and row["spin_at"] + SPIN_COOLDOWN - row["now"]
    if left and left.total_seconds() > 0:
        text += "\n\n" + T(lang, "spin_wait", t=fmt_left(left))
    else:
        rows.append([ib(T(lang, "spin_btn"), "spin")])
    rows.append([ib(T(lang, "back"), "m:main")])
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=rows))


@dp.callback_query(F.data == "spin")
async def spin(c: CallbackQuery):
    uid = c.from_user.id
    u = await get_user(uid)
    lang = u["lang"]
    if LOCKS[uid].locked():
        return await c.answer(T(lang, "wait"))
    async with LOCKS[uid]:
        prev = await pool.fetchval("SELECT spin_at FROM users WHERE id=$1", uid)
        # атомарно «занимаем» спин ДО броска: двойное нажатие невозможно
        ok = await pool.fetchval(
            "UPDATE users SET spin_at = now() WHERE id=$1 AND "
            "(spin_at IS NULL OR spin_at <= now() - $2::interval) RETURNING 1",
            uid, SPIN_COOLDOWN)
        if not ok:
            await c.answer(T(lang, "spin_used"), show_alert=True)
            return await screen_bonus(c, uid)
        await c.answer()
        try:
            msg = await bot.send_dice(c.message.chat.id, emoji="🎰")
            value = msg.dice.value
            await asyncio.sleep(3)                    # ждём анимацию
        except Exception:
            logging.exception("bonus spin failed")
            await pool.execute("UPDATE users SET spin_at=$2 WHERE id=$1", uid, prev)
            return await bot.send_message(c.message.chat.id, T(lang, "spin_err"))
        prize = SPIN_PRIZES.get(value)
        if prize:
            name, cents = prize
            await add_balance(uid, cents, "spin")
            await pool.execute("UPDATE users SET bonus_total = bonus_total + $1 WHERE id=$2",
                               cents, uid)
            text = T(lang, "spin_win", c=name, p=fmt(cents))
        else:
            text = T(lang, "spin_lose")
        if is_admin(uid):
            text += f"\n🔧 value: {value}"
        await bot.send_message(c.message.chat.id, text)


# ---------- прямой эфир ставок (канал) ----------
live_queue: asyncio.Queue = asyncio.Queue(maxsize=50)


def live_push(text: str):
    """Кладём пост в очередь; если эфир забит — выкидываем самый старый."""
    if not LIVE_CHANNEL:
        return
    try:
        live_queue.put_nowait(text)
    except asyncio.QueueFull:
        try:
            live_queue.get_nowait()
            live_queue.put_nowait(text)
        except Exception:
            pass


async def live_post(uid, gkey, name, stake, won, prize=0, x=None):
    """Формируем пост о завершённой ставке. Никогда не должен ломать игру."""
    if not LIVE_CHANNEL:
        return
    try:
        r = await pool.fetchrow(
            "SELECT name_mode, nick, full_name FROM users WHERE id=$1", uid)
        who = html.escape(public_name(r, "ru"))
        head = f"{GAMES[gkey]['emoji']} <b>{html.escape(name)}</b>\n👤 {who}\n"
        if won:
            body = f"💵 Ставка: {fmt(stake)} $ → ✅ <b>+{fmt(prize)} $</b> (x{x:g})"
        else:
            body = f"💵 Ставка: {fmt(stake)} $ → ❌ проигрыш"
        live_push(head + body)
    except Exception:
        logging.exception("live_post failed")


async def live_loop():
    """Шлём в канал не чаще раза в 3 с (лимиты Telegram)."""
    while True:
        text = await live_queue.get()
        try:
            await bot.send_message(LIVE_CHANNEL, text, disable_notification=True)
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
            live_push(text)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logging.warning("live channel send failed: %s", e)
        await asyncio.sleep(3)


# ---------- ставка на исход ----------
@dp.callback_query(F.data.startswith("o:"))
async def place_bet(c: CallbackQuery):
    uid = c.from_user.id
    try:
        _, gkey, nthrows, idx = c.data.split(":")
        game = GAMES[gkey]
        n = int(nthrows)
        if n not in game["layouts"]:
            raise ValueError
        name, pred = game["outcomes"][n][int(idx)]
        if int(idx) < 0:
            raise IndexError
            raise ValueError
    except (ValueError, KeyError, IndexError):
        return await c.answer()                      # устаревшая кнопка
    if LOCKS[uid].locked():
        u = await get_user(uid)
        return await c.answer(T(u["lang"], "wait"))
    async with LOCKS[uid]:
        u = await get_user(uid)
        lang = u["lang"]
        stake = u["bet"] * n                        # n бросков = n ставок
        if MAX_WIN_C:                               # лимит возможного выигрыша под размер банка
            potential = round(stake * mult(gkey, n, int(idx)) * (1 - COMMISSION))
            if potential > MAX_WIN_C:
                b = int(MAX_WIN_C / (mult(gkey, n, int(idx)) * (1 - COMMISSION)) / n)
                text = (T(lang, "max_win", w=fmt(MAX_WIN_C), b=fmt(b)) if b >= MIN_BET_C
                        else T(lang, "max_win_na", w=fmt(MAX_WIN_C)))
                return await c.answer(text, show_alert=True)
        try:
            taken = await try_take(uid, stake)      # списываем ДО броска
        except Exception:
            logging.exception("try_take failed")
            return await c.answer(T(lang, "err"), show_alert=True)
        if not taken:
            return await c.answer(T(lang, "no_funds"), show_alert=True)
        await c.answer()
        try:
            values = []
            for _ in range(n):
                msg = await bot.send_dice(c.message.chat.id, emoji=game["emoji"])
                values.append(msg.dice.value)
            await asyncio.sleep(4.5)                # ждём анимацию
        except Exception:
            logging.exception("dice failed")
            await add_balance(uid, stake, "refund")  # сбой Telegram: возврат ставки
            return await bot.send_message(c.message.chat.id, T(lang, "err"))

        try:                                        # статистика бросков для /rtp
            await pool.executemany("INSERT INTO rolls(game, value) VALUES($1,$2)",
                                   [(gkey, v) for v in values])
        except Exception:
            logging.exception("roll log failed")
        won, prize, x = False, 0, None
        if pred(values):
            x = mult(gkey, n, int(idx))
            gross = round(stake * x)
            fee = round(gross * COMMISSION)
            prize = gross - fee
            won = True
            await add_balance(uid, prize, "win")
            text = T(lang, "win", o=name, p=fmt(prize), f=fmt(fee),
                     pc=f"{COMMISSION * 100:g}")
        else:
            text = T(lang, "lose", o=name, b=fmt(stake))
        if is_admin(uid):
            text += f"\n🔧 value: {values}"
        await live_post(uid, gkey, name, stake, won, prize, x)
        u = await get_user(uid)
        await bot.send_message(
            c.message.chat.id,
            f"{text}\n\n" + T(lang, "header", bet=stake_label(u["bet"], st(uid)["throws"]),
                              bal=fmt(u["balance"])),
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
    if not CP_TOKEN:                       # крипто не настроено — сразу звёзды
        return await screen_stars(ev, uid)
    btns = [ib(f"{a} $", f"d:{a}") for a in DEP_AMOUNTS]
    kb = InlineKeyboardMarkup(inline_keyboard=[btns[:3], btns[3:],
                                               [ib(T(lang, "dep_stars_btn"), "m:stars")],
                                               [ib(T(lang, "back"), "m:wallet")]])
    await show(ev, T(lang, "dep_title", lo=MIN_DEP, hi=MAX_DEP), kb)


# ---------- пополнение Telegram Stars (XTR) ----------
def stars_usd(stars: int) -> str:
    return fmt(stars * STAR_C)


async def screen_stars(ev, uid):
    u = await get_user(uid)
    lang = u["lang"]
    btns = [ib(f"{n} ⭐ → {stars_usd(n)} $", f"ds:{n}") for n in STAR_PACKS if n <= STAR_MAX]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([ib(T(lang, "back"), "m:deposit" if CP_TOKEN else "m:wallet")])
    await show(ev, T(lang, "stars_title", r=stars_usd(1), r10=stars_usd(10), mx=STAR_MAX),
               InlineKeyboardMarkup(inline_keyboard=rows))


async def send_stars_invoice(ev, uid, stars: int):
    u = await get_user(uid)
    lang = u["lang"]
    if not 1 <= stars <= STAR_MAX:
        return await alert(ev, T(lang, "stars_range", mx=STAR_MAX))
    chat_id = ev.message.chat.id if isinstance(ev, CallbackQuery) else ev.chat.id
    try:
        await bot.send_invoice(
            chat_id, title=T(lang, "stars_inv_title"),
            description=T(lang, "stars_inv_desc", a=stars_usd(stars)),
            payload=f"stars:{uid}:{stars}", provider_token="", currency="XTR",
            prices=[LabeledPrice(label=f"{stars_usd(stars)} $", amount=stars)])
    except Exception:
        logging.exception("send_invoice failed")
        return await alert(ev, T(lang, "dep_err"))
    if isinstance(ev, CallbackQuery):
        await ev.answer()


async def credit_stars(uid, stars, charge_id) -> int | None:
    """Зачисляет оплату звёздами. Идемпотентно по charge_id. None — уже зачислено."""
    cents = stars * STAR_C
    async with pool.acquire() as conn, conn.transaction():
        ins = await conn.execute(
            "INSERT INTO star_payments(charge_id, user_id, stars, amount) VALUES($1,$2,$3,$4) "
            "ON CONFLICT DO NOTHING", charge_id, uid, stars, cents)
        if ins != "INSERT 0 1":
            return None
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'deposit',$2)",
                           uid, cents)
    return cents


def parse_stars_payload(payload: str):
    mt = re.fullmatch(r"stars:(\d+):(\d+)", payload or "")
    return (int(mt.group(1)), int(mt.group(2))) if mt else None


@dp.callback_query(F.data.startswith("ds:"))
async def cb_stars(c: CallbackQuery):
    try:
        n = int(c.data[3:])
    except ValueError:
        return await c.answer()
    await send_stars_invoice(c, c.from_user.id, n)


@dp.message(F.chat.type == "private",
            F.text.regexp(r"(?i)^(звезды|звёзды|stars)\s+\d+$"))
async def text_stars(m: Message):
    await send_stars_invoice(m, m.from_user.id, int(re.search(r"\d+", m.text).group()))


@dp.pre_checkout_query()
async def pre_checkout(q: PreCheckoutQuery):
    p = parse_stars_payload(q.invoice_payload)
    ok = (q.currency == "XTR" and p is not None and p[0] == q.from_user.id
          and 1 <= q.total_amount <= STAR_MAX and p[1] == q.total_amount)
    await q.answer(ok=ok, error_message=None if ok else "Invalid payment")


@dp.message(F.successful_payment)
async def on_stars_paid(m: Message):
    sp = m.successful_payment
    p = parse_stars_payload(sp.invoice_payload)
    if sp.currency != "XTR" or p is None or p[0] != m.from_user.id:
        return logging.warning("unexpected payment: %s", sp)
    uid = m.from_user.id
    cents = await credit_stars(uid, sp.total_amount, sp.telegram_payment_charge_id)
    if cents is None:
        return
    u = await get_user(uid)
    await m.answer(T(u["lang"], "dep_ok", a=fmt(cents), bal=fmt(u["balance"])))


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


@dp.message(F.chat.type == "private", F.text.regexp(r"(?i)^(пополнить|deposit)$"))
async def text_deposit_menu(m: Message):
    await screen_deposit(m, m.from_user.id)


@dp.message(F.chat.type == "private", F.text.regexp(r"(?i)^(пополнить|deposit)\s+\d+([.,]\d{1,2})?$"))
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
    """/give 10 — себе; /give <id> <сумма> — игроку по ID (отрицательная сумма — списать)."""
    if not is_admin(m.from_user.id):
        return
    parts = (command.args or "").replace(",", ".").split()
    try:
        if len(parts) == 1:
            target, amount = m.from_user.id, float(parts[0])
        elif len(parts) == 2:
            target, amount = int(parts[0]), float(parts[1])
        else:
            raise ValueError
    except ValueError:
        return await m.answer("Формат: /give 10 или /give ID 10 (минус — списать)")
    cents = round(abs(amount) * 100)
    if cents == 0:
        return await m.answer("Сумма должна быть больше нуля")
    await get_user(m.from_user.id)
    await admin_do(m, "give" if amount > 0 else "take", target, cents)


# ---------- бэкапы ----------
BACKUP_COLS = ["id", "balance", "bet", "turnover", "bonus_total", "rb_units",
               "referrer", "ref_units", "ref_claimed"]


async def send_backup():
    rows = await pool.fetch(f"SELECT {', '.join(BACKUP_COLS)} FROM users ORDER BY id")
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(BACKUP_COLS)
    for r in rows:
        w.writerow([r[c] if r[c] is not None else "" for c in BACKUP_COLS])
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
    cols = BACKUP_COLS[1:]
    async with pool.acquire() as conn, conn.transaction():
        for r in csv.DictReader(io.StringIO(data)):
            vals = [int(r[c]) if r.get(c) not in (None, "") else (None if c == "referrer" else 0)
                    for c in cols]
            await conn.execute(
                f"INSERT INTO users(id, {', '.join(cols)}) "
                f"VALUES($1, {', '.join(f'${i + 2}' for i in range(len(cols)))}) "
                f"ON CONFLICT(id) DO UPDATE SET "
                + ", ".join(f"{c}=EXCLUDED.{c}" for c in cols),
                int(r["id"]), *vals)
    await m.answer("Восстановлено")


@dp.message(F.chat.type == "private",
            F.entities.func(lambda es: any(e.type == "custom_emoji" for e in es)))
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


async def keepalive_loop():
    """Раз в 10 минут дёргаем свой публичный URL, чтобы Render (free) не усыплял сервис.
    Запрос идёт через внешний адрес, поэтому считается входящим трафиком."""
    if not BASE_URL:
        return
    await asyncio.sleep(60)
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=30)) as sess:
        while True:
            try:
                async with sess.get(f"{BASE_URL}/") as r:
                    logging.debug("keepalive %s", r.status)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logging.warning("keepalive failed: %s", e)
            await asyncio.sleep(600)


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
    app["keepalive_task"] = asyncio.create_task(keepalive_loop())
    app["live_task"] = asyncio.create_task(live_loop())
    if CP_TOKEN:
        app["cp_task"] = asyncio.create_task(cp_poll_loop())


async def on_shutdown(app: web.Application):
    app["backup_task"].cancel()
    app["keepalive_task"].cancel()
    app["live_task"].cancel()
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
