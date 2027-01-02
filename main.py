import asyncio
import base64
import csv
import html
import hashlib
import io
import logging
import math
import os
import random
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
from PIL import Image, ImageDraw, ImageFont
from aiohttp import web
from pathlib import Path
from urllib.parse import parse_qsl
import userbot
from aiogram.types import WebAppInfo
import hashlib
import hmac
import json
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.client.telegram import TelegramAPIServer
from aiogram import Bot, Dispatcher, F, BaseMiddleware
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramRetryAfter
from aiogram.filters import Command, CommandObject
from aiogram.types import (Message, CallbackQuery, ChatMemberUpdated, Update, BufferedInputFile, BotCommand,
                           InlineQuery, InlineQueryResultPhoto,
                           InlineQueryResultsButton,
                           InlineKeyboardMarkup, InlineKeyboardButton,
                           ReplyKeyboardMarkup, KeyboardButton, ReplyKeyboardRemove,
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
MAX_WIN_C = int(os.environ.get("MAX_WIN_C", "5000000"))  # макс. чистый выигрыш: 50000 ⭐
MIN_WD_C = int(os.environ.get("MIN_WD_C", "5000"))       # минимальный вывод: 50 ⭐
# Обязательная подписка: REQUIRED_CHANNEL — @username или -100..., бот должен быть админом канала.
# SUB_URL — ссылка для кнопки «Подписаться» (для @username подставится сама).
REQUIRED_CHANNEL = os.environ.get("REQUIRED_CHANNEL", "").strip()
if REQUIRED_CHANNEL.lstrip("-").isdigit():
    REQUIRED_CHANNEL = int(REQUIRED_CHANNEL)
SUB_URL = os.environ.get("SUB_URL", "").strip() or (
    f"https://t.me/{REQUIRED_CHANNEL[1:]}"
    if isinstance(REQUIRED_CHANNEL, str) and REQUIRED_CHANNEL.startswith("@") else "")
MIN_DEP, MAX_DEP = 0.1, 1000          # пополнение в долларах
DEP_AMOUNTS = (0.1, 1, 5, 10, 25, 50)
# Пополнение Telegram Stars (XTR): курс 50 ⭐ = 1 $ -> 1 ⭐ = 2 цента. Меняется переменной STAR_C.
STAR_C = 100                  # внутренних единиц в 1 ⭐
OLD_STAR_C = int(os.environ.get("STAR_C", "2"))   # старый курс (центов за ⭐), только для пересчёта
STAR_PACKS = (5, 50, 100, 250, 500, 1250)
STAR_MAX = 10000              # потолок за один счёт (в звёздах)

# Рейкбек: оценочная прибыль казино = 5% оборота, игроку возвращается 15% от неё
# (как в видео: оборот 11.59 $ -> доступно 0.09 $). Копится в 1/10000 цента.
EDGE_EST, RB_PCT = 0.05, 0.15
RB_UNITS_PER_CENT = round(EDGE_EST * RB_PCT * 10000)      # 75 на каждый цент ставки
RB_UNIT = 10000
# Кешбэк: CB_PCT от проигрыша за сутки (UTC), но не больше CB_CAP от ставок за эти сутки
CB_PCT = float(os.environ.get("CB_PCT", "0.12"))
CB_CAP = float(os.environ.get("CB_CAP", "0.01"))
CHECK_MIN_C, CHECK_MAX_C, CHECK_MAX_N = 500, 5_000_000, 1000
REF_PCT = 0.20                    # доля реферера от оценочной прибыли казино: 1% от ставки
REF_UNITS_PER_CENT = round(EDGE_EST * REF_PCT * 10000)    # 100 на каждый цент ставки

RTP_DEFAULT = 0.96  # мины, ракета и апгрейд подарков, пока админ не задал свой RTP
RTP = RTP_DEFAULT   # возврат игрокам; 1 - RTP = преимущество заведения
RTP_PCT = 0         # RTP из админки в процентах; 0 = не задан, у каждой игры свой
MAX_MULT = float(os.environ.get("MAX_MULT", "20"))   # потолок множителя выигрыша (xN)
COMMISSION = 0.0    # комиссия с каждого выигрыша (от суммы выплаты)
MIN_BET_C = 100                                         # 1 ⭐
MAX_BET_C = int(os.environ.get("MAX_BET_C", "50000"))  # макс. ставка: 500 ⭐

# Адрес Bot API. Звёзды включаются только на этом тестовом сервере.
TEST_API = "https://31.76.29.36:8081"
API_URL = os.environ.get("BOT_API_URL", "").strip().rstrip("/")
STARS_ON = API_URL == TEST_API
session = AiohttpSession(api=TelegramAPIServer.from_base(API_URL)) if API_URL else None
bot = Bot(TOKEN, session=session, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
dp = Dispatcher()
pool: asyncpg.Pool = None


# ---------- тексты (ru / en) ----------
TXT = {
    "ru": {
        "welcome": "👋 Добро пожаловать! Кнопки управления внизу.",
        "main": "🎰 Канал, где публикуются крупные ставки{alerts}\n\n"
                "🧑‍💼 Появилась возможность добавлять дилеров в чат для комфортной игры!",
        "play": "🎮 Играть", "wallet": "💰 Кошелёк", "bonus": "Бонус спин",
        "ref": "Реф. программа", "checks": "Чеки", "top": "Топ",
        "earn": "Заработать на чате", "vip": "VIP клуб",
        "profile": "Профиль",
        "profile_text": "👤 Имя: {name}\n🆔 Ваш ID: <code>{id}</code>\n🕒 Регистрация: {reg}\n\n"
                        "💰 Баланс: {bal} ⭐\n📊 Оборот: {turn} ⭐\n🎁 Бонусов выдано: {bonus} ⭐\n\n"
                        "🧪 Demo",
        "vip_home": "Ранг - {icon} {name}\n\nВаш VIP прогресс - {pct}%\n{bar}\n\n"
                    "{icon} {name} → {nicon} {nname}\n\n"
                    "📊 Оборот: {turn} ⭐\n🔼 До след. ранга: {left} ⭐",
        "vip_max": "Ранг - {icon} {name}\n\nВы достигли максимального ранга!\n\n📊 Оборот: {turn} ⭐",
        "vip_card": "Ранг - {icon} {name}\n\n📊 Необходимый оборот: {need} ⭐\n\n"
                    "✅ Рейкбек\n✅ Награда до {reward} ⭐\n✅ Релоад на {reload} дн.\n"
                    "✅ Еженедельный бонус\n{monthly} Ежемесячный бонус",
        "rb_btn": "Рейкбек", "reload_btn": "Релоад", "weekly_btn": "Еженедельный",
        "monthly_btn": "Ежемесячный", "more_btn": "Подробнее",
        "locked": "Этот бонус открывается на ранге — {rank}",
        "rb_text": "💸 Рейкбек — бонус, который моментально возвращает часть ставки игроку.\n\n"
                   "💵 Доступно: {a} ⭐",
        "rb_claim": "Забрать {a} ⭐", "rb_none": "Пока нечего забирать",
        "rb_got": "✅ Получено {a} ⭐",
        "vip_more": "💰 Возвращай 40% с каждой ставки от оборота в виде бонусов!\n\n"
                    "Рейкбек - 15%\nРелоад за ранг - 10%\nНаграда за ранг - 5%\n"
                    "Еженедельный бонус - 7%\nЕжемесячный бонус - 3%\n\n"
                    "<b>Пример:</b> <i>игрок сделал 100 ⭐ оборота, комиссия за выигрыш 5%, "
                    "казино заработало 5 ⭐. От этой прибыли бонусами вернётся 2 ⭐ (40%)</i>",
        "k_rakeback": "Рейкбек", "k_refbonus": "Реф. доход", "k_cashback": "Кешбэк",
        "k_take": "Списание", "k_check_out": "Создан чек", "k_check_in": "Чек", "k_check_back": "Возврат чека",
        "checks_text": "🧾 Создайте чек или мульти-чек для мгновенной отправки средств "
                       "любому игроку или группе пользователей.\n\n"
                       "🔗 В каждый чек прошита реф. ссылка, при активации новым игроком "
                       "он станет вашим рефералом.",
        "ck_create": "Создать чек", "ck_chat": "Создать из чата", "ck_mine": "Мои чеки",
        "ck_ask_amount": "🧾 Отправьте сумму одной активации (от {lo} до {hi} ⭐), например: 5",
        "ck_ask_count": "💵 {a} ⭐ за активацию.\n\nСколько активаций? Выберите или отправьте "
                        "число (1–{mx}). 1 — обычный чек, больше — мульти-чек.",
        "ck_bad": "Некорректное значение, попробуйте ещё раз",
        "ck_cancel": "Отмена",
        "ck_done": "✅ Чек создан!\n\n💵 {a} ⭐ × {n} = {tot} ⭐\n\n🔗 Ссылка:\n<code>{link}</code>",
        "ck_view": "🧾 Чек\n\n💵 {a} ⭐ × {n} = {tot} ⭐\n✅ Активировано: {u}/{n}\n"
                   "📌 Статус: {st}\n\n🔗 Ссылка:\n<code>{link}</code>",
        "ck_st_active": "активен", "ck_st_done": "использован", "ck_st_revoked": "отозван",
        "ck_share": "Поделиться", "ck_revoke": "Отозвать чек",
        "ck_revoked": "✅ Чек отозван, возвращено {a} ⭐",
        "ck_list_empty": "У вас пока нет чеков", "ck_list_title": "🧾 Ваши чеки",
        "ck_ok": "✅ Чек активирован! +{a} ⭐\n👛 Баланс: {bal} ⭐",
        "ck_used": "Вы уже активировали этот чек", "ck_gone": "Чек недействителен или закончился",
        "ck_own": "Нельзя активировать свой чек",
        "ck_creator_note": "🧾 Ваш чек активирован ({u}/{n}).",
        "ck_msg": "🧾 Чек на {a} ⭐ на игровой баланс. Нажмите кнопку, чтобы получить.",
        "ck_get": "Получить {a} ⭐", "ck_inline_none": "Нет активных чеков — создайте в боте",
        "top_choose": "🏆 Выберите категорию топа",
        "top_players": "Топ игроков", "top_chats": "Топ чатов",
        "p_all": "За всё время", "p_today": "За сегодня", "p_yday": "Вчера",
        "p_week": "Неделя", "p_month": "Месяц",
        "pt_all": "всё время", "pt_today": "сегодня", "pt_yday": "вчера",
        "pt_week": "неделю", "pt_month": "месяц",
        "top_title": "⭐ Топ игроков по обороту за «{p}»",
        "top_upd": "Обновление каждые 5 мин. UTC+0",
        "top_you": "👤 Ваш оборот: {t} ⭐, место в топе: {n}",
        "top_empty": "Пока никого нет", "top_anon": "Аноним",
        "ref_text": "🤝 Зарабатывайте 1% с каждой ставки друга!\n\n"
                    "🔗 Ваша реф. ссылка:\n<code>{link}</code>\n\n"
                    "👥 Приглашено: {n}\n💰 Общий доход: {total} ⭐\n💵 Доступно: {avail} ⭐",
        "ref_invite": "Отправить приглашение", "ref_copy": "Копировать реф. ссылку",
        "ref_list": "Список игроков", "ref_claim": "Забрать {a} ⭐",
        "ref_invite_text": "Играй в кубики со мной!",
        "ref_list_title": "👥 Ваши рефералы (по обороту, до 20)",
        "ref_list_empty": "Пока никого нет", "ref_anon": "Аноним",
        "ref_more": "🤝 Реф. программа\n\nПриглашайте друзей по своей ссылке и получайте 1% "
                    "с каждой их ставки.\n\n"
                    "<b>Пример:</b> <i>друг сделал 100 ⭐ оборота — вам начислится 1 ⭐</i>",
        "back2": "<< Назад",
        "name_text": "🕵️ Выберите имя, которое будет отображаться в топе. Крупные ставки "
                     "публикуются в отдельном канале и видны всем!",
        "anon": "Анонимность", "tgname": "Имя TG", "nick": "Никнейм",
        "add_nick": "Добавить никнейм", "nick_first": "Сначала добавьте никнейм!",
        "nick_prompt": "Отправьте никнейм (3–20 символов: буквы, цифры, _ - .)",
        "nick_bad": "Некорректный никнейм. 3–20 символов: буквы, цифры, _ - .",
        "games_header": "🎮 Выберите игру, на которую хотите сделать ставку!\n\n"
                        "➕ Ставка: {bet} ⭐\n👛 Баланс: {bal} ⭐",
        "settings": "⚙️ Настройки", "deposit": "📥 Пополнить", "withdraw": "📤 Вывести",
        "tx": "💼 Транзакции", "back": "< Назад",
        "r_bal": "💰 Баланс", "r_play": "🎮 Играть", "r_menu": "☰ Меню",
        "wallet_text": "👛 Баланс: {bal} ⭐",
        "header": "🎮 Выберите исход игры, на который хотите сделать ставку!\n\n"
                  "➕ Ставка: {bet} ⭐\n👛 Баланс: {bal} ⭐",
        "settings_text": "⚙️ Настройки\n\nЯзык: Русский\nСтавка: {bet} ⭐\n\n"
                         "Изменить ставку: напишите «ставка 10»",
        "lang_ok": "✅ Язык изменён",
        "soon": "Скоро будет доступно",
        'k_demo': 'Демо-пополнение',
        'demo_note': '🧪 Демо: деньги виртуальные, вывода нет.',
        'demo_alert': '🧪 Это демо-казино: пополнение и вывод недоступны.',
        'private_only': 'Это доступно только в личке с ботом',
        'not_yours': 'Это не ваше меню. Напишите /game',
        "bet_max": "Максимальная сумма ставки: {hi} ⭐",
        "win_cap": "Возможный чистый выигрыш больше лимита {w} ⭐. Уменьшите ставку.",
        "no_funds": "Недостаточно средств",
        "wait": "Дождитесь окончания броска",
        "win": "🎉 «{o}» — победа! +{p} ⭐",
        "lose": "😔 «{o}» не сыграло. −{b} ⭐",
        "err": "Ошибка, ставка возвращена",
        "bet_ok": "✅ Ставка: {b} ⭐",
        "bet_min": "Минимальная ставка — {lo} ⭐",
        "bet_prompt": "Отправьте ставку, например: ставка 10\nТекущая ставка: {b} ⭐",
        "tx_title": "💼 Последние транзакции (UTC)",
        "tx_empty": "Транзакций пока нет",
        "k_bet": "Ставка", "k_win": "Выигрыш", "k_give": "Пополнение", "k_refund": "Возврат",
        "one": "1 Бросок", "two": "2 Броска", "three": "3 Броска",
        "k_deposit": "Пополнение",
        "k_reload": "Релоад", "k_weekly": "Еженедельный бонус", "k_monthly": "Ежемесячный бонус",
        "vb_text": "🎁 {title} — {pct}% от оценочной прибыли казино с вашего оборота, "
                   "выдаётся раз в {days} дн.\n\n📊 Оборот с прошлой выдачи: {turn} ⭐\n"
                   "💵 Доступно: {a} ⭐",
        "vb_wait": "⏳ Следующая выдача через {t}",
        "vb_none": "Пока нечего забирать — играйте!",
        "vb_got": "✅ Получено {a} ⭐",
        "live_btn": "📡 Прямой эфир ставок",
        "sub_text": "Чтобы пользоваться ботом, подпишитесь на наши каналы, "
                    "затем нажмите «Я подписался».",
        "sub_btn": "📢 Подписаться", "sub_check": "✅ Я подписался",
        "sub_no": "Подписка не найдена. Подпишитесь на все каналы и нажмите кнопку ещё раз.",
        "k_withdraw": "Вывод",
        "max_win": "Лимит выигрыша за одну ставку — {w} ⭐. Для этого исхода максимальная "
                   "ставка на бросок — {b} ⭐.",
        "max_win_na": "Этот исход сейчас недоступен: выигрыш превысит лимит {w} ⭐ за ставку.",
        "wd_ask": "Введите сумму вывода в звёздах (минимум {m} ⭐). Доступно: {bal} ⭐.",
        "wd_bad": "Введите сумму числом, не меньше {m} ⭐.",
        "wd_details": "Сумма: {a} ⭐. Теперь напишите реквизиты для выплаты "
                      "(например, @username в Telegram).",
        "wd_bad_details": "Реквизиты слишком короткие, напишите ещё раз.",
        "wd_sent": "✅ Заявка #{id} на вывод {a} ⭐ принята. Сумма списана с баланса, "
                   "выплата вручную. Мы напишем, когда она будет готова.",
        "wd_paid": "✅ Вывод #{id} на {a} ⭐ выплачен.",
        "wd_rejected": "❌ Вывод #{id} отклонён, {a} ⭐ возвращены на баланс.",
        "k_spin": "Бонус спин",
        "earn_text": "🤑 Зарабатывай на чатах: 1% с каждой ставки!\n\n"
                     "Новые пользователи, которые не заходили в бота, автоматически "
                     "становятся вашими рефералами, как только вступят в чат.",
        "earn_chats": "💬 Ваши чаты (рефералов из чата):",
        "earn_none": "У вас пока нет чатов. Добавьте бота в чат, чтобы начать зарабатывать.",
        "earn_add": "➕ Добавить бота в чат",
        "earn_refs": "🤝 Реф. программа",
        "grp_added": "👋 Бот добавлен в чат!\n\nИграть прямо здесь: /game\n"
                     "Изменить ставку: /bet 1\nКошелёк и профиль — в боте.",
        "grp_open": "🎰 Открыть бота",
        "ctop_btn": "🏆 Топ чатов", "ctop_title": "🏆 Топ чатов по обороту игроков из чата:",
        "ctop_empty": "Пока нет чатов с игроками.",
        "spin_text": "🎰 Бонус спин\n\nРаз в сутки бесплатная крутка!\n\n"
                     "🍋🍋🍋 — {p1} ⭐\n🍇🍇🍇 — {p2} ⭐\n🅱️🅱️🅱️ (BAR) — {p3} ⭐\n7️⃣7️⃣7️⃣ — {p4} ⭐",
        "spin_wait": "⏳ Следующий спин через {t}",
        "spin_btn": "🎰 Крутить",
        "spin_used": "Сегодня спин уже использован",
        "spin_win": "🎉 Бонус спин: выпало {c}! +{p} ⭐",
        "spin_lose": "😔 Бонус спин: ничего не выпало. Приходите через сутки!",
        "spin_err": "Не удалось крутить, попробуйте ещё раз",
        "dep_title": "📥 Пополнение\n\nВыберите сумму или напишите: пополнить 15\n"
                     "От {lo} до {hi} ⭐. Оплата криптовалютой через @CryptoBot, "
                     "зачисление в долларах.",
        "dep_invoice": "📥 Счёт на {a} ⭐\n\nОплатите по кнопке ниже. Баланс пополнится "
                       "автоматически, счёт действует 1 час.",
        "pay_btn": "💳 Оплатить", "check_btn": "🔄 Проверить оплату",
        "dep_ok": "✅ Баланс пополнен на {a} ⭐\n👛 Баланс: {bal} ⭐",
        "dep_wait": "Оплата ещё не поступила", "dep_done": "Этот счёт уже зачислен",
        "dep_range": "Сумма от {lo} до {hi} ⭐",
        "dep_err": "Не удалось создать счёт, попробуйте позже",
        "dep_stars_btn": "⭐ Telegram Stars",
        "stars_title": "⭐ Пополнение звёздами\n\nБаланс в звёздах: 1 к 1.\n"
                         "Выберите пакет или напишите: звезды 300 (от 1 до {mx} ⭐).",
        "stars_inv_title": "Пополнение баланса",
        "stars_inv_desc": "Зачисление {a} ⭐ на игровой баланс",
        "stars_range": "Количество звёзд от 1 до {mx}",
    },
    "en": {
        "welcome": "👋 Welcome! Controls are at the bottom.",
        "main": "🎰 Channel with big bets{alerts}\n\n"
                "🧑‍💼 You can now add dealers to a chat for comfortable play!",
        "play": "🎮 Play", "wallet": "💰 Wallet", "bonus": "Bonus spin",
        "ref": "Referrals", "checks": "Checks", "top": "Top",
        "earn": "Earn in chat", "vip": "VIP club",
        "profile": "Profile",
        "profile_text": "👤 Name: {name}\n🆔 Your ID: <code>{id}</code>\n🕒 Registered: {reg}\n\n"
                        "💰 Balance: {bal} ⭐\n📊 Turnover: {turn} ⭐\n🎁 Bonuses given: {bonus} ⭐\n\n"
                        "🧪 Demo",
        "vip_home": "Rank - {icon} {name}\n\nYour VIP progress - {pct}%\n{bar}\n\n"
                    "{icon} {name} → {nicon} {nname}\n\n"
                    "📊 Turnover: {turn} ⭐\n🔼 To next rank: {left} ⭐",
        "vip_max": "Rank - {icon} {name}\n\nYou have reached the top rank!\n\n📊 Turnover: {turn} ⭐",
        "vip_card": "Rank - {icon} {name}\n\n📊 Required turnover: {need} ⭐\n\n"
                    "✅ Rakeback\n✅ Reward up to {reward} ⭐\n✅ Reload for {reload} days\n"
                    "✅ Weekly bonus\n{monthly} Monthly bonus",
        "rb_btn": "Rakeback", "reload_btn": "Reload", "weekly_btn": "Weekly",
        "monthly_btn": "Monthly", "more_btn": "Details",
        "locked": "This bonus unlocks at rank — {rank}",
        "rb_text": "💸 Rakeback — a bonus that instantly returns part of your stake.\n\n"
                   "💵 Available: {a} ⭐",
        "rb_claim": "Claim {a} ⭐", "rb_none": "Nothing to claim yet",
        "rb_got": "✅ Received {a} ⭐",
        "vip_more": "💰 Get 40% back from every bet's turnover as bonuses!\n\n"
                    "Rakeback - 15%\nReload per rank - 10%\nRank reward - 5%\n"
                    "Weekly bonus - 7%\nMonthly bonus - 3%\n\n"
                    "<b>Example:</b> <i>a player made 100 ⭐ turnover, win commission 5%, "
                    "the casino earned 5 ⭐. From that profit 2 ⭐ (40%) returns as bonuses</i>",
        "k_rakeback": "Rakeback", "k_refbonus": "Referral income", "k_cashback": "Cashback",
        "k_take": "Debit", "k_check_out": "Check created", "k_check_in": "Check", "k_check_back": "Check refund",
        "checks_text": "🧾 Create a check or multi-check to instantly send funds to any "
                       "player or a group of users.\n\n"
                       "🔗 Every check carries your referral link: a new player who activates "
                       "it becomes your referral.",
        "ck_create": "Create check", "ck_chat": "Create from chat", "ck_mine": "My checks",
        "ck_ask_amount": "🧾 Send the amount of one activation ({lo} to {hi} ⭐), e.g.: 5",
        "ck_ask_count": "💵 {a} ⭐ per activation.\n\nHow many activations? Choose or send a "
                        "number (1–{mx}). 1 is a regular check, more is a multi-check.",
        "ck_bad": "Invalid value, try again",
        "ck_cancel": "Cancel",
        "ck_done": "✅ Check created!\n\n💵 {a} ⭐ × {n} = {tot} ⭐\n\n🔗 Link:\n<code>{link}</code>",
        "ck_view": "🧾 Check\n\n💵 {a} ⭐ × {n} = {tot} ⭐\n✅ Activated: {u}/{n}\n"
                   "📌 Status: {st}\n\n🔗 Link:\n<code>{link}</code>",
        "ck_st_active": "active", "ck_st_done": "used up", "ck_st_revoked": "revoked",
        "ck_share": "Share", "ck_revoke": "Revoke check",
        "ck_revoked": "✅ Check revoked, refunded {a} ⭐",
        "ck_list_empty": "You have no checks yet", "ck_list_title": "🧾 Your checks",
        "ck_ok": "✅ Check activated! +{a} ⭐\n👛 Balance: {bal} ⭐",
        "ck_used": "You have already activated this check", "ck_gone": "Check is invalid or used up",
        "ck_own": "You can't activate your own check",
        "ck_creator_note": "🧾 Your check was activated ({u}/{n}).",
        "ck_msg": "🧾 Check for {a} ⭐ of game balance. Press the button to receive.",
        "ck_get": "Get {a} ⭐", "ck_inline_none": "No active checks — create one in the bot",
        "top_choose": "🏆 Choose a top category",
        "top_players": "Top players", "top_chats": "Top chats",
        "p_all": "All time", "p_today": "Today", "p_yday": "Yesterday",
        "p_week": "Week", "p_month": "Month",
        "pt_all": "all time", "pt_today": "today", "pt_yday": "yesterday",
        "pt_week": "the week", "pt_month": "the month",
        "top_title": "⭐ Top players by turnover for «{p}»",
        "top_upd": "Updated every 5 min. UTC+0",
        "top_you": "👤 Your turnover: {t} ⭐, place in top: {n}",
        "top_empty": "Nobody yet", "top_anon": "Anonymous",
        "ref_text": "🤝 Earn 1% of every bet your friends make!\n\n"
                    "🔗 Your referral link:\n<code>{link}</code>\n\n"
                    "👥 Invited: {n}\n💰 Total income: {total} ⭐\n💵 Available: {avail} ⭐",
        "ref_invite": "Send invitation", "ref_copy": "Copy referral link",
        "ref_list": "Players list", "ref_claim": "Claim {a} ⭐",
        "ref_invite_text": "Play dice with me!",
        "ref_list_title": "👥 Your referrals (by turnover, up to 20)",
        "ref_list_empty": "Nobody yet", "ref_anon": "Anonymous",
        "ref_more": "🤝 Referral program\n\nInvite friends with your link and get 1% "
                    "of each of their bets.\n\n"
                    "<b>Example:</b> <i>a friend made 100 ⭐ turnover — you get 1 ⭐</i>",
        "back2": "<< Back",
        "name_text": "🕵️ Choose the name shown in the top. Big bets are published "
                     "in a separate channel and visible to everyone!",
        "anon": "Anonymity", "tgname": "TG name", "nick": "Nickname",
        "add_nick": "Add nickname", "nick_first": "Add a nickname first!",
        "nick_prompt": "Send a nickname (3–20 chars: letters, digits, _ - .)",
        "nick_bad": "Invalid nickname. 3–20 chars: letters, digits, _ - .",
        "games_header": "🎮 Choose a game to bet on!\n\n"
                        "➕ Stake: {bet} ⭐\n👛 Balance: {bal} ⭐",
        "settings": "⚙️ Settings", "deposit": "📥 Deposit", "withdraw": "📤 Withdraw",
        "tx": "💼 Transactions", "back": "< Back",
        "r_bal": "💰 Balance", "r_play": "🎮 Play", "r_menu": "☰ Menu",
        "wallet_text": "👛 Balance: {bal} ⭐",
        "header": "🎮 Choose the outcome you want to bet on!\n\n"
                  "➕ Stake: {bet} ⭐\n👛 Balance: {bal} ⭐",
        "settings_text": "⚙️ Settings\n\nLanguage: English\nStake: {bet} ⭐\n\n"
                         "Change stake: write «stake 10»",
        "lang_ok": "✅ Language changed",
        "soon": "Coming soon",
        'k_demo': 'Demo refill',
        'demo_note': '🧪 Demo: virtual money, no withdrawals.',
        'demo_alert': '🧪 This is a demo casino: deposits and withdrawals are unavailable.',
        'private_only': 'Available only in a private chat with the bot',
        'not_yours': 'Not your menu. Send /game',
        "bet_max": "Maximum stake: {hi} ⭐",
        "win_cap": "Possible net win exceeds the {w} ⭐ limit. Lower your stake.",
        "no_funds": "Insufficient funds",
        "wait": "Wait for the throw to finish",
        "win": "🎉 «{o}» — you win! +{p} ⭐",
        "lose": "😔 «{o}» did not hit. −{b} ⭐",
        "err": "Error, stake refunded",
        "bet_ok": "✅ Stake: {b} ⭐",
        "bet_min": "Minimum stake is {lo} ⭐",
        "bet_prompt": "Send a stake, e.g.: stake 10\nCurrent stake: {b} ⭐",
        "tx_title": "💼 Recent transactions (UTC)",
        "tx_empty": "No transactions yet",
        "k_bet": "Bet", "k_win": "Win", "k_give": "Deposit", "k_refund": "Refund",
        "one": "1 Throw", "two": "2 Throws", "three": "3 Throws",
        "k_deposit": "Deposit",
        "k_reload": "Reload", "k_weekly": "Weekly bonus", "k_monthly": "Monthly bonus",
        "vb_text": "🎁 {title} — {pct}% of the casino's estimated profit from your turnover, "
                   "paid once every {days} days.\n\n📊 Turnover since last payout: {turn} ⭐\n"
                   "💵 Available: {a} ⭐",
        "vb_wait": "⏳ Next payout in {t}",
        "vb_none": "Nothing to claim yet — keep playing!",
        "vb_got": "✅ Received {a} ⭐",
        "live_btn": "📡 Live bets",
        "sub_text": "To use the bot, subscribe to our channels, "
                    "then tap \"I subscribed\".",
        "sub_btn": "📢 Subscribe", "sub_check": "✅ I subscribed",
        "sub_no": "Subscription not found. Subscribe to all channels and tap the button again.",
        "k_withdraw": "Withdrawal",
        "max_win": "Max win per bet is {w} ⭐. For this outcome the maximum stake per throw is {b} ⭐.",
        "max_win_na": "This outcome is unavailable right now: the win would exceed the {w} ⭐ limit.",
        "wd_ask": "Enter the withdrawal amount in Stars (minimum {m} ⭐). Available: {bal} ⭐.",
        "wd_bad": "Enter the amount as a number, at least {m} ⭐.",
        "wd_details": "Amount: {a} ⭐. Now send the payout details (e.g. your Telegram @username).",
        "wd_bad_details": "Details are too short, please send them again.",
        "wd_sent": "✅ Withdrawal #{id} for {a} ⭐ accepted. The amount was deducted from your "
                   "balance; payouts are manual. We will message you when it is paid.",
        "wd_paid": "✅ Withdrawal #{id} for {a} ⭐ has been paid.",
        "wd_rejected": "❌ Withdrawal #{id} was rejected, {a} ⭐ returned to your balance.",
        "k_spin": "Bonus spin",
        "earn_text": "🤑 Earn from chats: 1% of every bet!\n\n"
                     "New users who have never opened the bot automatically become "
                     "your referrals as soon as they join the chat.",
        "earn_chats": "💬 Your chats (referrals from the chat):",
        "earn_none": "You have no chats yet. Add the bot to a chat to start earning.",
        "earn_add": "➕ Add the bot to a chat",
        "earn_refs": "🤝 Referral program",
        "grp_added": "👋 The bot has been added to the chat!\n\nPlay right here: /game\n"
                     "Change stake: /bet 1\nWallet and profile are in the bot.",
        "grp_open": "🎰 Open the bot",
        "ctop_btn": "🏆 Top chats", "ctop_title": "🏆 Top chats by turnover of its players:",
        "ctop_empty": "No chats with players yet.",
        "spin_text": "🎰 Bonus spin\n\nOne free spin per day!\n\n"
                     "🍋🍋🍋 — {p1} ⭐\n🍇🍇🍇 — {p2} ⭐\n🅱️🅱️🅱️ (BAR) — {p3} ⭐\n7️⃣7️⃣7️⃣ — {p4} ⭐",
        "spin_wait": "⏳ Next spin in {t}",
        "spin_btn": "🎰 Spin",
        "spin_used": "Today's spin is already used",
        "spin_win": "🎉 Bonus spin: {c}! +{p} ⭐",
        "spin_lose": "😔 Bonus spin: no luck. Come back tomorrow!",
        "spin_err": "Could not spin, please try again",
        "dep_title": "📥 Deposit\n\nChoose an amount or write: deposit 15\n"
                     "From {lo} to {hi} ⭐. Pay with crypto via @CryptoBot, "
                     "credited in dollars.",
        "dep_invoice": "📥 Invoice for {a} ⭐\n\nPay with the button below. Your balance is "
                       "credited automatically, the invoice is valid for 1 hour.",
        "pay_btn": "💳 Pay", "check_btn": "🔄 Check payment",
        "dep_ok": "✅ Balance topped up by {a} ⭐\n👛 Balance: {bal} ⭐",
        "dep_wait": "Payment not received yet", "dep_done": "This invoice is already credited",
        "dep_range": "Amount from {lo} to {hi} ⭐",
        "dep_err": "Could not create an invoice, try again later",
        "dep_stars_btn": "⭐ Telegram Stars",
        "stars_title": "⭐ Deposit with Stars\n\nBalance is kept in Stars, 1:1.\n"
                         "Choose a pack or write: stars 300 (from 1 to {mx} ⭐).",
        "stars_inv_title": "Balance top-up",
        "stars_inv_desc": "{a} ⭐ credited to your game balance",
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
        1: [[S("Чистый гол", {5}), S("Прокрут", {4})],
            [S("Застрял мяч", {3}), S("Любой гол", BASKET_GOAL)],
            [S("Отскок", {1}), S("По кольцу, не гол", {2})],
            [S("Промах", BASKET_MISS)]],
        2: [[S("Чистый гол", {5}), S("Прокрут", {4})],
            [S("Застрял мяч", {3}), S("Любой гол", BASKET_GOAL)],
            [S("Отскок", {1}), S("По кольцу, не гол", {2})],
            [S("Промах", BASKET_MISS)]]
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
def odds(game, n, idx):
    """(всего комбинаций, выигрышных) для исхода."""
    g = GAMES[game]
    pred = g["outcomes"][n][idx][1]
    total = g["size"] ** n
    hits = sum(1 for vs in product(range(1, g["size"] + 1), repeat=n) if pred(vs))
    return total, hits


UP_TEST = False     # тестовый режим: апгрейды админа всегда заходят
UP_BOOST = 100      # буст апгрейда для всех, в процентах (150 = шанс x1.5)
GAME_RTP = {}       # свой RTP игры в процентах; нет записи = действует общий


def rtp_pct(key):
    return GAME_RTP.get(key) or RTP_PCT


def rtp_frac(key):
    return rtp_pct(key) / 100 if rtp_pct(key) else RTP_DEFAULT


def mult(game, n, idx):
    """Множитель = RTP / вероятность исхода, обрезанный до сотых."""
    total, hits = odds(game, n, idx)
    return min(total * (rtp_pct(game) or 100) // hits / 100, MAX_MULT)


async def load_rtp():
    global RTP, RTP_PCT, UP_TEST, UP_BOOST
    UP_BOOST = int(await pool.fetchval("SELECT value FROM settings WHERE key='up_boost'") or 100)
    UP_TEST = await pool.fetchval("SELECT value FROM settings WHERE key='up_test'") == "1"
    RTP_PCT = int(await pool.fetchval("SELECT value FROM settings WHERE key='rtp'") or 0)
    RTP = RTP_PCT / 100 if RTP_PCT else RTP_DEFAULT
    GAME_RTP.clear()
    for r in await pool.fetch("SELECT key, value FROM settings WHERE key LIKE 'rtp!_%' ESCAPE '!'"):
        if int(r["value"]):
            GAME_RTP[r["key"][4:]] = int(r["value"])


def stake_label(bet: int, n: int) -> str:
    """Ставка на бросок и общая сумма списания: «0.5 ×2 = 1»."""
    return fmt(bet) if n == 1 else f"{fmt(bet)} ×{n} = {fmt(bet * n)}"


def fmt(cents: int) -> str:
    return f"{cents / 100:.2f}".rstrip("0").rstrip(".") if cents % 100 else str(cents // 100)


# ---------- база (деньги в центах) ----------
SCHEMA = """
CREATE TABLE IF NOT EXISTS sub_channels(
    chat_id BIGINT PRIMARY KEY,
    title TEXT NOT NULL,
    url TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS settings(
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS polls(
    id BIGSERIAL PRIMARY KEY,
    options TEXT NOT NULL,
    active BOOLEAN NOT NULL DEFAULT TRUE
);
CREATE TABLE IF NOT EXISTS poll_votes(
    poll_id BIGINT NOT NULL,
    user_id BIGINT NOT NULL,
    choice INT NOT NULL,
    PRIMARY KEY (poll_id, user_id)
);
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
ALTER TABLE users ALTER COLUMN balance SET DEFAULT 0;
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
CREATE TABLE IF NOT EXISTS cb_item(user_id BIGINT NOT NULL, amount BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now());
CREATE TABLE IF NOT EXISTS tx(
    id BIGSERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    kind TEXT NOT NULL,
    amount BIGINT NOT NULL,
    created TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS tx_user_idx ON tx(user_id, id DESC);
CREATE INDEX IF NOT EXISTS tx_created_idx ON tx(created);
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
        [ib(T(lang, "deposit"), "demo:dep"), ib(T(lang, "withdraw"), "demo:wd")],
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


OWNERS = {}                      # (chat_id, message_id) -> чьё меню (только группы)


def own(msg, uid):
    if msg.chat.type != "private":
        OWNERS[(msg.chat.id, msg.message_id)] = uid
        if len(OWNERS) > 5000:
            OWNERS.pop(next(iter(OWNERS)))


def who(chat, user):
    """В группе подписываем, чей это баланс."""
    return "" if chat.type == "private" else f"👤 {html.escape(user.full_name)}\n"


async def show(ev, text, markup):
    """Callback -> редактируем сообщение, обычное сообщение -> новый ответ."""
    if isinstance(ev, CallbackQuery):
        if ev.message.photo:        # у картинки-чека нет текста для редактирования
            own(await ev.message.answer(text, reply_markup=markup), ev.from_user.id)
        else:
            try:
                await ev.message.edit_text(text, reply_markup=markup)
            except Exception:
                pass                # "message is not modified"
        await ev.answer()
    else:
        own(await ev.answer(text, reply_markup=markup), ev.from_user.id)


class OwnerGate(BaseMiddleware):
    """В группе кнопки жмёт только владелец меню и только игровые."""
    async def __call__(self, handler, event, data):
        m = event.message
        if m is None or m.chat.type == "private" or (event.data or "").startswith("vote:"):
            return await handler(event, data)
        lang = (await get_user(event.from_user.id))["lang"]
        if not (event.data or "").startswith(("g:", "t:", "o:", "m:play")):
            return await event.answer(T(lang, "private_only"), show_alert=True)
        if OWNERS.get((m.chat.id, m.message_id)) != event.from_user.id:
            return await event.answer(T(lang, "not_yours"), show_alert=True)
        return await handler(event, data)


dp.callback_query.outer_middleware(OwnerGate())


async def screen_main(ev, uid):
    u = await get_user(uid)
    link = ALERTS_URL or LIVE_URL
    alerts = f" - {link}" if link else ""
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
    chat = ev.message.chat if isinstance(ev, CallbackQuery) else ev.chat
    await show(ev, who(chat, ev.from_user) + text, game_kb(uid, u["lang"]))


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
                 f"{'+' if r['amount'] > 0 else '−'}{fmt(abs(r['amount']))} ⭐" for r in rows]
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
        [ib(T(lang, "deposit"), "demo:dep"), ib(T(lang, "withdraw"), "demo:wd")],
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
    {"ru": "Бронза", "en": "Bronze", "icon": "🥉", "need": 5_000_000,
     "reward": 250, "reload": 3, "monthly": False},
    {"ru": "Серебро", "en": "Silver", "icon": "🥈", "need": 25_000_000,
     "reward": 1000, "reload": 5, "monthly": False},
    {"ru": "Платина I", "en": "Platinum I", "icon": "💠", "need": 125_000_000,
     "reward": 3750, "reload": 14, "monthly": True},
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


async def cashback_avail(conn, uid) -> int:
    """Сколько кешбэка (в центах) можно забрать за сегодня."""
    day = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
    r = await conn.fetchrow(
        "SELECT COALESCE(-SUM(amount) FILTER (WHERE kind IN ('bet','refund')), 0)::bigint AS bets, "
        "COALESCE(SUM(amount) FILTER (WHERE kind='win'), 0)::bigint AS wins, "
        "COALESCE(SUM(amount) FILTER (WHERE kind='cashback'), 0)::bigint AS got "
        "FROM tx WHERE user_id=$1 AND created >= $2", uid, day)
    # выигрыши подарками в tx не попадают, поэтому учитываются отдельно
    items = await conn.fetchval("SELECT COALESCE(SUM(amount), 0)::bigint FROM cb_item "
                                "WHERE user_id=$1 AND created >= $2", uid, day)
    lost = max(0, r["bets"] - r["wins"] - items)
    total = int(min(lost * CB_PCT, max(0, r["bets"]) * CB_CAP))
    return max(0, total - r["got"])


async def claim_cashback(uid) -> int:
    async with pool.acquire() as conn, conn.transaction():
        await conn.fetchval("SELECT id FROM users WHERE id=$1 FOR UPDATE", uid)
        cents = await cashback_avail(conn, uid)
        if cents:
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'cashback',$2)", uid, cents)
        return cents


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
    lines = [f"{MEDALS[i]} {html.escape(names.get(pid, T(lang, 'top_anon')))}: {fmt_big(t)} ⭐"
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
    rows = []
    if ch["status"] == "active":
        rows += (await check_kb(lang, code, []))[:1]
        rows.append([ib(T(lang, "ck_revoke"), f"ck:rv:{code}")])
    rows.append([ib(T(lang, "back"), "ck:list")])
    text = T(lang, "ck_view", a=fmt(ch["amount"]), n=ch["total"], tot=fmt(ch["amount"] * ch["total"]),
             u=ch["used"], st=T(lang, "ck_st_" + ch["status"]), link=link)
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=rows))


# ---------- всё управление в мини-аппе ----------
def app_kb(lang):
    url = (BASE_URL or "").rstrip("/") + "/app"
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text="🎮 Open app" if lang == "en" else "🎮 Открыть приложение", web_app=WebAppInfo(url=url))]])


async def send_app(chat_id, lang, note=""):
    text = "Tap the button to play 👇" if lang == "en" else "Жмите кнопку, чтобы играть 👇"
    await bot.send_message(chat_id, f"{note}\n\n{text}" if note else text, reply_markup=app_kb(lang))


class MiniAppOnly(BaseMiddleware):
    """Игрокам в боте доступны только /start, оплата и проверка подписки. Админу — всё."""
    async def __call__(self, handler, event, data):
        if is_admin(event.from_user.id if event.from_user else 0):
            return await handler(event, data)
        if isinstance(event, CallbackQuery):
            if event.data == "subcheck" or (event.data or "").startswith("vote:"):
                return await handler(event, data)
            return await event.answer("Всё управление теперь в приложении: отправьте /start", show_alert=True)
        if event.successful_payment:
            return await handler(event, data)
        if event.chat.type != "private":          # в группах бот молчит
            return
        if re.match(r"/start(@\w+)?(\s|$)", event.text or ""):
            return await handler(event, data)
        await send_app(event.chat.id, await gate_lang(event.from_user))


# ---------- команды и кнопки ----------
@dp.message(F.chat.type == "private", F.text.regexp(r"^/nftsend(\s|$)"))
async def nft_send(m: Message):
    """Пробная передача по ID вручную: /nftsend <owned_gift_id> <id игрока> [комиссия в звёздах]."""
    if not is_admin(m.from_user.id):
        return
    args = m.text.split()[1:]
    if len(args) not in (2, 3) or not all(a.isdigit() for a in args[1:]):
        return await m.answer("Формат: /nftsend ID_подарка ID_игрока [звёзды]", parse_mode=None)
    conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
    if not conn_id:
        return await m.answer("Бизнес-аккаунт не подключён", parse_mode=None)
    extra = {"star_count": int(args[2])} if len(args) == 3 else {}
    try:
        async with AUTO_LOCK:
            res = await raw_api("transferGift", business_connection_id=conn_id,
                                owned_gift_id=args[0], new_owner_chat_id=int(args[1]), **extra)
        text = f"Сервер ответил: {res}. Проверьте, дошёл ли подарок"
    except RuntimeError as e:
        text = f"Отказ: {e}"
    except Exception as e:      # текст не выводим: в адресе запроса есть токен
        text = f"Неясный исход: {type(e).__name__}. Проверьте подарки перед повтором"
    await m.answer(text, parse_mode=None)


async def nft_scan(chat_id: int, conn_id: str, player: int, start: int):
    """Перебирает номера сообщений от свежих к старым, пока сервер не передаст NFT."""
    errors = {}
    async with AUTO_LOCK:
        for n in range(start, max(start - 60, 0), -1):
            try:
                await raw_api("transferGift", business_connection_id=conn_id,
                              owned_gift_id=str(n), new_owner_chat_id=player)
                return await notify(chat_id, f"✅ Сервер принял передачу, ID {n}. Проверьте, что дошло",
                                    parse_mode=None)
            except RuntimeError as e:
                # STARGIFT_INVALID: по этому номеру подарка нет, ищем дальше
                errors.setdefault(str(e), n)
                if "STARGIFT" not in str(e):
                    return await notify(chat_id, f"Стоп на ID {n}: {e}", parse_mode=None)
            except Exception as e:      # мог уйти: дальше не перебираем
                return await notify(chat_id, f"Стоп на ID {n}: {type(e).__name__}. Проверьте подарки",
                                    parse_mode=None)
            await asyncio.sleep(0.5)
    found = "\n".join(f"{e} (например, ID {n})" for e, n in errors.items())
    await notify(chat_id, f"Не найдено. Ответы сервера:\n{found}", parse_mode=None)


@dp.message(F.chat.type == "private", F.text.regexp(r"^/nftfind(\s|$)"))
async def nft_find(m: Message):
    """/nftfind <id игрока>: ищет ID подарка перебором и сразу передаёт."""
    if not is_admin(m.from_user.id):
        return
    args = m.text.split()[1:]
    if len(args) != 1 or not args[0].isdigit():
        return await m.answer("Формат: /nftfind ID_игрока", parse_mode=None)
    conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
    last = await pool.fetchval("SELECT value FROM settings WHERE key='biz_last_msg'")
    if not conn_id or not last:
        return await m.answer("Сначала напишите любое сообщение на аккаунт с NFT", parse_mode=None)
    await m.answer(f"Ищу от номера {last}, это до минуты", parse_mode=None)
    auto_start(nft_scan(m.chat.id, conn_id, int(args[0]), int(last)))


@dp.message(F.chat.type == "private", F.text == "/nftdebug")
async def nft_debug(m: Message):
    """Что сервер отвечает про подключённый аккаунт и его подарки."""
    if not is_admin(m.from_user.id):
        return
    conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
    if not conn_id:
        return await m.answer("Бизнес-аккаунт не подключён", parse_mode=None)
    uid = (await raw_api("getBusinessConnection", business_connection_id=conn_id))["user"]["id"]
    biz = {"business_connection_id": conn_id, "limit": 100}
    only_unique = {"exclude_unlimited": True, "exclude_limited_upgradable": True,
                   "exclude_limited_non_upgradable": True}
    out = []
    for label, method, params in (
            ("все", "getBusinessAccountGifts", biz),
            ("только NFT", "getBusinessAccountGifts", {**biz, **only_unique}),
            ("по одному", "getBusinessAccountGifts", {**biz, "limit": 1}),
            ("профиль", "getUserGifts", {"user_id": uid, "limit": 100}),
            ("чат", "getChatGifts", {"chat_id": uid, "limit": 100})):
        try:
            res = await raw_api(method, **params)
            gifts = res.get("gifts", [])
            uniq = [g for g in gifts if g.get("type") != "regular"]
            guess = ""
            if params.get("limit") == 1 and res.get("next_offset"):
                try:    # последнее число в указателе похоже на внутренний номер подарка
                    cur = res["next_offset"]
                    guess = "\nкандидат ID: " + base64.b64decode(cur + "=" * (-len(cur) % 4)).decode().split(":")[-1]
                except ValueError:
                    pass
            line = (f"total={res.get('total_count')}, получено={len(gifts)}, "
                    f"типы={[g.get('type') for g in gifts][:10]}, next_offset={res.get('next_offset')!r}{guess}")
            if uniq:
                line += "\n" + json.dumps(uniq[0], ensure_ascii=False)[:900]
            out.append(f"{label} ({method}): {line}")
        except RuntimeError as e:
            out.append(f"{label} ({method}): отказ: {e}")
        except Exception as e:      # текст не выводим: в адресе запроса есть токен
            out.append(f"{label} ({method}): {type(e).__name__}")
    await m.answer("\n\n".join(out)[:4000], parse_mode=None)


@dp.message(Command("start"))
async def cmd_start(m: Message, command: CommandObject):
    if m.chat.type != "private":
        return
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
    try:                          # убираем старую клавиатуру под полем ввода
        tmp = await m.answer("⏳", reply_markup=ReplyKeyboardRemove())
        await tmp.delete()
    except Exception:
        logging.warning("не удалось убрать клавиатуру у %s", uid)
    note = ""
    if arg.startswith("C") and len(arg) > 4:      # ссылка на чек
        res = await activate_check(uid, arg[1:])
        if res[0] == "ok":
            u = await get_user(uid)
            note = T(lang, "ck_ok", a=fmt(res[1]), bal=fmt(u["balance"]))
            try:
                cu = await get_user(res[2])
                await bot.send_message(res[2], T(cu["lang"], "ck_creator_note", u=res[3], n=res[4]))
            except Exception:
                logging.exception("check notify failed")
        else:
            note = T(lang, "ck_" + res[0])
    await send_app(m.chat.id, lang, note)


@dp.message(Command("wallet", "balance"))
async def cmd_wallet(m: Message):
    if m.chat.type != "private":
        u = await get_user(m.from_user.id)
        return await m.reply(f"💰 {fmt(u['balance'])} ⭐ (demo)")
    await screen_wallet(m, m.from_user.id)


@dp.message(Command("game", "play"))
async def cmd_game(m: Message):
    await screen_games(m, m.from_user.id)


@dp.message(Command("lang"), F.chat.type == "private")
async def cmd_lang(m: Message):
    await screen_settings(m, m.from_user.id)


@dp.message(F.chat.type == "private", F.text.in_(set(ACTION_BY_TEXT)))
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
               "profile": screen_profile, "vip": screen_vip, "ref": screen_ref, "top": screen_top, "checks": screen_checks,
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
        lines.append(f"{i}. {html.escape(name)} — {fmt_big(r['turnover'])} ⭐")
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


# ---------- вывод вручную (только тестовый сервер, звёзды без денежной ценности) ----------
def wd_kb(wid):
    return InlineKeyboardMarkup(inline_keyboard=[[
        ib("✅ Выполнено", f"wdadm:paid:{wid}"), ib("❌ Отклонить", f"wdadm:rejected:{wid}")]])


def wd_card(r):
    return (f"📤 Заявка #{r['id']}\nИгрок: {r['user_id']}\n"
            f"Сумма: {fmt(r['amount'])} ⭐\n"
            f"Реквизиты: {html.escape(r['details'])}")


async def wd_start(ev, uid):
    u = await get_user(uid)
    CHECK_STATE.pop(uid, None)
    AWAIT_NICK.discard(uid)
    ADMIN_STATE.pop(uid, None)
    WD_STATE[uid] = {}
    await show(ev, T(u["lang"], "wd_ask", m=fmt(MIN_WD_C), bal=fmt(u["balance"])),
               InlineKeyboardMarkup(inline_keyboard=[[ib(T(u["lang"], "back"), "m:main")]]))


@dp.callback_query(F.data == "demo:wd", lambda c: STARS_ON)
async def wd_open(c: CallbackQuery):
    if c.message.chat.type != "private":
        return await c.answer("Откройте личный чат с ботом", show_alert=True)
    await c.answer()
    await wd_start(c, c.from_user.id)


@dp.message(F.chat.type == "private", lambda m: STARS_ON,
            F.text.regexp(r"(?i)^(вывести|вывод|withdraw)(\s|$)"))
async def wd_text(m: Message):
    await wd_start(m, m.from_user.id)


@dp.message(F.chat.type == "private", F.text,
            lambda m: STARS_ON and m.from_user.id in WD_STATE
            and not m.text.startswith("/") and m.text not in ACTION_BY_TEXT)
async def wd_input(m: Message):
    uid = m.from_user.id
    u = await get_user(uid)
    lang, state, text = u["lang"], WD_STATE[uid], m.text.strip()
    if "amount" not in state:
        ok = re.fullmatch(r"[0-9]{1,7}([.,][0-9]{1,2})?", text)
        cents = round(float(text.replace(",", ".")) * 100) if ok else 0
        if not MIN_WD_C <= cents <= u["balance"]:
            return await m.answer(T(lang, "wd_bad", m=fmt(MIN_WD_C)))
        state["amount"] = cents
        return await m.answer(T(lang, "wd_details", a=fmt(cents)))
    if not 3 <= len(text) <= 200:
        return await m.answer(T(lang, "wd_bad_details"))
    state = WD_STATE.pop(uid, None)
    if not state:
        return
    cents = state["amount"]
    r = await create_withdrawal(uid, cents, text)
    if not r:
        return await m.answer(T(lang, "wd_bad", m=fmt(MIN_WD_C)))
    await m.answer(T(lang, "wd_sent", id=r["id"], a=fmt(cents)))


# ---------- автовыдача (только на сервере форка, см. STARS_ON) ----------
AUTO_WD = STARS_ON and os.environ.get("AUTO_WD", "1") == "1"
AUTO_WD_MAX = int(os.environ.get("AUTO_WD_MAX", "1000"))   # больше этого (в ⭐) — только вручную
AUTO_WD_DAY = int(os.environ.get("AUTO_WD_DAY", "2000"))   # ⭐ на игрока за сутки без подтверждения
NFT_WD_FEE = int(os.environ.get("NFT_WD_FEE", "30")) * 100   # плата за вывод NFT
AUTO_LOCK = asyncio.Lock()    # выдаём по одной заявке, чтобы не отдать один NFT дважды
AUTO_TASKS = set()


class Manual(Exception):
    """Точно ничего не отправлено: заявка остаётся на ручную выдачу."""


def auto_start(coro):
    t = asyncio.create_task(coro)
    AUTO_TASKS.add(t)
    t.add_done_callback(AUTO_TASKS.discard)


async def notify(chat_id, text, **kw):
    try:
        await bot.send_message(chat_id, text, **kw)
    except Exception:
        logging.exception("не удалось отправить сообщение %s", chat_id)


def split_stars(total: int, gifts: list):
    """Набирает ровно total звёзд минимальным числом подарков. None, если нельзя."""
    best = [[]] + [None] * total
    for x in range(1, total + 1):
        for g in gifts:
            p = g["star_count"]
            if p <= x and best[x - p] is not None and (best[x] is None or len(best[x - p]) + 1 < len(best[x])):
                best[x] = best[x - p] + [g]
    return best[total]


async def fork_gifts() -> list:
    return (await raw_api("getAvailableGifts"))["gifts"]


async def send_balance(r, sent: list):
    """Вывод звёзд с баланса бота игроку: метод Flashgram withdrawStarBalance."""
    stars, rest = divmod(r["amount"], 100)
    if rest or not 0 < stars <= AUTO_WD_MAX:
        raise Manual("дробная сумма или выше лимита AUTO_WD_MAX")
    # текущая заявка уже в статусе sending и входит в сумму
    day = await pool.fetchval(
        "SELECT COALESCE(SUM(amount),0)::bigint FROM withdrawals WHERE user_id=$1 "
        "AND status IN ('sending','paid','check') AND created > now() - interval '1 day'", r["user_id"])
    if day > AUTO_WD_DAY * 100:
        raise Manual("превышен суточный лимит AUTO_WD_DAY")
    # request_id не даст списать дважды за одну заявку
    try:
        await raw_api("withdrawStarBalance", user_id=r["user_id"], star_count=stars,
                      request_id=f"wd{r['id']}-{int(r['created'].timestamp())}")
    except RuntimeError as e:
        # отказ: ничего не отправлено. Маленькую сумму выдаём подарками, лимиты уже проверены выше
        if "STAR_COUNT_TOO_SMALL" not in str(e):
            raise
        await send_stars(r, sent)


async def send_stars(r, sent: list):
    stars, rest = divmod(r["amount"], 100)
    if rest or not 0 < stars <= AUTO_WD_MAX:
        raise Manual("дробная сумма или выше лимита AUTO_WD_MAX")
    # лимитированные подарки не берём: они заканчиваются
    plan = split_stars(stars, [g for g in await fork_gifts() if not g.get("total_count")])
    if not plan or len(plan) > 20:
        raise Manual("сумму не набрать подарками форка")
    for g in plan:
        await raw_api("sendGift", user_id=r["user_id"], gift_id=g["id"])
        sent.append(g["star_count"])


async def send_item(r, sent: list):
    price = r["price"] or (await nft_card(r))["cents"]   # у NFT цена в заявке не хранится
    if not price or price > AUTO_WD_MAX * 100:
        raise Manual("нет цены или предмет дороже лимита AUTO_WD_MAX")
    if r["gift"] == "__gift":
        # какой именно подарок придёт, неважно: главное та же стоимость
        stars = (r["price"] or 0) // 100
        gifts = [g for g in await fork_gifts() if not g.get("total_count")]
        same = [g for g in gifts if str(g["id"]) == r["model"]] or [g for g in gifts if g["star_count"] == stars]
        plan = same[:1] or (split_stars(stars, gifts) if stars > 0 else None)
        if not plan or len(plan) > 20:
            raise Manual("на форке не набрать подарками эту стоимость")
        for g in plan:
            await raw_api("sendGift", user_id=r["uid"], gift_id=g["id"])
            sent.append(g["star_count"])
        return
    if userbot.SESSION:
        return await userbot.transfer(r["uid"], r["gift"], await nft_prices(r["gift"]), nft_key, Manual)
    conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
    if not conn_id:
        raise Manual("аккаунт с NFT не подключён к боту")
    offset, found, uniques = "", [], []
    while True:
        page = await raw_api("getBusinessAccountGifts", business_connection_id=conn_id,
                             offset=offset, limit=100)
        batch = [g for g in page["gifts"] if g.get("type") == "unique"]
        uniques += batch
        found += [g for g in batch if g.get("can_be_transferred")
                  and nft_key(g.get("gift", {}).get("base_name", "")) == nft_key(r["gift"])]
        offset = page.get("next_offset")
        if not offset:
            break
    # сервер может не отдавать NFT в списке: берём запомненные из событий о получении
    listed = {g.get("owned_gift_id") for g in uniques}
    for row in await pool.fetch("SELECT value FROM settings WHERE key LIKE 'biznft:%'"):
        g = json.loads(row["value"])
        if g["owned_gift_id"] in listed:
            continue
        uniques.append(g)
        if (g.get("next_transfer_date", 0) <= time.time()
                and nft_key(g["gift"].get("base_name", "")) == nft_key(r["gift"])):
            found.append(g)
    if not found:
        raise Manual(why_not_found(r["gift"], uniques))
    # та же модель, а если её нет, самая дешёвая из этой коллекции
    prices = await nft_prices(r["gift"])

    def order(g):
        model = nft_key(g["gift"].get("model", {}).get("name", ""))
        return model != nft_key(r["model"]), prices.get(model, float("inf"))

    g = min(found, key=order)
    extra = {"star_count": g["transfer_star_count"]} if g.get("transfer_star_count") else {}
    await raw_api("transferGift", business_connection_id=conn_id,
                  owned_gift_id=g["owned_gift_id"], new_owner_chat_id=r["uid"], **extra)
    await pool.execute("DELETE FROM settings WHERE key=$1", "biznft:" + str(g["owned_gift_id"]))


async def remember_nft(msg: dict):
    """Запоминает NFT, пришедший на подключённый аккаунт, по служебному сообщению о нём."""
    info = msg.get("unique_gift")
    if not info or msg.get("from", {}).get("id") != msg.get("chat", {}).get("id"):
        return                              # не подарок или отправлен нами
    conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
    if not conn_id or str(msg.get("business_connection_id")) != conn_id:
        return
    name = html.escape(str(info.get("gift", {}).get("base_name", "?")))
    owned = info.get("owned_gift_id")
    if not owned:
        return await notify(ADMIN_ID, f"⚠️ Пришёл NFT {name}, но сервер не передал owned_gift_id")
    keep = {k: info[k] for k in ("gift", "owned_gift_id", "transfer_star_count", "next_transfer_date") if k in info}
    keep["type"] = "unique"
    async with pool.acquire() as conn:
        await set_setting(conn, f"biznft:{owned}", json.dumps(keep, ensure_ascii=False))
    await notify(ADMIN_ID, f"📥 Запомнил NFT {name} для автовыдачи")
    if userbot.SESSION:
        return
    try:
        await credit_nft(msg, info)
    except Exception:
        logging.exception("депозит NFT")
        await notify(ADMIN_ID, f"⚠️ Депозит NFT {name}: ошибка. Проверьте баланс игрока "
                               f"{msg['from']['id']} и при необходимости выдайте вручную")


async def credit_nft(msg: dict, info: dict):
    """Депозит NFT: подарок попадает в инвентарь отправителя."""
    sender = msg["from"]
    uid = sender["id"]
    if not STARS_ON or uid == ADMIN_ID or sender.get("is_bot"):
        return
    gift = str(info.get("gift", {}).get("base_name", ""))
    model = str(info.get("gift", {}).get("model", {}).get("name", ""))
    title = html.escape(f"{gift} ({model})")
    # только передача и перепродажа; выкуп по предложению и апгрейд депозитом не считаются
    if info.get("origin", "transfer") not in ("transfer", "resale"):
        return await notify(ADMIN_ID, f"⚠️ NFT {title} от {uid}: origin={html.escape(str(info['origin']))}, "
                                      "не зачислен автоматически")
    if not gift:
        return await notify(ADMIN_ID, f"⚠️ NFT от {uid}: нет названия, не зачислен")
    # подарок определяется только по названию: зачисляется самая дешёвая модель коллекции
    rows = [r for r in await pool.fetch("SELECT gift,model FROM nft_models")
            if nft_key(r["gift"]) == nft_key(gift)]
    if not rows:
        return await notify(ADMIN_ID, f"⚠️ NFT {title} от {uid}: коллекции нет в каталоге, не зачислен")
    prices = await nft_prices(rows[0]["gift"])
    best = min(rows, key=lambda r: NFT_PRICES.get((r["gift"], r["model"]))
               or prices.get(nft_key(r["model"])) or float("inf"))
    gift, model = best["gift"], best["model"]
    title = html.escape(f"{gift} ({model})")
    await get_user(uid)
    async with pool.acquire() as conn, conn.transaction():
        # повторная доставка того же сообщения не зачислится дважды
        new = await conn.fetchval(
            "INSERT INTO settings(key, value) VALUES($1,$2) ON CONFLICT DO NOTHING RETURNING 1",
            f"nftdep:{info.get('owned_gift_id') or str(uid) + ':' + str(msg['message_id'])}", f"{gift} | {model}")
        if not new:
            return
        await conn.execute("INSERT INTO inv(uid,gift,model) VALUES($1,$2,$3)", uid, gift, model)
    await notify(uid, f"✅ {title} добавлен в инвентарь")
    await notify(ADMIN_ID, f"💎 Депозит NFT {title} от {uid}: добавлен в инвентарь")


async def poll_nft_deposits():
    """Раз в 30 секунд ищет на подключённом аккаунте новые NFT и зачисляет их отправителям."""
    # всё, что лежало на аккаунте до первого запуска, депозитом не считается
    await pool.execute("INSERT INTO settings(key, value) VALUES('nftpoll_since',$1) ON CONFLICT DO NOTHING",
                       str(int(time.time())))
    since = int(await pool.fetchval("SELECT value FROM settings WHERE key='nftpoll_since'"))
    while True:
        try:
            conn_id = await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")
            offset = ""
            while conn_id:
                page = await raw_api("getBusinessAccountGifts", business_connection_id=conn_id,
                                     offset=offset, limit=100, exclude_from_blockchain=True)
                for g in page["gifts"]:
                    sender, owned = g.get("sender_user"), g.get("owned_gift_id")
                    if g.get("type") != "unique" or not sender or not owned or g.get("send_date", 0) < since:
                        continue
                    if await pool.fetchval("SELECT 1 FROM settings WHERE key=$1", f"nftdep:{owned}"):
                        continue
                    try:
                        await credit_nft({"from": sender, "message_id": owned},
                                         {"gift": g["gift"], "owned_gift_id": owned})
                    except Exception:
                        logging.exception("депозит NFT %s", owned)
                offset = page.get("next_offset")
                if not offset:
                    break
        except Exception as e:
            logging.warning("проверка NFT на аккаунте: %s", e)
        await asyncio.sleep(30)


async def nft_dep_url() -> str:
    """Ссылка на аккаунт, который принимает NFT: тот, что подключён к боту."""
    if not STARS_ON or not (userbot.SESSION or await pool.fetchval("SELECT value FROM settings WHERE key='biz_conn'")):
        return ""
    name = os.environ.get("NFT_DEPOSIT_USERNAME", "").strip().lstrip("@")
    if not name:
        try:
            name = (await fetch_chat(ADMIN_ID)).get("username", "")
        except Exception as e:
            logging.warning("username для депозита NFT: %s", e)
    return f"https://t.me/{name}" if name else ""


async def webapp_nftdep(request: web.Request):
    return web.json_response({"url": await nft_dep_url()})


@web.middleware
async def nft_watch(request: web.Request, handler):
    if (request.path == WEBHOOK_PATH
            and request.headers.get("X-Telegram-Bot-Api-Secret-Token") == SECRET):
        try:
            msg = (await request.json()).get("business_message")
            if msg:
                # в лог только названия полей, без текста переписки
                logging.info("business_message: %s", ", ".join(msg))
                async with pool.acquire() as conn:    # нужен для /nftfind
                    await set_setting(conn, "biz_last_msg", str(msg["message_id"]))
                await remember_nft(msg)
        except Exception:
            logging.exception("не удалось разобрать business_message")
    return await handler(request)


def why_not_found(gift: str, uniques: list) -> str:
    """Объясняет, почему среди NFT аккаунта нечего передать."""
    same = [g for g in uniques if nft_key(g.get("gift", {}).get("base_name", "")) == nft_key(gift)]
    if same:
        dates = [g["next_transfer_date"] for g in same if g.get("next_transfer_date", 0) > time.time()]
        if dates:
            when = time.strftime("%d.%m %H:%M UTC", time.gmtime(min(dates)))
            return f"{gift} на аккаунте есть, но передать можно только после {when}"
        return (f"{gift} на аккаунте есть, но Telegram не разрешает боту передачу. "
                "Проверьте право бота на передачу подарков в настройках бизнес-аккаунта")
    names = sorted({g.get("gift", {}).get("base_name", "?") for g in uniques})
    if not names:
        return "бот не видит на подключённом аккаунте ни одного NFT. Проверьте, тот ли аккаунт подключён"
    return f"бот не видит {gift} на подключённом аккаунте. Видит: {', '.join(names[:30])}"


async def refund_wd_fee(conn, r):
    if r["fee"]:
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", r["fee"], r["uid"])
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'give',$2)", r["uid"], r["fee"])


async def auto_deliver(table, r, send, card, kb, uid):
    """pending -> sending -> paid. При отказе до отправки назад в pending, при неясном исходе check."""
    if not AUTO_WD:
        return await notify(ADMIN_ID, card, reply_markup=kb)
    async with AUTO_LOCK:
        # захват заявки: пока идёт отправка, кнопки админа её не тронут
        if not await pool.fetchval(
                f"UPDATE {table} SET status='sending' WHERE id=$1 AND status='pending' RETURNING id", r["id"]):
            return
        sent, status, why = [], "paid", ""
        try:
            await send(r, sent)
        except (Manual, RuntimeError) as e:       # RuntimeError: сервер ответил отказом
            status, why = ("check" if sent else "pending"), str(e)
        except Exception as e:                    # таймаут и т.п.: могло уйти, не повторяем
            logging.exception("автовыдача %s #%s", table, r["id"])
            status, why = "check", "неясный исход: " + type(e).__name__
        await pool.execute(f"UPDATE {table} SET status=$1 WHERE id=$2", status, r["id"])
    # Flashgram передаёт NFT только тому, кто общался с аккаунтом за последние 24 часа
    if table == "item_wd" and status == "pending" and "BUSINESS_PEER_USAGE_MISSING" in why:
        async with pool.acquire() as conn, conn.transaction():      # ничего не ушло: возвращаем предмет
            if await conn.fetchval("DELETE FROM item_wd WHERE id=$1 AND status='pending' RETURNING id", r["id"]):
                await refund_wd_fee(conn, r)
                await conn.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,$2,$3,$4)",
                                   r["uid"], r["gift"], r["model"], r["price"])
        url = await nft_dep_url()
        who = "@" + url.rsplit("/", 1)[1] if url else "аккаунту выдачи NFT"
        return await notify(uid, f"✋ Чтобы получить NFT, сначала напишите любое сообщение {who}, "
                                 "потом снова нажмите «Вывести». Предмет вернулся в инвентарь.")
    if status == "paid":
        await notify(uid, f"✅ Заявка #{r['id']} выполнена автоматически")
        return await notify(ADMIN_ID, card + "\n\n✅ Выдано автоматически")
    warn = f"\n\n⚠️ Не выдано автоматически: {html.escape(why)}"
    if status == "check":
        warn += "\nПроверьте, что дошло, прежде чем нажимать кнопку."
        if sent:
            warn += f"\nУже отправлено подарков на {sum(sent)} ⭐."
    await notify(ADMIN_ID, card + warn, reply_markup=kb)


@dp.business_connection()
async def biz_connected(bc):
    if bc.user.id != ADMIN_ID:
        return
    async with pool.acquire() as conn:
        await set_setting(conn, "biz_conn", bc.id if bc.is_enabled else "")


async def create_withdrawal(uid, cents, details):
    """Общее для бота и мини-аппа: атомарно списывает, создаёт заявку и пишет админу."""
    async with pool.acquire() as conn, conn.transaction():
        taken = await conn.fetchval(
            "UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1 RETURNING 1",
            cents, uid)
        if not taken:
            return None
        r = await conn.fetchrow(
            "INSERT INTO withdrawals(user_id, amount, details) VALUES($1,$2,$3) RETURNING *",
            uid, cents, details)
        await conn.execute(
            "INSERT INTO tx(user_id, kind, amount) VALUES($1,'withdraw',$2)", uid, -cents)
    # AUTO_STARS=1 включает автовывод звёзд, иначе заявки выдаются вручную
    if os.environ.get("AUTO_STARS") == "1":
        auto_start(auto_deliver("withdrawals", r, send_balance, wd_card(r), wd_kb(r["id"]), uid))
    else:
        await notify(ADMIN_ID, wd_card(r), reply_markup=wd_kb(r["id"]))
    return r


async def webapp_withdraw(request: web.Request):
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        cents, details = body["cents"], str(body["details"]).strip()
    except (ValueError, KeyError, TypeError):
        return web.json_response({"error": "Неверный запрос"})
    if uid is None:
        return web.json_response({"error": f"Вход не прошёл: {WEBAPP_WHY}"})
    if not is_admin(uid) and await missing_channels(uid):
        return web.json_response({"error": "Сначала подпишитесь на канал (напишите боту /start)"})
    async with LOCKS[uid]:
        u = await get_user(uid)
        lang = u["lang"]
        if not STARS_ON:
            return web.json_response({"error": T(lang, "demo_alert")})
        if type(cents) is not int or not MIN_WD_C <= cents <= u["balance"]:
            return web.json_response({"error": T(lang, "wd_bad", m=fmt(MIN_WD_C))})
        if not 3 <= len(details) <= 200:
            return web.json_response({"error": T(lang, "wd_bad_details")})
        r = await create_withdrawal(uid, cents, details)
        if not r:
            return web.json_response({"error": T(lang, "no_funds")})
        u = await get_user(uid)
    return web.json_response({"ok": T(lang, "wd_sent", id=r["id"], a=fmt(cents)),
                              "balance": fmt(u["balance"])})


@dp.message(Command("withdrawals"), F.chat.type == "private")
async def wd_list(m: Message):
    if not is_admin(m.from_user.id):
        return
    items = await pool.fetch("SELECT * FROM item_wd WHERE status='pending' ORDER BY id LIMIT 20")
    for r in items:
        await m.answer(wdi_card(r), reply_markup=wdi_kb(r["id"]))
    if not STARS_ON:
        if not items:
            await m.answer("Заявок нет")
        return
    rows = await pool.fetch(
        "SELECT * FROM withdrawals WHERE status IN ('pending','check') ORDER BY id LIMIT 20")
    if not rows and not items:
        return await m.answer("Заявок нет")
    for r in rows:
        await m.answer(wd_card(r), reply_markup=wd_kb(r["id"]))


@dp.callback_query(F.data.startswith("wdadm:"))
async def wd_decide(c: CallbackQuery):
    if not STARS_ON or not is_admin(c.from_user.id):
        return await c.answer()
    _, status, wid = c.data.split(":")
    if status not in ("paid", "rejected"):
        return await c.answer()
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.fetchrow(
            "UPDATE withdrawals SET status=$1 WHERE id=$2 AND status IN ('pending','check') RETURNING *",
            status, int(wid))
        if r and status == "rejected":
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2",
                               r["amount"], r["user_id"])
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'withdraw',$2)",
                               r["user_id"], r["amount"])
    if not r:
        return await c.answer("Заявка уже обработана", show_alert=True)
    await c.answer("Готово")
    await c.message.edit_reply_markup(reply_markup=None)
    u = await get_user(r["user_id"])
    try:
        await bot.send_message(r["user_id"], T(u["lang"], f"wd_{status}", id=r["id"], a=fmt(r["amount"])))
    except Exception:
        logging.warning("не удалось написать игроку %s", r["user_id"])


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
    kb = InlineKeyboardMarkup(inline_keyboard=await check_kb(
        lang, code, [ib(T(lang, "ck_mine"), "ck:list")]))
    msg = ev.message if isinstance(ev, CallbackQuery) else ev
    await msg.answer_photo(BufferedInputFile(check_png(amount, n), "check.jpg"),
                           caption=T(lang, "ck_done", a=fmt(amount), n=n, tot=fmt(amount * n), link=link),
                           reply_markup=kb)
    if isinstance(ev, CallbackQuery):
        await ev.answer()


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
        kb_rows = [[ib(f"{'🟢' if r['status'] == 'active' else '⚪'} {fmt(r['amount'])} ⭐ × "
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


@dp.message(F.chat.type == "private", F.text, waiting_check)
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


@lru_cache(maxsize=256)
def check_png(cents: int, n: int = 1) -> bytes:
    """Картинка чека: крупная сумма, число активаций, куб DarkCube."""
    W, H = 1000, 560
    ramp = Image.linear_gradient("L").resize((W, H))
    img = Image.composite(Image.new("RGB", (W, H), "#160b33"), Image.new("RGB", (W, H), "#5b2bd1"), ramp)
    d = ImageDraw.Draw(img)
    f = lambda size: ImageFont.load_default(size=size)

    def cube(x, y, r, top, left, right):
        h = r // 2
        d.polygon([(x, y - r), (x + r, y - h), (x, y), (x - r, y - h)], fill=top)
        d.polygon([(x - r, y - h), (x, y), (x, y + r), (x - r, y + h)], fill=left)
        d.polygon([(x + r, y - h), (x, y), (x, y + r), (x + r, y + h)], fill=right)

    for x, y, r in ((690, 90, 30), (800, 250, 44), (920, 380, 28), (720, 440, 22)):
        cube(x, y, r, "#6a43d6", "#452a9c", "#553399")
    cube(880, 120, 76, "#d9c8ff", "#8f63f0", "#b194ff")
    d.text((60, 62), f"x {n}", font=f(46), fill="white", anchor="lm")
    amount = fmt(cents)
    size = 210
    while d.textlength(amount, font=f(size)) > 520:
        size -= 10
    d.text((55, 300), amount, font=f(size), fill="white", anchor="lm", stroke_width=4, stroke_fill="white")
    sx, sy = 55 + d.textlength(amount, font=f(size)) + 70, 300
    d.polygon([(sx + (60 if i % 2 == 0 else 27) * math.sin(i * math.pi / 5),
                sy - (60 if i % 2 == 0 else 27) * math.cos(i * math.pi / 5)) for i in range(10)],
              fill="#ffc83d")
    d.text((60, 495), "DARKCUBE CASINO", font=f(38), fill="#d9c8ff", anchor="lm")
    buf = io.BytesIO()
    img.save(buf, "JPEG", quality=92)
    return buf.getvalue()


async def check_image_handler(request: web.Request):
    v, n = request.match_info["cents"], request.match_info["n"]
    if not (v.isdigit() and n.isdigit() and len(v) <= 7 and len(n) <= 4
            and CHECK_MIN_C <= int(v) <= CHECK_MAX_C and 1 <= int(n) <= CHECK_MAX_N):
        raise web.HTTPNotFound()
    return web.Response(body=check_png(int(v), int(n)), content_type="image/jpeg")


async def check_kb(lang, code, back):
    if (await bot.me()).supports_inline_queries:      # выбор чата -> чек с картинкой
        share = InlineKeyboardButton(text=T(lang, "ck_share"), switch_inline_query=code)
    else:
        share = InlineKeyboardButton(text=T(lang, "ck_share"),
                                     url=f"https://t.me/share/url?url={quote(await check_link(code), safe='')}")
    return [[share], back]


async def inline_checks(q: InlineQuery):
    """@бот в любом чате -> ваши активные чеки картинками (нужен /setinline)."""
    logging.info("INLINE от %s, запрос=%r", q.from_user.id, q.query)
    uid = q.from_user.id
    lang = (await get_user(uid))["lang"]
    rows = await pool.fetch("SELECT code, amount, total FROM checks WHERE creator=$1 AND status='active' "
                            "AND ($2 = '' OR code=$2) ORDER BY created DESC LIMIT 20",
                            uid, q.query.strip())
    results = []
    for r in rows:
        url = f"{BASE_URL}/checkimg/{r['amount']}_{r['total']}.jpg"
        results.append(InlineQueryResultPhoto(
            id=r["code"], photo_url=url, thumbnail_url=url, photo_width=1000, photo_height=560,
            caption=T(lang, "ck_msg", a=fmt(r["amount"])), parse_mode=None,
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
                text=T(lang, "ck_get", a=fmt(r["amount"])), url=await check_link(r["code"]))]])))
    button = InlineQueryResultsButton(text=T(lang, "ck_create"), start_parameter="checks")
    await q.answer(results, cache_time=1, is_personal=True, button=button)


# ---------- админка (только ADMIN_ID) ----------
WD_STATE = {}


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
        f"Общая сумма балансов: {fmt(r['s'])} ⭐\n\n"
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


@dp.message(Command("botbalance"), F.chat.type == "private")
async def cmd_botbalance(m: Message):
    """Админ: сколько денег лежит на самом боте (Stars и, если подключён, CryptoBot)."""
    if not is_admin(m.from_user.id):
        return
    lines = ["🤖 Баланс бота", ""]
    try:
        r = await raw_api("getMyStarBalance")
        stars = r["amount"] + r.get("nanostar_amount", 0) / 1e9
        lines.append(f"⭐ Stars: {stars:g}")
    except Exception as e:
        logging.warning("getMyStarBalance: %s", e)
        lines.append("⭐ Stars: не удалось получить")
    if CP_TOKEN:
        try:
            async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as sess:
                async with sess.get(f"{CP_HOST}/api/getBalance",
                                    headers={"Crypto-Pay-API-Token": CP_TOKEN}) as resp:
                    data = await resp.json()
            if not data.get("ok"):
                raise RuntimeError(data.get("error"))
            coins = [f"{c['currency_code']}: {c['available']}" for c in data["result"]
                     if float(c["available"]) > 0]
            lines += ["", "💎 CryptoBot:", *(coins or ["пусто"])]
        except Exception as e:
            logging.warning("Crypto Pay getBalance: %s", e)
            lines += ["", "💎 CryptoBot: не удалось получить"]
    await m.answer("\n".join(lines), parse_mode=None)


@dp.message(Command("nftgive"), F.chat.type == "private")
async def nft_give(m: Message, command: CommandObject):
    """Ручное зачисление: /nftgive ID_игрока Подарок [| Модель]. Без модели берётся самая дешёвая."""
    if not is_admin(m.from_user.id):
        return
    mt = re.fullmatch(r"\s*(\d{1,15})\s+([^|]+?)\s*(?:\|\s*([^|]+?)\s*)?", command.args or "")
    if not mt:
        return await m.answer("Формат: /nftgive ID_игрока Подарок, например /nftgive 811 Eternal Rose", parse_mode=None)
    uid = int(mt[1])
    if not STARS_ON or uid == ADMIN_ID:
        return await m.answer("Себе зачислить нельзя, и депозит работает только при STARS_ON", parse_mode=None)
    if not await pool.fetchval("SELECT 1 FROM users WHERE id=$1", uid):
        return await m.answer("Игрок не найден: он должен сначала открыть бота", parse_mode=None)
    gift, model = mt[2], mt[3]
    if not model:
        rows = [r for r in await pool.fetch("SELECT gift,model FROM nft_models")
                if nft_key(r["gift"]) == nft_key(gift)]
        if not rows:
            return await m.answer("Такого подарка нет в каталоге. Проверьте название или укажите модель: "
                                  "/nftgive ID Подарок | Модель", parse_mode=None)
        prices = await nft_prices(rows[0]["gift"])

        def price(r):
            return (NFT_PRICES.get((r["gift"], r["model"])) or prices.get(nft_key(r["model"]))
                    or float("inf"))
        best = min(rows, key=price)
        gift, model = best["gift"], best["model"]
    await credit_nft({"from": {"id": uid}, "message_id": f"manual{m.message_id}"},
                     {"gift": {"base_name": gift, "model": {"name": model}}})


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
        f"🏦 Банк\n\nДолг игрокам (сумма балансов): {fmt(b['liab'])} ⭐ ({b['n']} игроков)\n"
        f"Пополнено всего: {fmt(t['dep'])} ⭐\nВыведено и в заявках: {fmt(t['wd'])} ⭐\n"
        f"Заявок ждут выплаты: {w['n']} на {fmt(w['s'])} ⭐\n\n"
        f"Ваш результат, если все выведут баланс сейчас: {fmt(net)} ⭐")


ADMIN_STATE = {}                 # uid -> "give" | "take" | "info"
ADMIN_ID_RE = re.compile(r"^\s*(\d{1,15})\s*$")
ADMIN_ID_AMOUNT_RE = re.compile(r"^\s*(\d{1,15})\s+(\d+(?:[.,]\d{1,2})?)\s*\$?\s*$")


def is_admin(uid) -> bool:
    return bool(ADMIN_ID) and uid == ADMIN_ID


def admin_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib("➕ Выдать валюту", "adm:give"), ib("➖ Списать валюту", "adm:take")],
        [ib("🔎 Игрок по ID", "adm:info")],
        [ib(f"🎯 RTP: {RTP_PCT}%" if RTP_PCT else "🎯 RTP: стандартный", "rtpm:list")],
        [ib("📢 Каналы подписки", "subch:list")],
        [ib("➕ Добавить NFT", "na:open"), ib("💎 Цены NFT", "nftp:list")],
        [ib("📋 Вывод NFT", "nl:open:0")],
        [ib("📨 Рассылка", "bc:new")],
        [ib("📊 Статистика", "st:show"), ib("🏆 Турнир", "st:tour")],
        [ib("🗳 Новое голосование", "poll:new"), ib("🏁 Завершить", "poll:end")],
    ])


ADMIN_HINT = {
    "give": "➕ Выдача валюты\n\nОтправьте: ID сумма\nНапример: 8481502306 5.5",
    "take": "➖ Списание валюты\n\nОтправьте: ID сумма\nНапример: 8481502306 5.5",
    "info": "🔎 Отправьте ID игрока",
    "rtp": "🎯 Отправьте RTP в процентах, от 50 до 100, например 95\n\n"
           "0: вернуть стандартный (кубики 100%, мины, ракета и апгрейд подарков 96%, слоты мини-аппа 89%)",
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
            f"💰 Баланс: {fmt(r['balance'])} ⭐\n📊 Оборот: {fmt(r['turnover'])} ⭐\n"
            f"📥 Пополнений: {fmt(r['dep'])} ⭐\n🎁 Бонусов: {fmt(r['bonus_total'])} ⭐\n"
            f"👥 Рефералов: {r['refs']}" + (f"\n🔗 Пригласил: {r['referrer']}" if r["referrer"] else ""))


async def admin_do(m: Message, kind, target, cents):
    ok, bal = await admin_adjust(target, cents, kind)
    if bal is None:
        return await m.answer("❌ Игрок с таким ID не найден (он должен хотя бы раз запустить бота)")
    if not ok:
        return await m.answer(f"❌ Недостаточно средств у игрока (баланс {fmt(bal)} ⭐)")
    sign = "+" if kind == "give" else "−"
    await m.answer(f"✅ {target}: {sign}{fmt(cents)} ⭐\n👛 Баланс: {fmt(bal)} ⭐",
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


def rtp_games():
    return {**{k: g["emoji"] for k, g in GAMES.items() if k != "slots"},
            "slots": "🎰 Слоты", "mines": "💣 Мины", "rocket": "🚀 Ракета", "upgrade": "⬆️ Апгрейд"}


def rtp_menu():
    def val(v):
        return f"{v}%" if v else "станд."
    rows = [[ib(f"🌐 Общий: {val(RTP_PCT)}", "rtpm:g:all")]]
    btns = [ib(f"{name}: {val(GAME_RTP.get(k))}" + ("" if k in GAME_RTP else " (общ.)"), f"rtpm:g:{k}")
            for k, name in rtp_games().items()]
    rows += [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([ib(("✅ " if UP_BOOST == v else "") + ("Без буста" if v == 100 else f"🔥 Апгрейд x{v / 100:g}"),
                    f"rtpm:b:{v}") for v in (100, 120, 150)])
    rows.append([ib(f"🧪 Тест апгрейда (только админ): {'вкл' if UP_TEST else 'выкл'}", "rtpm:t")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


RTP_TEXT = ("🎯 RTP по играм: сколько в среднем возвращается игрокам. Меньше RTP = больше преимущество.\n"
            "Кубики и слоты: меняется выплата. Мины и ракета: множитель. Апгрейд: шанс.\n"
            "«общ.» = действует общий RTP.")


@dp.callback_query(F.data.startswith("rtpm:"))
async def rtp_panel(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    parts = c.data.split(":")
    ADMIN_STATE.pop(c.from_user.id, None)
    if parts[1] == "g":
        key = parts[2]
        ADMIN_STATE[c.from_user.id] = f"rtp:{key}"
        kb = [[ib(f"{v}%", f"rtpm:s:{key}:{v}") for v in (80, 90, 95, 100)],
              [ib("↩️ Сбросить", f"rtpm:s:{key}:0"), ib("⬅️ Назад", "rtpm:list")]]
        await c.message.answer(f"{rtp_games().get(key, '🌐 Общий')}: нажмите значение или отправьте число от 50 до 100",
                               reply_markup=InlineKeyboardMarkup(inline_keyboard=kb), parse_mode=None)
        return await c.answer()
    if parts[1] == "b" and parts[2] in ("100", "120", "150"):
        await set_setting(pool, "up_boost", parts[2])
        await load_rtp()
    if parts[1] == "t":
        await set_setting(pool, "up_test", "0" if UP_TEST else "1")
        await load_rtp()
    if parts[1] == "s":
        await save_rtp(parts[2], int(parts[3]))
    await c.message.answer(RTP_TEXT, reply_markup=rtp_menu(), parse_mode=None)
    await c.answer("Сохранено" if parts[1] == "s" else None)


async def save_rtp(key, value):
    if key != "all" and key not in rtp_games():
        return
    await set_setting(pool, "rtp" if key == "all" else f"rtp_{key}", str(value))
    await load_rtp()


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


# ---------- ручные цены NFT ----------
NFT_PRICES = {}                  # (подарок, модель) -> цена в центах ⭐, задана админом


NFT_NOWD = set()                 # (подарок, модель), которые нельзя вывести, только продать


async def load_nft_prices():
    rows = await pool.fetch("SELECT gift,model,price FROM nft_models WHERE price IS NOT NULL")
    NFT_PRICES.clear()
    NFT_PRICES.update({(r["gift"], r["model"]): r["price"] for r in rows})
    rows = await pool.fetch("SELECT gift,model FROM nft_nowd")
    NFT_NOWD.clear()
    NFT_NOWD.update((r["gift"], r["model"]) for r in rows)


async def nft_prices_kb():
    rows = await pool.fetch("SELECT id,gift,model,price FROM nft_models ORDER BY gift,model LIMIT 60")
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib(f"{r['gift']} {r['model']}: {fmt(r['price']) + ' ⭐' if r['price'] else 'авто'}"[:60],
            f"nftp:set:{r['id']}")] for r in rows]) if rows else None


@dp.callback_query(F.data.startswith("nftp:"))
async def nftp_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid):
        return await c.answer()
    ADMIN_STATE.pop(uid, None)
    AWAIT_NICK.discard(uid)
    CHECK_STATE.pop(uid, None)
    await c.answer()
    if c.data == "nftp:list":
        kb = await nft_prices_kb()
        return await c.message.answer(
            "💎 Цены NFT. Выберите модель:" if kb else
            "Моделей пока нет. Добавьте: /nftadd Подарок | Модель", reply_markup=kb, parse_mode=None)
    r = await pool.fetchrow("SELECT * FROM nft_models WHERE id=$1", int(c.data.split(":")[2]))
    if not r:
        return await c.message.answer("Модель не найдена")
    ADMIN_STATE[uid] = f"nftprice:{r['id']}"
    await c.message.answer(f"{r['gift']} {r['model']}\n\nОтправьте цену в ⭐, например 1500.\n"
                           "0: вернуть автоматическую цену MarketApp.", parse_mode=None)


async def admin_nft_price(m: Message, item_id: int):
    text = m.text.strip().replace(",", ".")
    if not re.fullmatch(r"\d{1,9}(\.\d{1,2})?", text):
        return await m.answer("Отправьте число, например 1500 (0: авто)", parse_mode=None)
    cents = round(float(text) * 100) or None
    r = await pool.fetchrow("UPDATE nft_models SET price=$1 WHERE id=$2 RETURNING gift,model", cents, item_id)
    ADMIN_STATE.pop(m.from_user.id, None)
    if not r:
        return await m.answer("Модель не найдена")
    await load_nft_prices()
    value = f"{fmt(cents)} ⭐" if cents else "авто (MarketApp)"
    await m.answer(f"✅ {r['gift']} {r['model']}: {value}", parse_mode=None,
                   reply_markup=await nft_prices_kb())


def waiting_admin(m: Message) -> bool:
    t = m.text or ""
    return (is_admin(m.from_user.id) and m.from_user.id in ADMIN_STATE
            and not t.startswith("/") and t not in ACTION_BY_TEXT)


# ---------- каналы обязательной подписки: управление ----------
def waiting_channel(m: Message) -> bool:
    return (is_admin(m.from_user.id) and ADMIN_STATE.get(m.from_user.id) == "sub"
            and not (m.text or "").startswith("/") and (m.text or "") not in ACTION_BY_TEXT)


async def channels_screen():
    text = "📢 Каналы обязательной подписки\n\n"
    text += ("\n".join(f"{i}. {c['title'][:40]}" for i, c in enumerate(CHANNELS, 1))
             or "Список пуст, подписка не требуется.")
    rows = [[ib(f"🗑 Удалить: {c['title'][:30]}", f"subch:del:{c['chat_id']}")] for c in CHANNELS]
    rows.append([ib("➕ Добавить канал", "subch:add")])
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


@dp.callback_query(F.data.startswith("subch:"))
async def subch_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid) or c.message.chat.type != "private":
        return await c.answer()
    act = c.data.split(":")
    ADMIN_STATE.pop(uid, None)
    if act[1] == "add":
        AWAIT_NICK.discard(uid)
        CHECK_STATE.pop(uid, None)
        ADMIN_STATE[uid] = "sub"
        await c.answer()
        return await c.message.answer(
            "Сначала сделайте бота админом канала.\n\n"
            "Потом отправьте @username канала или перешлите сюда любой пост из него.\n"
            "Для закрытого канала можно так: -1001234567890 https://t.me/+ссылка",
            parse_mode=None)
    if act[1] == "del":
        await pool.execute("DELETE FROM sub_channels WHERE chat_id=$1", int(act[2]))
        await load_channels()
    await c.answer()
    text, kb = await channels_screen()
    await c.message.answer(text, reply_markup=kb, parse_mode=None)


@dp.message(F.chat.type == "private", waiting_channel)
async def subch_input(m: Message):
    parts = (m.text or "").split()
    link = ""
    origin = getattr(m.forward_origin, "chat", None)
    if origin is not None and m.forward_origin.type == "channel":
        ref = f"@{origin.username}" if origin.username else origin.id
    elif parts:
        ref = next((p for p in parts if p.startswith("@")), parts[0])
        if "t.me/" in ref and "t.me/+" not in ref:
            ref = "@" + ref.rstrip("/").split("/")[-1]
        if ref.lstrip("-").isdigit():
            ref = int(ref)
        if len(parts) > 1 and parts[1].startswith("https://t.me/"):
            link = parts[1]
    else:
        return await m.answer("Отправьте @username или перешлите пост из канала")
    try:
        chat = await fetch_chat(ref)
        public = f"https://t.me/{chat['username']}" if chat.get("username") else ""
        me = await channel_member(chat["id"], public, bot.id)
        if chat["type"] != "channel" or me["status"] not in ("administrator", "creator"):
            return await m.answer("❌ Это должен быть канал, где бот назначен админом")
        url = link or (f"https://t.me/{chat['username']}" if chat.get("username") else "")
        if not url:
            url = (await bot.create_chat_invite_link(chat["id"])).invite_link
    except Exception as e:
        logging.warning("add channel failed: %s", e)
        return await m.answer(
            "❌ Не получилось. Проверьте, что бот админ канала и может приглашать по ссылке.\n"
            f"Ответ Telegram: {str(e)[:300]}", parse_mode=None)
    await pool.execute(
        "INSERT INTO sub_channels(chat_id, title, url) VALUES($1,$2,$3) "
        "ON CONFLICT(chat_id) DO UPDATE SET title=EXCLUDED.title, url=EXCLUDED.url",
        chat["id"], chat.get("title") or str(chat["id"]), url)
    await load_channels()
    ADMIN_STATE.pop(m.from_user.id, None)
    await m.answer("✅ Канал добавлен", parse_mode=None)
    text, kb = await channels_screen()
    await m.answer(text, reply_markup=kb, parse_mode=None)


# ---------- рассылка ----------
BC_TASKS: set = set()        # держим ссылку, чтобы задачу не удалил сборщик мусора


def waiting_broadcast(m: Message) -> bool:
    return (is_admin(m.from_user.id) and ADMIN_STATE.get(m.from_user.id) == "bc"
            and not (m.text or "").startswith("/") and (m.text or "") not in ACTION_BY_TEXT)


@dp.message(F.chat.type == "private", waiting_broadcast)
async def bc_input(m: Message):
    uid = m.from_user.id
    ADMIN_STATE.pop(uid, None)
    total = await pool.fetchval("SELECT count(*) FROM users")
    await m.reply(
        f"Разослать это сообщение? Получателей в базе: {total}",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[
            [ib("✅ Отправить", f"bc:send:{m.message_id}"), ib("❌ Отмена", "bc:cancel")]]))


async def run_broadcast(admin_id: int, message_id: int):
    ok = failed = 0
    try:
        rows = await pool.fetch("SELECT id FROM users")
        for r in rows:
            for _ in range(3):
                try:
                    await bot.copy_message(r["id"], admin_id, message_id)
                    ok += 1
                    break
                except TelegramRetryAfter as e:
                    await asyncio.sleep(e.retry_after + 1)
                except Exception as e:
                    logging.info("broadcast to %s failed: %s", r["id"], e)
                    failed += 1
                    break
            else:
                failed += 1
            await asyncio.sleep(0.05)          # около 20 сообщений в секунду
        await bot.send_message(admin_id, f"📨 Готово. Доставлено: {ok}, не доставлено: {failed}")
    except Exception:
        logging.exception("broadcast failed")
        await bot.send_message(admin_id, f"❌ Рассылка прервана. Доставлено: {ok}")


@dp.callback_query(F.data.startswith("bc:"))
async def bc_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid) or c.message.chat.type != "private":
        return await c.answer()
    act = c.data[3:]
    if act == "new":
        if BC_TASKS:
            return await c.answer("Предыдущая рассылка ещё идёт", show_alert=True)
        AWAIT_NICK.discard(uid)
        CHECK_STATE.pop(uid, None)
        ADMIN_STATE[uid] = "bc"
        await c.answer()
        return await c.message.answer("Отправьте сообщение для рассылки: текст, фото или видео.")
    await c.answer()
    try:
        await c.message.edit_reply_markup(reply_markup=None)
    except Exception:
        return                                 # кнопку уже нажали
    if act == "cancel":
        return await c.message.answer("Рассылка отменена")
    if not act.startswith("send:"):
        return await c.message.answer("Кнопка устарела, создайте рассылку заново")
    message_id = int(act.split(":")[1])
    if BC_TASKS:
        return await c.message.answer("Предыдущая рассылка ещё идёт")
    task = asyncio.create_task(run_broadcast(uid, message_id))
    BC_TASKS.add(task)
    task.add_done_callback(BC_TASKS.discard)
    await c.message.answer("⏳ Рассылка началась, пришлю отчёт.")


# ---------- голосование за чек ----------
POLL_DRAFT: dict = {}            # uid админа -> варианты до подтверждения


def parse_options(text: str):
    """'0.1 50;1 5' -> [(центы, активации)] или None."""
    res = []
    for part in re.split(r"[;\n]", text.strip()):
        mt = re.fullmatch(r"\s*(\d+(?:[.,]\d{1,2})?)\s+(\d+)\s*", part)
        if not mt:
            return None
        cents, n = round(float(mt[1].replace(",", ".")) * 100), int(mt[2])
        if not (CHECK_MIN_C <= cents <= CHECK_MAX_C and 1 <= n <= CHECK_MAX_N):
            return None
        res.append((cents, n))
    return res if 2 <= len(res) <= 5 else None


async def poll_kb(poll_id, options):
    counts = dict(await pool.fetch(
        "SELECT choice, count(*) FROM poll_votes WHERE poll_id=$1 GROUP BY choice", poll_id))
    return InlineKeyboardMarkup(inline_keyboard=[
        [ib(f"{fmt(c)} ⭐ × {n} чел. — {counts.get(i, 0)}", f"vote:{poll_id}:{i}")]
        for i, (c, n) in enumerate(options)])


async def send_to_users(text, kb):
    ok = failed = 0
    for r in await pool.fetch("SELECT id FROM users"):
        for _ in range(3):
            try:
                await bot.send_message(r["id"], text, reply_markup=kb, parse_mode=None)
                ok += 1
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except Exception as e:
                logging.info("poll send to %s failed: %s", r["id"], e)
                failed += 1
                break
        else:
            failed += 1
        await asyncio.sleep(0.05)
    return f"Игрокам в личку: отправлено {ok}, не отправлено {failed}"


@dp.callback_query(F.data.startswith("vote:"))
async def vote(c: CallbackQuery):
    _, poll_id, choice = c.data.split(":")
    poll_id, choice = int(poll_id), int(choice)
    poll = await pool.fetchrow("SELECT options FROM polls WHERE id=$1 AND active", poll_id)
    if not poll:
        return await c.answer("Голосование уже завершено", show_alert=True)
    res = await pool.execute(
        "INSERT INTO poll_votes VALUES($1,$2,$3) ON CONFLICT DO NOTHING",
        poll_id, c.from_user.id, choice)
    await c.answer("Голос принят" if res == "INSERT 0 1" else "Вы уже голосовали")
    try:
        await c.message.edit_reply_markup(
            reply_markup=await poll_kb(poll_id, parse_options(poll["options"])))
    except Exception:
        pass                        # счётчики не изменились или Telegram ограничил правки


def waiting_poll(m: Message) -> bool:
    return (is_admin(m.from_user.id) and ADMIN_STATE.get(m.from_user.id) == "poll"
            and not (m.text or "").startswith("/") and (m.text or "") not in ACTION_BY_TEXT)


@dp.message(F.chat.type == "private", F.text, waiting_poll)
async def poll_input(m: Message):
    options = parse_options(m.text)
    if not options:
        return await m.answer("Нужно от 2 до 5 строк вида: сумма количество", parse_mode=None)
    ADMIN_STATE.pop(m.from_user.id, None)
    POLL_DRAFT[m.from_user.id] = m.text
    preview = "\n".join(f"{fmt(c)} ⭐ × {n} = {fmt(c * n)} ⭐" for c, n in options)
    await m.answer(preview, reply_markup=InlineKeyboardMarkup(inline_keyboard=[
        [ib("✅ Разослать игрокам", "poll:send"), ib("❌ Отмена", "poll:cancel")]]))


@dp.callback_query(F.data.startswith("poll:"))
async def poll_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid) or c.message.chat.type != "private":
        return await c.answer()
    act = c.data[5:]
    await c.answer()
    say = c.message.answer
    active = await pool.fetchrow("SELECT id, options FROM polls WHERE active")
    if act == "new":
        if active:
            return await say("Сначала завершите текущее голосование")
        AWAIT_NICK.discard(uid)
        CHECK_STATE.pop(uid, None)
        ADMIN_STATE[uid] = "poll"
        return await say("Отправьте варианты, по одному в строке: сумма количество\n"
                         "Например:\n0.1 50\n1 5", parse_mode=None)
    if act in ("send", "cancel"):
        text = POLL_DRAFT.pop(uid, None)
        await c.message.edit_reply_markup(reply_markup=None)
        if act == "cancel" or not text or active:
            return await say("Отменено")
        poll_id = await pool.fetchval("INSERT INTO polls(options) VALUES($1) RETURNING id", text)
        report = await send_to_users("🗳 Какой чек раздать? Голосуйте!",
                                     await poll_kb(poll_id, parse_options(text)))
        return await say(report)
    if act == "end":
        # атомарно закрываем: двойное нажатие не создаст два чека
        row = await pool.fetchrow("UPDATE polls SET active=FALSE WHERE active RETURNING id, options")
        if not row:
            return await say("Активного голосования нет")
        options = parse_options(row["options"])
        counts = dict(await pool.fetch(
            "SELECT choice, count(*) FROM poll_votes WHERE poll_id=$1 GROUP BY choice", row["id"]))
        if not counts:
            return await say("Голосование закрыто, голосов нет, чек не создан")
        top = max(counts.values())
        cents, n = options[secrets.choice([i for i, v in counts.items() if v == top])]
        await get_user(uid)
        code = await create_check(uid, cents, n)
        if not code:
            await pool.execute("UPDATE polls SET active=TRUE WHERE id=$1", row["id"])
            return await say(f"Не хватает баланса: нужно {fmt(cents * n)} ⭐. "
                             "Выдайте себе через «Выдать валюту» и нажмите «Завершить» снова.")
        kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
            text=f"Получить {fmt(cents)} ⭐", url=await check_link(code))]])
        report = await send_to_users(
            f"🏁 Победил чек: {fmt(cents)} ⭐ × {n} активаций. Кто успел, тот получил!", kb)
        await say(report)


# ---------- статистика и турнир недели (недели по UTC) ----------
def week_start(back: int = 0):
    now = datetime.now(timezone.utc)
    monday = now.replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=now.weekday())
    return monday - timedelta(weeks=back)


async def tour_top(start, end, limit):
    return await pool.fetch(
        "SELECT t.user_id, -SUM(t.amount) AS total, u.full_name, u.nick, u.name_mode "
        "FROM tx t JOIN users u ON u.id = t.user_id "
        "WHERE t.kind='bet' AND t.created >= $1 AND t.created < $2 AND t.user_id <> $3 "
        "GROUP BY t.user_id, u.full_name, u.nick, u.name_mode "
        "ORDER BY total DESC, t.user_id LIMIT $4", start, end, ADMIN_ID, limit)


async def tour_prizes() -> list:
    v = await pool.fetchval("SELECT value FROM settings WHERE key='tour_prizes'")
    return [int(x) for x in v.split()] if v else []


async def set_setting(conn, key, value):
    await conn.execute("INSERT INTO settings VALUES($1,$2) "
                       "ON CONFLICT(key) DO UPDATE SET value=EXCLUDED.value", key, value)


async def tour_text(lang):
    prizes = await tour_prizes()
    rows = await tour_top(week_start(), week_start(-1), 10)
    ru = lang == "ru"
    head = "🏆 Турнир недели по обороту" if ru else "🏆 Weekly wagering tournament"
    if prizes:
        head += ("\nПризы: " if ru else "\nPrizes: ") + " / ".join(f"{fmt(p)} ⭐" for p in prizes)
        head += ("\nИтоги в понедельник после 00:00 UTC" if ru
                 else "\nResults on Monday after 00:00 UTC")
    else:
        head += "\nПризы пока не назначены" if ru else "\nNo prizes set yet"
    lines = [f"{i}. {html.escape(public_name(r, lang))}: {fmt(r['total'])} ⭐"
             for i, r in enumerate(rows, 1)]
    return head + "\n\n" + ("\n".join(lines) or ("Пока нет ставок" if ru else "No bets yet"))


@dp.message(Command("tour"))
async def cmd_tour(m: Message):
    u = await get_user(m.from_user.id)
    await m.answer(await tour_text(u["lang"]))


async def pay_tournament():
    prizes = await tour_prizes()
    if not prizes:
        return
    start, end = week_start(1), week_start()
    async with pool.acquire() as conn, conn.transaction():
        paid = await conn.fetchval(
            "SELECT value FROM settings WHERE key='tour_week' FOR UPDATE")
        if paid is None or paid >= start.date().isoformat():
            return
        winners = list(zip(await tour_top(start, end, len(prizes)), prizes))
        for r, prize in winners:
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2",
                               prize, r["user_id"])
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'tournament',$2)",
                               r["user_id"], prize)
        await set_setting(conn, "tour_week", start.date().isoformat())
    report = ["🏆 Турнир завершён"]
    for place, (r, prize) in enumerate(winners, 1):
        report.append(f"{place}. {r['user_id']}: +{fmt(prize)} ⭐")
        try:
            await bot.send_message(r["user_id"],
                                   f"🏆 Турнир недели: место {place}, приз {fmt(prize)} ⭐")
        except Exception as e:
            logging.info("tournament notify failed: %s", e)
    await bot.send_message(ADMIN_ID, "\n".join(report) if winners else "🏆 Неделя без участников")


async def tour_loop():
    while True:
        try:
            await pay_tournament()
        except Exception:
            logging.exception("tournament failed")
        await asyncio.sleep(600)


@dp.callback_query(F.data.startswith("st:"))
async def stats_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid) or c.message.chat.type != "private":
        return await c.answer()
    await c.answer()
    if c.data == "st:show":
        now = datetime.now(timezone.utc)
        day, week = now - timedelta(days=1), now - timedelta(days=7)
        r = await pool.fetchrow(
            "SELECT (SELECT count(*) FROM users) AS users, "
            "(SELECT count(*) FROM users WHERE created >= $1) AS new1, "
            "(SELECT count(*) FROM users WHERE created >= $2) AS new7, "
            "(SELECT count(DISTINCT user_id) FROM tx WHERE kind='bet' AND created >= $1) AS act1, "
            "(SELECT count(DISTINCT user_id) FROM tx WHERE kind='bet' AND created >= $2) AS act7, "
            "(SELECT COALESCE(-SUM(amount),0)::bigint FROM tx WHERE kind='bet' AND created >= $1) AS turn1, "
            "(SELECT COALESCE(SUM(balance),0)::bigint FROM users) AS bal, "
            "(SELECT count(*) FROM chats WHERE active) AS chats", day, week)
        return await c.message.answer(
            f"📊 Статистика\n\nИгроков: {r['users']}\n"
            f"Новых за 24 ч / 7 дней: {r['new1']} / {r['new7']}\n"
            f"Играли за 24 ч / 7 дней: {r['act1']} / {r['act7']}\n"
            f"Оборот за 24 ч: {fmt(r['turn1'])} ⭐\n"
            f"Баланс всех игроков: {fmt(r['bal'])} ⭐\nЧатов: {r['chats']}",
            reply_markup=admin_kb())
    AWAIT_NICK.discard(uid)
    CHECK_STATE.pop(uid, None)
    ADMIN_STATE[uid] = "tour"
    await c.message.answer(await tour_text("ru"))
    await c.message.answer("Чтобы задать призы, отправьте суммы за 1, 2 и 3 место, например: 5 3 1\n"
                           "Отключить турнир: 0", parse_mode=None)


def waiting_tour(m: Message) -> bool:
    return (is_admin(m.from_user.id) and ADMIN_STATE.get(m.from_user.id) == "tour"
            and not (m.text or "").startswith("/") and (m.text or "") not in ACTION_BY_TEXT)


@dp.message(F.chat.type == "private", F.text, waiting_tour)
async def tour_input(m: Message):
    parts = m.text.replace(",", ".").split()
    if parts != ["0"] and not (len(parts) == 3 and all(
            re.fullmatch(r"\d{1,4}(\.\d{1,2})?", p) and float(p) > 0 for p in parts)):
        return await m.answer("Отправьте три суммы, например 5 3 1, или 0", parse_mode=None)
    value = "" if parts == ["0"] else " ".join(str(round(float(p) * 100)) for p in parts)
    async with pool.acquire() as conn, conn.transaction():
        was_on = await conn.fetchval("SELECT value FROM settings WHERE key='tour_prizes'")
        await set_setting(conn, "tour_prizes", value)
        if not was_on:               # не платить за неделю, прошедшую до включения
            await set_setting(conn, "tour_week", week_start(1).date().isoformat())
    ADMIN_STATE.pop(m.from_user.id, None)
    await m.answer("✅ Сохранено", reply_markup=admin_kb())


@dp.message(Command("reg"), F.chat.type.in_({"group", "supergroup"}))
async def reg_chat(m: Message):
    """Админ бота добавляет чат в список для голосований."""
    if not is_admin(m.from_user.id):
        return
    await pool.execute(
        "INSERT INTO chats(chat_id, title, owner) VALUES($1,$2,$3) "
        "ON CONFLICT(chat_id) DO UPDATE SET active=TRUE, title=EXCLUDED.title",
        m.chat.id, m.chat.title, m.from_user.id)
    await m.reply("✅ Чат добавлен в список")


@dp.message(Command("chdiag"), F.chat.type == "private")
async def chdiag(m: Message, command: CommandObject):
    """/chdiag @канал — сырые ответы сервера Bot API."""
    if not is_admin(m.from_user.id):
        return
    args = (command.args or "").split()
    if not args:
        return await m.answer("Напишите: /chdiag @канал ID_второго_аккаунта", parse_mode=None)
    ref = args[0]
    other = int(args[1]) if len(args) > 1 and args[1].isdigit() else None

    async def call(method, **params):
        url = bot.session.api.api_url(token=TOKEN, method=method)
        try:
            async with http.post(url, json=params, timeout=aiohttp.ClientTimeout(total=20)) as r:
                return await r.json(content_type=None)
        except Exception as e:
            return {"ok": False, "description": type(e).__name__}

    chat = await call("getChat", chat_id=ref)
    info = chat.get("result") or {}
    lines = [f"getChat({ref}): {info.get('id') if chat.get('ok') else chat.get('description')}"]
    ids = [ref] + ([info["id"]] if info.get("id") else [])
    for cid in ids:
        for who_, uid in (("бот", bot.id), ("вы", m.from_user.id), ("второй", other)):
            if uid is None:
                continue
            r = await call("getChatMember", chat_id=cid, user_id=uid)
            res = r["result"].get("status") if r.get("ok") else r.get("description")
            lines.append(f"getChatMember({cid}, {who_}): {res}")
    saved = await pool.fetch("SELECT chat_id FROM sub_channels")
    lines.append(f"В базе каналов: {len(saved)} {[r['chat_id'] for r in saved]}")
    await m.answer("\n".join(lines)[:1500], parse_mode=None)


@dp.message(Command("addch"), F.chat.type == "private")
async def addch(m: Message, command: CommandObject):
    """/addch @канал — добавить канал без кнопок, с выводом любой ошибки."""
    if not is_admin(m.from_user.id):
        return
    ref = (command.args or "").strip()
    if not ref:
        return await m.answer("Напишите: /addch @канал", parse_mode=None)
    await m.answer("⏳ Проверяю канал…")
    try:
        await subch_input(m.model_copy(update={"text": ref}).as_(bot))
    except Exception as e:
        logging.exception("addch failed")
        await m.answer(f"❌ Ошибка: {type(e).__name__}: {e}"[:3500], parse_mode=None)


@dp.message(F.chat.type == "private", F.text, waiting_admin)
async def admin_input(m: Message):
    uid = m.from_user.id
    mode = ADMIN_STATE[uid]
    if mode.startswith("nftprice:"):
        return await admin_nft_price(m, int(mode.split(":")[1]))
    if mode == "nftq":
        NFT_PICK[uid] = {"q": m.text.strip()}
        text, kb = gifts_screen(uid)
        return await m.answer(text, reply_markup=kb, parse_mode=None)
    if mode == "nftm" and NFT_PICK.get(uid, {}).get("gift"):
        models = [x.strip() for x in m.text.split(",") if x.strip()]
        return await add_picked(m, uid, NFT_PICK[uid]["gift"], models)
    if mode.startswith("rtp:"):
        t = m.text.strip().rstrip("%")
        if not re.fullmatch(r"\d{1,3}", t) or not (int(t) == 0 or 50 <= int(t) <= 100):
            return await m.answer("Отправьте число от 50 до 100, или 0", parse_mode=None)
        await save_rtp(mode[4:], int(t))
        ADMIN_STATE.pop(uid, None)
        return await m.answer("✅ RTP сохранён", reply_markup=rtp_menu())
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


@dp.message(F.chat.type == "private", F.text, waiting_nick)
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
    if cents < MIN_BET_C:
        return await m.answer(T(lang, "bet_min", lo=fmt(MIN_BET_C)))
    if cents > MAX_BET_C:
        return await m.answer(T(lang, "bet_max", hi=fmt(MAX_BET_C)))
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


CHANNELS: list = []            # кэш таблицы sub_channels


async def raw_api(method: str, **params) -> dict:
    """Запрос без разбора aiogram: сервер из BOT_API_URL отдаёт не все обязательные поля."""
    url = bot.session.api.api_url(token=TOKEN, method=method)
    async with http.post(url, json=params, timeout=aiohttp.ClientTimeout(total=20)) as r:
        data = await r.json(content_type=None)
    if not data.get("ok"):
        raise RuntimeError(data.get("description", method + " failed"))
    return data["result"]


async def fetch_chat(ref) -> dict:
    return await raw_api("getChat", chat_id=ref)


async def channel_member(chat_id, url: str, uid: int) -> dict:
    """getChatMember по ID, а если сервер его не принимает, по @username из ссылки."""
    try:
        return await raw_api("getChatMember", chat_id=chat_id, user_id=uid)
    except RuntimeError:
        mt = re.fullmatch(r"https://t\.me/(\w+)/?", url)
        if not mt:
            raise
        return await raw_api("getChatMember", chat_id="@" + mt[1], user_id=uid)


async def load_channels():
    CHANNELS[:] = await pool.fetch("SELECT chat_id, title, url FROM sub_channels ORDER BY title")
    SUB_OK.clear()


async def seed_channels():
    """Один раз переносит канал из REQUIRED_CHANNEL в базу."""
    if REQUIRED_CHANNEL and not await pool.fetchval("SELECT 1 FROM settings WHERE key='sub_seeded'"):
        try:
            chat = await fetch_chat(REQUIRED_CHANNEL)
            url = SUB_URL or (f"https://t.me/{chat['username']}" if chat.get("username") else "")
            url = url or (await bot.create_chat_invite_link(chat["id"])).invite_link
            await pool.execute(
                "INSERT INTO sub_channels(chat_id, title, url) VALUES($1,$2,$3) "
                "ON CONFLICT DO NOTHING", chat["id"], chat.get("title") or str(chat["id"]), url)
            await pool.execute("INSERT INTO settings VALUES('sub_seeded','1') ON CONFLICT DO NOTHING")
        except Exception as e:
            logging.warning("seed channel failed: %s", e)
    await load_channels()


async def missing_channels(uid: int) -> list:
    """Каналы, на которые пользователь ещё не подписан."""
    if time.time() < SUB_OK.get(uid, 0):
        return []
    missing = []
    for ch in list(CHANNELS):
        try:
            mem = await channel_member(ch["chat_id"], ch["url"], uid)
        except Exception as e:
            if any(x in str(e) for x in ("USER_NOT_PARTICIPANT", "PARTICIPANT_ID_INVALID",
                                         "user not found", "member not found")):
                missing.append(ch)
                continue
            # этот сервер отвечает BAD_REQUEST на неподписанного; убеждаемся, что сам бот канал видит
            if "BAD_REQUEST" in str(e):
                try:
                    me = await channel_member(ch["chat_id"], ch["url"], bot.id)
                    if me["status"] == "administrator":
                        missing.append(ch)
                        continue
                except Exception:
                    pass
            # бот потерял админку: не блокируем всех, но пишем в лог
            logging.warning("sub check failed for %s: %s", ch["chat_id"], e)
            continue
        if not (mem["status"] in ("member", "administrator", "creator")
                or (mem["status"] == "restricted" and mem.get("is_member"))):
            missing.append(ch)
    if not missing:
        SUB_OK[uid] = time.time() + 600
    return missing


async def is_subscribed(uid: int) -> bool:
    return not await missing_channels(uid)


async def gate_lang(user) -> str:
    lang = await pool.fetchval("SELECT lang FROM users WHERE id=$1", user.id)
    if lang:
        return lang
    return "ru" if (user.language_code or "ru")[:2] in ("ru", "uk", "be", "kk") else "en"


def gate_kb(lang):
    rows = [[InlineKeyboardButton(text=f"{T(lang, 'sub_btn')}: {c['title'][:30]}", url=c["url"])]
            for c in CHANNELS]
    rows.append([ib(T(lang, "sub_check"), "subcheck")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


class SubGate(BaseMiddleware):
    async def __call__(self, handler, event, data):
        user = event.from_user
        if isinstance(event, Message) and event.successful_payment:
            return await handler(event, data)         # оплата не должна теряться из-за подписки
        if not CHANNELS or user is None or user.is_bot or is_admin(user.id):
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
dp.message.outer_middleware(MiniAppOnly())
dp.callback_query.outer_middleware(MiniAppOnly())


@dp.callback_query(F.data == "subcheck")
async def sub_check(c: CallbackQuery):
    user = c.from_user
    lang = await gate_lang(user)
    if CHANNELS and not is_admin(user.id):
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
    await send_app(c.message.chat.id, u["lang"])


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
                 f"{fmt(r['t'])} ⭐ · 👥 {r['n']}" for i, r in enumerate(rows)]
        text = T(lang, "ctop_title") + "\n\n" + "\n".join(lines)
    else:
        text = T(lang, "ctop_empty")
    await show(ev, text, InlineKeyboardMarkup(inline_keyboard=[
        [ib(T(lang, "back"), "m:earn")]]))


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


async def on_chat_member(ev: ChatMemberUpdated):
    """Работает, если бот — админ чата."""
    if ev.old_chat_member.status in LEFT and ev.new_chat_member.status in JOINED:
        await chat_join(ev.chat, ev.new_chat_member.user)


async def on_new_members(m: Message):
    """Служебное сообщение «вступил в чат» (приходит и без прав админа)."""
    for user in m.new_chat_members:
        await chat_join(m.chat, user)


# ---------- бонус спин (раз в сутки) ----------
SPIN_COOLDOWN = timedelta(hours=24)
# значение 🎰 -> (название, приз в центах)
SPIN_PRIZES = {43: ("🍋🍋🍋", 5000), 22: ("🍇🍇🍇", 10000), 1: ("🅱️🅱️🅱️ BAR", 25000), 64: ("7️⃣7️⃣7️⃣", 50000)}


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


# ---------- лента в мини-приложении ----------
FEED = []          # последние события; после перезапуска копится заново
FEED_MAX = 30


async def feed_add(uid, icon, text, win, delay=0.0):
    """delay: не показывать, пока у игрока не доиграла анимация. Игру не ломает."""
    try:
        r = await pool.fetchrow("SELECT name_mode, nick, full_name FROM users WHERE id=$1", uid)
        FEED.append({"at": time.time() + delay, "icon": icon, "name": public_name(r, "ru"),
                     "text": text, "win": bool(win)})
        del FEED[:-FEED_MAX]
    except Exception:
        logging.exception("feed_add failed")


async def webapp_feed(request: web.Request):
    try:
        uid = webapp_user((await request.json())["initData"])
    except (ValueError, KeyError, TypeError):
        uid = None
    if uid is None:
        return web.json_response({"items": []})
    now = time.time()
    items = sorted((e for e in FEED if e["at"] <= now), key=lambda e: e["at"], reverse=True)
    return web.json_response({"items": items[:20]})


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
    result = f"+{fmt(prize)} ⭐ (×{x:g})" if won else f"−{fmt(stake)} ⭐"
    await feed_add(uid, GAMES[gkey]["emoji"], f"{name}: {result}", won, 4)
    if not LIVE_CHANNEL:
        return
    try:
        r = await pool.fetchrow(
            "SELECT name_mode, nick, full_name FROM users WHERE id=$1", uid)
        who = html.escape(public_name(r, "ru"))
        head = f"{GAMES[gkey]['emoji']} <b>{html.escape(name)}</b>\n👤 {who}\n"
        if won:
            body = f"💵 Ставка: {fmt(stake)} ⭐ → ✅ <b>+{fmt(prize)} ⭐</b> (x{x:g})"
        else:
            body = f"💵 Ставка: {fmt(stake)} ⭐ → ❌ проигрыш"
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
        # лимиты проверяем ДО списания: выигрыш после ставки не урезаем
        if stake > MAX_BET_C:
            return await c.answer(T(lang, "bet_max", hi=fmt(MAX_BET_C)), show_alert=True)
        gross = round(stake * mult(gkey, n, int(idx)))
        if gross - round(gross * COMMISSION) - stake > MAX_WIN_C:
            return await c.answer(T(lang, "win_cap", w=fmt(MAX_WIN_C)), show_alert=True)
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
        sent = await bot.send_message(
            c.message.chat.id,
            who(c.message.chat, c.from_user) + f"{text}\n\n" + T(lang, "header", bet=stake_label(u["bet"], st(uid)["throws"]),
                              bal=fmt(u["balance"])),
            reply_markup=game_kb(uid, lang))
        own(sent, uid)


async def alert(ev, text):
    if isinstance(ev, CallbackQuery):
        await ev.answer(text, show_alert=True)
    else:
        await ev.answer(text)


# ---------- пополнение звёздами (только тестовый сервер) ----------
async def send_stars_invoice(chat_id, uid, stars):
    lang = (await get_user(uid))["lang"]
    title = T(lang, "stars_inv_title")
    await bot.send_invoice(
        chat_id, title=title,
        description=T(lang, "stars_inv_desc", a=fmt(stars * STAR_C)),
        payload=f"stars:{uid}:{stars}", currency="XTR", provider_token="",
        prices=[LabeledPrice(label=title, amount=stars)])


async def stars_menu(ev, uid):
    lang = (await get_user(uid))["lang"]
    btns = [ib(f"{n} ⭐", f"stars:{n}") for n in STAR_PACKS if n <= STAR_MAX]
    rows = [btns[i:i + 3] for i in range(0, len(btns), 3)]
    if url := await nft_dep_url():
        label = "🎁 Пополнить NFT" if lang == "ru" else "🎁 Deposit NFT"
        rows.append([InlineKeyboardButton(text=label, url=url)])
    rows.append([ib(T(lang, "back"), "m:main")])
    await show(ev, T(lang, "stars_title", p=f"{100 / STAR_C:g}", mx=STAR_MAX),
               InlineKeyboardMarkup(inline_keyboard=rows))


@dp.callback_query(F.data == "demo:dep", lambda c: STARS_ON)
async def stars_open(c: CallbackQuery):
    if c.message.chat.type != "private":
        return await c.answer("Откройте личный чат с ботом", show_alert=True)
    await c.answer()
    await stars_menu(c, c.from_user.id)


@dp.callback_query(F.data.startswith("stars:"))
async def stars_pick(c: CallbackQuery):
    n = int(c.data.split(":")[1])
    if not STARS_ON or not 1 <= n <= STAR_MAX:
        return await c.answer()
    await c.answer()
    await send_stars_invoice(c.message.chat.id, c.from_user.id, n)


@dp.message(F.chat.type == "private", lambda m: STARS_ON,
            F.text.regexp(r"(?i)^(пополнить|deposit|stars|звезды|звёзды)(\s|$)"))
async def stars_text(m: Message):
    parts = m.text.split()
    if len(parts) == 1:
        return await stars_menu(m, m.from_user.id)
    n = int(parts[1]) if re.fullmatch(r"[0-9]{1,6}", parts[1]) else 0
    if not 1 <= n <= STAR_MAX:
        lang = (await get_user(m.from_user.id))["lang"]
        return await m.answer(T(lang, "stars_range", mx=STAR_MAX))
    await send_stars_invoice(m.chat.id, m.from_user.id, n)


@dp.pre_checkout_query()
async def stars_pre_checkout(q: PreCheckoutQuery):
    ok = (STARS_ON and q.currency == "XTR" and 1 <= q.total_amount <= STAR_MAX
          and q.invoice_payload == f"stars:{q.from_user.id}:{q.total_amount}")
    await q.answer(ok=ok, error_message=None if ok else "Счёт недействителен, создайте новый")


@dp.message(F.successful_payment)
async def stars_paid(m: Message):
    p = m.successful_payment
    if p.currency != "XTR":
        return
    uid, stars = m.from_user.id, p.total_amount
    cents = stars * STAR_C
    await get_user(uid)
    async with pool.acquire() as conn, conn.transaction():
        # charge_id уникален: повторный апдейт не зачислится дважды
        new = await conn.fetchval(
            "INSERT INTO star_payments(charge_id, user_id, stars, amount) VALUES($1,$2,$3,$4) "
            "ON CONFLICT DO NOTHING RETURNING 1",
            p.telegram_payment_charge_id, uid, stars, cents)
        if not new:
            return
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'deposit',$2)", uid, cents)
    u = await get_user(uid)
    await m.answer(T(u["lang"], "dep_ok", a=fmt(cents), bal=fmt(u["balance"])))


@dp.callback_query(F.data.in_({"demo:dep", "demo:wd"}), lambda c: not (STARS_ON and c.data == "demo:dep"))
async def demo_money(c: CallbackQuery):
    u = await get_user(c.from_user.id)
    await c.answer(T(u["lang"], "demo_alert"), show_alert=True)


@dp.message(F.chat.type == "private",
            F.text.regexp(r"(?i)^(пополнить|deposit|stars|звезды|звёзды|вывести|вывод|withdraw)(\s|$)"))
async def demo_money_text(m: Message):
    u = await get_user(m.from_user.id)
    await m.answer(T(u["lang"], "demo_alert"))


# ---------- служебные команды (админ) ----------
# ---------- модели NFT-подарков (добавляет админ) ----------
MARKETAPP_TOKEN = os.environ.get("MARKETAPP_TOKEN", "")
NFT_SQL = ("CREATE TABLE IF NOT EXISTS nft_models(id SERIAL PRIMARY KEY, gift TEXT NOT NULL, "
           "model TEXT NOT NULL, UNIQUE(gift, model))")


def nft_url(gift: str, model: str, ext: str) -> str:
    return f"https://api.changes.tg/model/{quote(gift, safe='')}/{quote(model, safe='')}.{ext}"


def nft_key(s: str) -> str:
    return re.sub(r"[^a-z0-9]", "", s.lower())


MARKET_COLS = [0, []]            # (время, список коллекций): он общий для всех подарков


async def market_get(path: str):
    if path == "gifts/" and time.time() - MARKET_COLS[0] < 900:
        return MARKET_COLS[1]
    for attempt in range(5):
        async with http.get("https://api.marketapp.org/v1/collections/" + path,
                            headers={"Authorization": MARKETAPP_TOKEN},
                            timeout=aiohttp.ClientTimeout(total=20)) as r:
            if r.status == 429 and attempt < 4:      # слишком часто: ждём и повторяем
                wait = r.headers.get("Retry-After", "")
                await asyncio.sleep(min(int(wait), 30) if wait.isdigit() else 2 ** (attempt + 1))
                continue
            if r.status != 200:
                raise ValueError(f"MarketApp ответил {r.status}")
            data = await r.json()
            if path == "gifts/":
                MARKET_COLS[:] = time.time(), data
            return data


async def market_models(gift: str) -> list:
    """Все модели подарка по данным MarketApp."""
    if not MARKETAPP_TOKEN:
        raise ValueError("не задан MARKETAPP_TOKEN")
    cols = await market_get("gifts/")
    col = find_col(cols, gift)
    if not col:
        raise ValueError("такого подарка на MarketApp нет")
    attrs = (await market_get(col["address"] + "/attributes/"))["attributes"]
    return [v["value"] for a in attrs if a["trait_type"].lower() == "model" for v in a["values"]]


@dp.message(Command("nftadd"), F.chat.type == "private")
async def nft_add(m: Message, command: CommandObject):
    if not is_admin(m.from_user.id):
        return
    gift, _, models = (command.args or "").partition("|")
    gift = gift.strip()
    if not gift:
        return await m.answer("/nftadd Подарок | Модель, Модель\n/nftadd Подарок — список моделей", parse_mode=None)
    models = [x.strip() for x in models.split(",") if x.strip()]
    try:
        if not models:
            found = await market_models(gift)
            text = f"Модели {gift}:\n" + "\n".join(found)
            return await m.answer(text[:4000], parse_mode=None)
        out, added = [], []
        for model in models[:20]:
            async with http.get(nft_url(gift, model, "png"), timeout=aiohttp.ClientTimeout(total=20)) as r:
                if r.status != 200 or not r.content_type.startswith("image/"):
                    out.append(f"❌ {model}: не найдена, проверьте написание")
                    continue
            await pool.execute("INSERT INTO nft_models(gift,model) VALUES($1,$2) ON CONFLICT DO NOTHING",
                               gift, model)
            out.append(f"✅ {gift} | {model}")
            added.append(model)
        await m.answer("\n".join(out), parse_mode=None)
        for model in added:
            r = await pool.fetchrow("SELECT * FROM nft_models WHERE gift=$1 AND model=$2", gift, model)
            await ask_nft_mode(m, r)
    except Exception as e:
        logging.warning("nftadd: %r", e)
        await m.answer(f"❌ {e or type(e).__name__}", parse_mode=None)


# ---------- добавление NFT кнопками ----------
NFT_GIFTS = """Algorithm Cup,Artisan Brick,Astral Shard,B-Day Candle,Berry Box,Big Year,Bling Binky,Bonded Ring,Bow Tie,Bunny Muffin,Candy Cane,Chill Flame,Clover Pin,Cookie Heart,Crystal Ball,Cupid Charm,Desk Calendar,Diamond Ring,Durov’s Cap,Durov’s Glasses,Easter Egg,Electric Skull,Eternal Candle,Eternal Rose,Evil Eye,Faith Amulet,Fine Pen,Flying Broom,Fresh Socks,Gem Signet,Genie Lamp,Ginger Cookie,Hanging Star,Happy Brownie,Heart Locket,Heroic Helmet,Hex Pot,Holiday Drink,Homemade Cake,Hypno Lollipop,Ice Cream,Input Key,Instant Ramen,Intelligence Cup,Ion Gem,Ionic Dryer,Jack-in-the-Box,Jelly Bunny,Jester Hat,Jingle Bells,Jolly Chimp,Joyful Bundle,Khabib’s Papakha,Kissed Frog,Liberty Figure,Light Sword,Lol Pop,Loot Bag,Love Candle,Love Potion,Low Rider,Lucky Locket,Lunar Snake,Lush Bouquet,Mad Pumpkin,Magic Potion,Mighty Arm,Mini Oscar,Mirage Lamp,Money Pot,Mood Pack,Moon Pendant,Mousse Cake,Myth Mask,Nail Bracelet,Neko Helmet,Party Sparkler,Perfume Bottle,Pet Snake,Plush Pepe,Pool Float,Precious Peach,Pretty Posy,Rare Bird,Record Player,Resistance Dog,Restless Jar,Sakura Flower,Santa Hat,Scared Cat,Sharp Tongue,Signet Ring,Skull Flower,Sky Stilettos,Sleigh Bell,Snake Box,Snoop Cigar,Snoop Dogg,Snow Globe,Snow Mittens,Spiced Wine,Spring Basket,Spy Agaric,Star Notepad,Stellar Rocket,Surge Board,Swag Bag,Swiss Watch,Tama Gadget,Timeless Book,Top Hat,Toy Bear,Trapped Heart,UFC Strike,Valentine Box,Vice Cream,Victory Medal,Vintage Cigar,Voodoo Doll,Westside Sign,Whip Cupcake,Winter Wreath,Witch Hat,Xmas Stocking""".split(",")
NFT_PICK = {}            # админ -> {"q": поиск, "gift": подарок, "models": [...], "sel": выбранные}


def find_col(cols: list, gift: str):
    """Коллекция MarketApp по названию подарка (там они во множественном числе)."""
    k = nft_key(gift)
    forms = {k, k + "s", k + "es", k[:-1] + "ies", k.replace("jackin", "jacksin")}
    return next((c for c in cols if nft_key(c["name"]) in forms), None)


def nft_rows(items: list, page: int, button, nav: str):
    """Страница кнопок в две колонки с листанием."""
    pages = max(1, (len(items) + 15) // 16)
    page = max(0, min(page, pages - 1))
    btns = [button(i, x) for i, x in items[page * 16:page * 16 + 16]]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    if pages > 1:
        rows.append([ib("◀️", f"{nav}:{(page - 1) % pages}"), ib(f"{page + 1}/{pages}", "noop"),
                     ib("▶️", f"{nav}:{(page + 1) % pages}")])
    return rows


def gifts_screen(uid: int, page: int = 0):
    q = nft_key(NFT_PICK.get(uid, {}).get("q", ""))
    items = [(i, n) for i, n in enumerate(NFT_GIFTS) if q in nft_key(n)]
    rows = nft_rows(items, page, lambda i, n: ib(n, f"na:s:{i}"), "na:g")
    if q:
        rows.append([ib("✖️ Сбросить поиск", "na:new")])
    text = "Выберите подарок или напишите часть названия для поиска." if items else "Ничего не найдено, напишите иначе."
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


def models_screen(uid: int, page: int = 0):
    p = NFT_PICK[uid]
    p["page"] = page
    rows = nft_rows(list(enumerate(p["models"])), page,
                    lambda i, n: ib(("✅ " if i in p["sel"] else "") + n, f"na:t:{i}"), "na:p")
    if p["sel"]:
        rows.append([ib(f"📤 Добавить с выводом ({len(p['sel'])})", "na:ok:1")])
        rows.append([ib(f"🚫 Добавить только на продажу ({len(p['sel'])})", "na:ok:0")])
    rows.append([ib("⬅️ К подаркам", "na:new")])
    return f"{p['gift']}\n\nОтметьте модели, затем выберите вариант.", InlineKeyboardMarkup(inline_keyboard=rows)


async def add_nft_model(gift: str, model: str) -> bool:
    """Проверяет, что модель существует, и сохраняет её."""
    async with http.get(nft_url(gift, model, "png"), timeout=aiohttp.ClientTimeout(total=20)) as r:
        if r.status != 200 or not r.content_type.startswith("image/"):
            return False
    await pool.execute("INSERT INTO nft_models(gift,model) VALUES($1,$2) ON CONFLICT DO NOTHING", gift, model)
    return True


async def choose_gift(m: Message, uid: int, gift: str):
    p = NFT_PICK[uid] = {"gift": gift, "models": [], "sel": set()}
    try:
        p["models"] = await market_models(gift)
    except Exception as e:
        logging.warning("nft models: %r", e)
    if p["models"]:
        ADMIN_STATE.pop(uid, None)
        text, kb = models_screen(uid)
        return await m.answer(text, reply_markup=kb, parse_mode=None)
    ADMIN_STATE[uid] = "nftm"          # MarketApp недоступен: названия моделей вводятся текстом
    await m.answer(f"{gift}\n\nСписок моделей не загрузился. Напишите названия через запятую.", parse_mode=None)


async def add_picked(m: Message, uid: int, gift: str, models: list):
    """Добавляет модели по названиям и спрашивает вариант для каждой."""
    for model in models[:20]:
        try:
            ok = await add_nft_model(gift, model)
        except Exception as e:
            logging.warning("nft add: %r", e)
            ok = False
        if not ok:
            await m.answer(f"❌ {model}: не найдена, проверьте написание", parse_mode=None)
            continue
        await ask_nft_mode(m, await pool.fetchrow("SELECT * FROM nft_models WHERE gift=$1 AND model=$2", gift, model))


@dp.callback_query(F.data.startswith("na:"))
async def nft_add_nav(c: CallbackQuery):
    uid = c.from_user.id
    if not is_admin(uid):
        return await c.answer()
    AWAIT_NICK.discard(uid)
    CHECK_STATE.pop(uid, None)
    _, act, *arg = c.data.split(":")
    n = int(arg[0]) if arg else 0
    await c.answer()
    if act in ("open", "new"):
        NFT_PICK.pop(uid, None)
        ADMIN_STATE[uid] = "nftq"
        text, kb = gifts_screen(uid)
        if act == "open":
            return await c.message.answer(text, reply_markup=kb, parse_mode=None)
        return await c.message.edit_text(text, reply_markup=kb, parse_mode=None)
    if act == "g":
        ADMIN_STATE[uid] = "nftq"
        text, kb = gifts_screen(uid, n)
        return await c.message.edit_text(text, reply_markup=kb, parse_mode=None)
    if act == "s":
        return await choose_gift(c.message, uid, NFT_GIFTS[n])
    p = NFT_PICK.get(uid)
    if not p or not p.get("models"):
        return await c.message.answer("Список устарел, откройте /admin → «➕ Добавить NFT»", parse_mode=None)
    if act == "p":
        text, kb = models_screen(uid, n)
    elif act == "t":
        if n not in p["sel"] and len(p["sel"]) >= 20:
            return await c.message.answer("За один раз можно добавить не больше 20 моделей")
        p["sel"] ^= {n}
        text, kb = models_screen(uid, p["page"])
    elif act == "ok" and p["sel"]:
        sel, p["sel"] = sorted(p["sel"]), set()      # защита от двойного нажатия
        out = []
        for i in sel:
            gift, model = p["gift"], p["models"][i]
            try:
                if not await add_nft_model(gift, model):
                    out.append(f"❌ {model}: нет картинки, не добавлена")
                    continue
                await set_nft_mode(gift, model, n == 1)
                out.append(f"✅ {model}: {nft_mode_text(gift, model)}")
            except Exception as e:
                logging.warning("nft add: %r", e)
                out.append(f"❌ {model}: ошибка, попробуйте ещё раз")
        await c.message.answer(p["gift"] + "\n" + "\n".join(out), parse_mode=None)
        text, kb = models_screen(uid, p["page"])
    else:
        return
    await c.message.edit_text(text, reply_markup=kb, parse_mode=None)


# ---------- все подарки разом и переключатели вывода ----------
BULK = asyncio.Lock()


async def bulk_add(m: Message):
    """Ставит каждому подарку самую дешёвую (флорную) модель, только на продажу."""
    async with BULK:
        have = defaultdict(list)
        for r in await pool.fetch("SELECT gift,model FROM nft_models"):
            have[r["gift"]].append(r["model"])
        added, removed, visible, failed = 0, 0, 0, []
        for gift in NFT_GIFTS:
            try:
                floors = await nft_prices(gift)
                old = have.get(gift, [])
                priced = sorted((x for x in await market_models(gift) if floors.get(nft_key(x))),
                                key=lambda x: floors[nft_key(x)])
                for model in priced[:3]:                    # следующие по цене, если нет картинки
                    if model not in old:
                        await set_nft_mode(gift, model, False)   # запрет ставится до появления модели
                        if not await add_nft_model(gift, model):
                            continue
                        added += 1
                    visible += 1
                    for x in old:           # дорогие убираем; с выводом и с ручной ценой не трогаем
                        if x != model and (gift, x) in NFT_NOWD and (gift, x) not in NFT_PRICES:
                            await pool.execute("DELETE FROM nft_models WHERE gift=$1 AND model=$2", gift, x)
                            removed += 1
                    break
                else:
                    failed.append(gift)
            except Exception as e:
                logging.warning("nftall %s: %r", gift, e)
                failed.append(gift)
            await asyncio.sleep(1)                          # не заваливаем MarketApp запросами
        text = f"✅ Видно в апгрейде: {visible} из {len(NFT_GIFTS)}. Добавлено флорных: {added} (только на продажу), убрано дорогих: {removed}."
        if failed:
            text += f"\n❌ Без цены ({len(failed)}): {', '.join(failed)}\nПовторите /nftall позже."
        await m.answer(text[:4000], parse_mode=None, reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[ib("📋 Настроить вывод", "nl:p:0")]]))


@dp.message(Command("nftall"), F.chat.type == "private")
async def nft_all(m: Message):
    if not is_admin(m.from_user.id):
        return
    if not MARKETAPP_TOKEN:
        return await m.answer("Нужен MARKETAPP_TOKEN: без него не получить список моделей.")
    if BULK.locked():
        return await m.answer("Уже добавляю, подождите.")
    await m.answer("Добавляю, это несколько минут. Напишу, когда закончу.")
    auto_start(bulk_add(m))


async def modes_kb(page: int):
    rows = await pool.fetch("SELECT id,gift,model FROM nft_models ORDER BY gift,model")
    pages = max(1, (len(rows) + 7) // 8)
    page %= pages
    kb = [[ib(f"{'🚫' if (r['gift'], r['model']) in NFT_NOWD else '📤'} {r['gift']} · {r['model']}"[:60],
              f"nl:t:{r['id']}:{page}")] for r in rows[page * 8:page * 8 + 8]]
    kb.append([ib("◀️", f"nl:p:{page - 1}"), ib(f"{page + 1}/{pages}", "noop"), ib("▶️", f"nl:p:{page + 1}")])
    return InlineKeyboardMarkup(inline_keyboard=kb)


@dp.callback_query(F.data.startswith("nl:"))
async def nft_modes_nav(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    _, act, *a = c.data.split(":")
    if act == "t":
        r = await pool.fetchrow("SELECT * FROM nft_models WHERE id=$1", int(a[0]))
        if r:
            await set_nft_mode(r["gift"], r["model"], (r["gift"], r["model"]) in NFT_NOWD)
    await c.answer()
    kb = await modes_kb(int(a[-1]))
    text = "Нажмите на модель, чтобы переключить.\n📤 можно вывести, 🚫 только продажа"
    if act == "open":
        return await c.message.answer(text, reply_markup=kb)
    await c.message.edit_text(text, reply_markup=kb)


async def floors_warmer():
    """Обновляет цены в фоне, чтобы апгрейд не ждал сотню запросов."""
    while True:
        try:
            for r in await pool.fetch("SELECT DISTINCT gift FROM nft_models"):
                await nft_prices(r["gift"], force=True)
                await asyncio.sleep(1)
        except Exception as e:
            logging.warning("warmer: %r", e)
        await asyncio.sleep(300)


def nft_mode_text(gift: str, model: str) -> str:
    return "🚫 только продажа" if (gift, model) in NFT_NOWD else "📤 можно вывести"


async def set_nft_mode(gift: str, model: str, can_withdraw: bool):
    if can_withdraw:
        await pool.execute("DELETE FROM nft_nowd WHERE gift=$1 AND model=$2", gift, model)
    else:
        await pool.execute("INSERT INTO nft_nowd(gift,model) VALUES($1,$2) ON CONFLICT DO NOTHING", gift, model)
    await load_nft_prices()


async def ask_nft_mode(m: Message, r):
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        ib("📤 Можно вывести", f"nftw:{r['id']}:1"), ib("🚫 Только продать", f"nftw:{r['id']}:0")]])
    await m.answer(f"{r['gift']} | {r['model']}\nСейчас: {nft_mode_text(r['gift'], r['model'])}\nВыберите вариант:",
                   reply_markup=kb, parse_mode=None)


@dp.callback_query(F.data.startswith("nftw:"))
async def nft_mode_set(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    _, item_id, can = c.data.split(":")
    r = await pool.fetchrow("SELECT * FROM nft_models WHERE id=$1", int(item_id))
    if not r:
        return await c.answer("Модель не найдена", show_alert=True)
    # отдельная таблица: запрет остаётся у выигранных предметов даже после /nftdel
    await set_nft_mode(r["gift"], r["model"], can == "1")
    await c.answer("Сохранено")
    await c.message.edit_text(f"{r['gift']} | {r['model']}: {nft_mode_text(r['gift'], r['model'])}\n"
                              f"Изменить: /nftmode {r['id']}", parse_mode=None)


@dp.message(Command("nftmode"), F.chat.type == "private")
async def nft_mode(m: Message, command: CommandObject):
    if not is_admin(m.from_user.id):
        return
    num = (command.args or "").strip()
    r = None
    if num.isdigit() and len(num) < 10:
        r = await pool.fetchrow("SELECT * FROM nft_models WHERE id=$1", int(num))
    if not r:
        return await m.answer("Формат: /nftmode ID. ID смотрите в /nftlist", parse_mode=None)
    await ask_nft_mode(m, r)


@dp.message(Command("nftdel"), F.chat.type == "private")
async def nft_del(m: Message, command: CommandObject):
    if not is_admin(m.from_user.id):
        return
    num = (command.args or "").strip()
    res = "0"
    if num.isdigit() and len(num) < 10:
        res = await pool.execute("DELETE FROM nft_models WHERE id=$1", int(num))
        await load_nft_prices()
    await m.answer("Удалено" if res.endswith("1") else "Не найдено. Список: /nftlist")


@dp.message(Command("nftlist"), F.chat.type == "private")
async def nft_list(m: Message):
    if not is_admin(m.from_user.id):
        return
    rows = await pool.fetch("SELECT id,gift,model FROM nft_models ORDER BY gift,model LIMIT 60")
    await m.answer(("\n".join(f"{r['gift']} | {r['model']} ({nft_mode_text(r['gift'], r['model'])}): "
                             f"/nftmode {r['id']} · /nftdel {r['id']}" for r in rows) or "Пусто")[:4000],
                   parse_mode=None)


async def webapp_nft(request: web.Request):
    rows = await pool.fetch("SELECT gift,model FROM nft_models ORDER BY gift,model")
    return web.json_response([{"name": r["gift"], "model": r["model"],
                               "img": nft_url(r["gift"], r["model"], "png"),
                               "anim": nft_url(r["gift"], r["model"], "json")} for r in rows])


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
    "ru": [BotCommand(command="start", description="Открыть приложение")],
    "en": [BotCommand(command="start", description="Open the app")],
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


# ---------- мини-апп ----------
WEBAPP_WHY = ""                  # причина последнего отказа, показывается в мини-аппе


def webapp_user(init_data: str):
    """ID из initData, если подпись сделана нашим токеном и данным меньше суток."""
    global WEBAPP_WHY

    def fail(why):
        global WEBAPP_WHY
        WEBAPP_WHY = why
        logging.warning("miniapp: %s", why)

    if not init_data:
        return fail("нет данных входа")
    try:
        data = dict(parse_qsl(init_data, strict_parsing=True))
        sign = data.pop("hash")
        # форк может подписывать не так, как Telegram; любой вариант требует токен бота
        raw = dict(p.split("=", 1) for p in init_data.split("&"))
        raw.pop("hash", None)
        token = TOKEN.encode()
        keys = (hmac.new(b"WebAppData", token, hashlib.sha256).digest(),
                hmac.new(token, b"WebAppData", hashlib.sha256).digest(),
                hashlib.sha256(token).digest())
        for fields in (data, raw, {k: v for k, v in data.items() if k != "signature"}):
            check = "\n".join(f"{k}={v}" for k, v in sorted(fields.items())).encode()
            if any(hmac.compare_digest(hmac.new(k, check, hashlib.sha256).hexdigest(), sign)
                   for k in keys):
                break
        else:
            return fail("подпись не совпала")
        if time.time() - int(data["auth_date"]) > 86400:
            return fail("данные старше суток")
        return int(json.loads(data["user"])["id"])
    except (ValueError, KeyError, TypeError) as e:
        return fail(f"неверный формат: {type(e).__name__}")


# ---------- честная игра, мины и ракета ----------
FAIR_SQL = """
CREATE TABLE IF NOT EXISTS fair(uid BIGINT PRIMARY KEY, seed TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS mines(uid BIGINT PRIMARY KEY, bet BIGINT NOT NULL, cnt INT NOT NULL,
    seed TEXT NOT NULL, client TEXT NOT NULL, opened INT[] NOT NULL DEFAULT '{}');
CREATE TABLE IF NOT EXISTS rocket(uid BIGINT PRIMARY KEY, bet BIGINT NOT NULL, seed TEXT NOT NULL,
    client TEXT NOT NULL, t0 DOUBLE PRECISION NOT NULL);
CREATE TABLE IF NOT EXISTS rocket_round(id SERIAL PRIMARY KEY, seed TEXT NOT NULL, t0 DOUBLE PRECISION NOT NULL,
    ended DOUBLE PRECISION);
CREATE TABLE IF NOT EXISTS rocket_bet(id SERIAL PRIMARY KEY, round INT NOT NULL, uid BIGINT NOT NULL,
    bet BIGINT NOT NULL, name TEXT NOT NULL, word TEXT NOT NULL, x DOUBLE PRECISION, win BIGINT, UNIQUE(round, uid));
CREATE TABLE IF NOT EXISTS inv(id SERIAL PRIMARY KEY, uid BIGINT NOT NULL, gift TEXT NOT NULL, model TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS arena(uid BIGINT PRIMARY KEY, bet BIGINT NOT NULL, seed TEXT NOT NULL,
    client TEXT NOT NULL, res TEXT);
CREATE TABLE IF NOT EXISTS arena_round(id SERIAL PRIMARY KEY, seed TEXT NOT NULL, ends DOUBLE PRECISION, res TEXT);
CREATE TABLE IF NOT EXISTS arena_bet(id SERIAL PRIMARY KEY, round INT NOT NULL, uid BIGINT NOT NULL,
    bet BIGINT NOT NULL, name TEXT NOT NULL, word TEXT NOT NULL, UNIQUE(round, uid));
"""


def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def fair_hex(seed: str, client: str, i) -> str:
    return hmac.new(seed.encode(), f"{client}:{i}".encode(), hashlib.sha256).hexdigest()


async def fair_seed(uid) -> str:
    """Секрет следующего раунда: игроку заранее виден только его sha256."""
    await pool.execute("INSERT INTO fair(uid,seed) VALUES($1,$2) ON CONFLICT DO NOTHING",
                       uid, secrets.token_hex(32))
    return await pool.fetchval("SELECT seed FROM fair WHERE uid=$1", uid)


async def fair_take(uid) -> str:
    seed = await fair_seed(uid)
    await pool.execute("UPDATE fair SET seed=$1 WHERE uid=$2", secrets.token_hex(32), uid)
    return seed


ROCKET_K = 0.15   # скорость роста: x2 примерно через 4.6 с


def mine_cells(seed, client, cnt):
    return sorted(range(25), key=lambda i: fair_hex(seed, client, i))[:cnt]


def mine_mult(cnt, k, rtp=None):
    x = rtp or RTP_DEFAULT
    for i in range(k):
        x *= (25 - i) / (25 - cnt - i)
    return math.floor(min(x, MAX_MULT) * 100) / 100


# ---------- апгрейд и арена ----------
TON_STARS = float(os.environ.get("TON_STARS", "0"))   # сколько ⭐ стоит 1 TON
ARENA_FEE = 0.15
FLOORS = {}                                           # подарок -> (время, {модель: цена в центах ⭐})
FLOORS_OK = {}                                        # подарок -> время последней удачной загрузки
MARKET_IMG = {}                                       # (подарок, модель) -> картинка из ответа MarketApp


def market_image(value: dict):
    """Ссылка на картинку модели, если MarketApp её прислал."""
    return next((x for k, x in value.items() if isinstance(x, str) and x.startswith("https://")
                 and (re.search(r"image|img|photo|preview|thumb", k, re.I)
                      or re.search(r"\.(png|webp|jpe?g)$", x.split("?")[0], re.I))), None)


async def nft_prices(gift: str, force: bool = False) -> dict:
    t, data = FLOORS.get(gift, (0, {}))
    if not force and time.time() - t < 900:
        return data
    try:
        cols = await market_get("gifts/")
        col = find_col(cols, gift)
        attrs = (await market_get(col["address"] + "/attributes/"))["attributes"]
        for a in attrs:
            if a["trait_type"].lower() == "model":
                for v in a["values"]:
                    if url := market_image(v):
                        MARKET_IMG[nft_key(gift), nft_key(v["value"])] = url
        data = {nft_key(v["value"]): int(int(v["floor"]) / 1e9 * TON_STARS * 100)
                for a in attrs if a["trait_type"].lower() == "model"
                for v in a["values"] if v.get("floor")}
    except Exception as e:
        logging.warning("цены %s: %r", gift, e)
        # сбой не стирает цены моложе часа; повтор через минуту
        FLOORS[gift] = (time.time() - 840, data if time.time() - FLOORS_OK.get(gift, 0) < 3600 else {})
        return FLOORS[gift][1]
    FLOORS_OK[gift] = time.time()
    FLOORS[gift] = (time.time(), data)
    return data


GIFTS = {}   # id -> {"cents": цена, "emoji": ...}: обычные подарки Telegram


async def fetch_gifts():
    """Список и стикеры подарков берём у официального Bot API: форк может их не знать."""
    token = os.environ.get("ANIM_BOT_TOKEN") or TOKEN
    api = f"https://api.telegram.org/bot{token}/"
    ANIM_DIR.mkdir(exist_ok=True)
    while True:
        try:
            async with http.get(api + "getAvailableGifts") as r:
                gifts = (await r.json())["result"]["gifts"]
            for g in gifts:
                path = ANIM_DIR / f"g_{g['id']}.tgs"
                if not path.exists():
                    async with http.get(api + "getFile", params={"file_id": g["sticker"]["file_id"]}) as r:
                        file_path = (await r.json())["result"]["file_path"]
                    async with http.get(f"https://api.telegram.org/file/bot{token}/{file_path}") as r:
                        r.raise_for_status()
                        path.write_bytes(await r.read())
                GIFTS[str(g["id"])] = {"cents": g["star_count"] * 100, "emoji": g["sticker"].get("emoji", "🎁")}
        except Exception as e:
            # текст ошибки не пишем: в адресе запроса есть токен
            logging.warning("подарки не загружены: %s", type(e).__name__)
        await asyncio.sleep(3600 if GIFTS else 60)


def gift_card(gid, cents, item=None) -> dict:
    emoji = GIFTS.get(gid, {}).get("emoji", "🎁")
    return {"id": item, "gift": gid, "name": f"Подарок {emoji}", "model": "", "emoji": emoji,
            "cents": cents, "price": fmt(cents), "anim": "g_" + gid}


async def do_gift(uid, act, body):
    if act == "gift_buy":
        gid = str(body.get("gift"))
        if gid not in GIFTS:
            return "Подарок недоступен"
        cents = GIFTS[gid]["cents"]
        # без try_take: покупка и продажа не должны крутить оборот и рейкбек
        async with pool.acquire() as conn, conn.transaction():
            r = await conn.execute("UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1", cents, uid)
            if r != "UPDATE 1":
                return "Не хватает баланса"
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'gift',$2)", uid, -cents)
            await conn.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,'__gift',$2,$3)", uid, gid, cents)
    else:
        item = body.get("item")
        if type(item) is not int or not 0 < item < 2 ** 31:
            return "Неверный запрос"
        cents = await pool.fetchval("DELETE FROM inv WHERE id=$1 AND uid=$2 AND gift='__gift' RETURNING price", item, uid)
        if not cents:
            return "Предмет не найден"
        await add_balance(uid, cents, "gift")


NFT_SELL_RATE = float(os.environ.get("NFT_SELL_RATE", "1"))   # доля от floor при продаже NFT (0.9 = 90%)


async def do_nft_sell(uid, body, out):
    item = body.get("item")
    if type(item) is not int or not 0 < item < 2 ** 31:
        return "Неверный запрос"
    own = await pool.fetchrow("SELECT * FROM inv WHERE id=$1 AND uid=$2 AND gift<>'__gift'", item, uid)
    if not own:
        return "Предмет не найден"
    cents = int((await nft_card(own))["cents"] * NFT_SELL_RATE)
    if cents <= 0:
        return "Нет цены на MarketApp, попробуйте позже"
    # предмет списывается и звёзды начисляются вместе; повторное нажатие не заплатит дважды
    async with pool.acquire() as conn, conn.transaction():
        if not await conn.fetchval("DELETE FROM inv WHERE id=$1 AND uid=$2 RETURNING id", item, uid):
            return "Предмет не найден"
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", cents, uid)
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'gift',$2)", uid, cents)
    out["note"] = f"Продано за {fmt(cents)} ⭐"


def wdi_card(r):
    what = f"Подарок {GIFTS.get(r['model'], {}).get('emoji', '🎁')} (id {r['model']})" if r["gift"] == "__gift" else f"{r['gift']} {r['model']}"
    return (f"🎁 Вывод предмета #{r['id']}\n"
            f"Игрок: <a href=\"tg://user?id={r['uid']}\">{r['uid']}</a>\n"
            f"Предмет: {html.escape(what)}")


def wdi_kb(wid):
    rows = [[ib("✅ Передал", f"wdi:paid:{wid}"), ib("❌ Отклонить", f"wdi:rejected:{wid}")]]
    if AUTO_WD:
        rows.append([ib("🔁 Повторить выдачу", f"wdi:retry:{wid}")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def do_item_wd(uid, body, out):
    item = body.get("item")
    if type(item) is not int or not 0 < item < 2 ** 31:
        return "Неверный запрос"
    # предмет уходит из инвентаря и заявка создаётся в одной транзакции
    own = await pool.fetchrow("SELECT gift,model FROM inv WHERE id=$1 AND uid=$2", item, uid)
    if own and (own["gift"], own["model"]) in NFT_NOWD:
        return "Этот NFT нельзя вывести, только продать"
    async with pool.acquire() as conn, conn.transaction():
        own = await conn.fetchrow("SELECT * FROM inv WHERE id=$1 AND uid=$2 FOR UPDATE", item, uid)
        if not own:
            return "Предмет не найден"
        fee = 0 if own["gift"] == "__gift" else NFT_WD_FEE      # обычные подарки выводятся бесплатно
        if fee:
            if not await conn.fetchval(
                    "UPDATE users SET balance = balance - $1 WHERE id=$2 AND balance >= $1 RETURNING 1",
                    fee, uid):
                return f"Для вывода NFT нужно {fee // 100} ⭐ на балансе"
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'take',$2)", uid, -fee)
        await conn.execute("DELETE FROM inv WHERE id=$1", item)
        r = await conn.fetchrow(
            "INSERT INTO item_wd(uid,gift,model,price,fee) VALUES($1,$2,$3,$4,$5) RETURNING *",
            uid, own["gift"], own["model"], own["price"], fee)
    auto_start(auto_deliver("item_wd", r, send_item, wdi_card(r), wdi_kb(r["id"]), uid))
    out["note"] = f"Заявка #{r['id']} на вывод отправлена"


@dp.callback_query(F.data.startswith("wdi:"))
async def wdi_decide(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer()
    _, status, wid = c.data.split(":")
    if status == "retry":
        # только pending: при check подарок мог уже уйти, повтор отдал бы второй
        r = await pool.fetchrow("SELECT * FROM item_wd WHERE id=$1 AND status='pending'", int(wid))
        if not r:
            return await c.answer("Повторить нельзя: заявка обработана или требует проверки", show_alert=True)
        await c.answer("Пробую ещё раз")
        await c.message.edit_reply_markup(reply_markup=None)
        return auto_start(auto_deliver("item_wd", r, send_item, wdi_card(r), wdi_kb(r["id"]), r["uid"]))
    if status not in ("paid", "rejected"):
        return await c.answer()
    async with pool.acquire() as conn, conn.transaction():
        r = await conn.fetchrow(
            "UPDATE item_wd SET status=$1 WHERE id=$2 AND status IN ('pending','check') RETURNING *", status, int(wid))
        if r and status == "rejected":
            await refund_wd_fee(conn, r)
            await conn.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,$2,$3,$4)",
                               r["uid"], r["gift"], r["model"], r["price"])
    if not r:
        return await c.answer("Заявка уже обработана", show_alert=True)
    await c.answer("Готово")
    await c.message.edit_reply_markup(reply_markup=None)
    try:
        await bot.send_message(r["uid"], f"✅ Предмет по заявке #{r['id']} передан" if status == "paid"
                               else f"❌ Заявка #{r['id']} отклонена, предмет вернулся в инвентарь")
    except Exception:
        logging.exception("не удалось уведомить игрока, вывод предмета #%s", r["id"])


async def nft_card(r, cached: bool = False) -> dict:
    if r["gift"] == "__gift":
        return gift_card(r["model"], r["price"], r["id"])
    # cached: только уже загруженные цены, без запросов (для длинного списка целей)
    floors = FLOORS.get(r["gift"], (0, {}))[1] if cached else await nft_prices(r["gift"])
    price = NFT_PRICES.get((r["gift"], r["model"])) or floors.get(nft_key(r["model"]), 0)
    return {"id": r["id"], "name": r["gift"], "model": r["model"], "cents": price,
            "nowd": (r["gift"], r["model"]) in NFT_NOWD,
            "price": fmt(price) if price else None,
            "sell": fmt(int(price * NFT_SELL_RATE)) if int(price * NFT_SELL_RATE) > 0 else None, "img": MARKET_IMG.get((nft_key(r["gift"]), nft_key(r["model"])))
            or nft_url(r["gift"], r["model"], "png"), "img2": nft_url(r["gift"], r["model"], "png")}


async def do_upgrade(uid, u, body, client, out):
    target = str(body["target"])
    if target.startswith("g"):                 # обычный подарок Telegram: "g<id>"
        gid = target[1:]
        if gid not in GIFTS:
            return "Подарок недоступен"
        won = ("__gift", gid, GIFTS[gid]["cents"])
        price, k, name = won[2], rtp_frac("upgrade"), gift_card(gid, won[2])["name"]
    else:                                      # NFT-модель
        t = await pool.fetchrow("SELECT * FROM nft_models WHERE id=$1", int(target))
        if not t:
            return "Предмет не найден"
        won = (t["gift"], t["model"], None)
        price, k, name = (await nft_card(t))["cents"], (rtp_frac("upgrade") if rtp_pct("upgrade") else 1), f"{t['gift']} {t['model']}"
    item = body.get("item")
    own = await pool.fetchrow("SELECT * FROM inv WHERE id=$1 AND uid=$2", int(item), uid) if item else None
    if item and not own:
        return "Предмет не найден"
    value = (await nft_card(own))["cents"] if own else u["bet"]
    if not price or not value:
        return "Нет цены на MarketApp"
    if value / price > 0.8:
        return "Шанс выше 80%: выберите цель дороже"
    chance = min(value / price * k * UP_BOOST / 100, 0.95)
    test = UP_TEST and is_admin(uid)      # только админ; в ленту ставок такие апгрейды не идут
    if test:
        chance = 1.0
    if own:
        if not await pool.fetchval("DELETE FROM inv WHERE id=$1 AND uid=$2 RETURNING id", own["id"], uid):
            return "Предмет не найден"
    elif not await try_take(uid, value):
        return "Не хватает баланса"
    seed = await fair_take(uid)
    roll = int(fair_hex(seed, client, 0)[:13], 16) / 2 ** 52
    if roll < chance:
        await pool.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,$2,$3,$4)", uid, *won)
        if not own:     # ставили звёзды: выигранный подарок уменьшает проигрыш для кешбэка
            await pool.execute("INSERT INTO cb_item(user_id, amount) VALUES($1,$2)", uid, price)
    source = (await nft_card(own)) if own else None
    source = f"{source['name']} {source['model']}".strip() if source else f"{fmt(value)} ⭐"
    if not test:
        await feed_add(uid, "⬆️", f"{source} → {name} ({chance * 100:.1f}%): "
                   + ("получил" if roll < chance else "не вышло"), roll < chance, 4)
    out["up"] = {"win": roll < chance, "roll": roll, "chance": chance, "name": name}
    out["fair"] = {"kind": "upgrade", "seed": seed, "hash": sha(seed), "client": client, "chance": chance}


ARENA_LOCK = asyncio.Lock()
ARENA_WAIT = 20   # секунд на вход после второго игрока


async def arena_current():
    return await pool.fetchrow("SELECT * FROM arena_round WHERE res IS NULL ORDER BY id LIMIT 1")


async def arena_bets(rid):
    return await pool.fetch("SELECT * FROM arena_bet WHERE round=$1 ORDER BY id", rid)


async def arena_resolve():
    """Вызывать под ARENA_LOCK. Половины заменены полосами: ширина = доля ставки в банке."""
    r = await arena_current()
    if not r or not r["ends"] or time.time() < r["ends"]:
        return
    bets = await arena_bets(r["id"])
    words = "|".join(b["word"] for b in bets)
    h = fair_hex(r["seed"], words, 0)
    x, y = int(h[:8], 16) / 2 ** 32, int(h[8:16], 16) / 2 ** 32
    pot = sum(b["bet"] for b in bets)
    edge, win = 0, len(bets) - 1
    for i, b in enumerate(bets):
        edge += b["bet"]
        if x * pot < edge:
            win = i
            break
    prize = int(pot * (1 - ARENA_FEE))
    # поставленные подарки идут победителю, пока помещаются в приз (от дорогих к дешёвым); остаток звёздами
    gifts, stars = [], prize
    for b in sorted((b for b in bets if b["gift"]), key=lambda b: -b["bet"]):
        if b["bet"] <= stars:
            gifts.append(b)
            stars -= b["bet"]
    res = {"x": x, "y": y, "win": win, "prize": fmt(prize), "stars": fmt(stars) if stars else None,
           "gifts": [GIFTS.get(b["gift"], {}).get("emoji", "🎁") for b in gifts],
           "fair": {"kind": "arena", "seed": r["seed"], "hash": sha(r["seed"]), "client": words,
                    "bets": [b["bet"] for b in bets], "win": win}}
    async with pool.acquire() as conn, conn.transaction():   # итог и выплата вместе
        await conn.execute("UPDATE arena_round SET res=$1 WHERE id=$2", json.dumps(res), r["id"])
        await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", stars, bets[win]["uid"])
        await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'win',$2)", bets[win]["uid"], stars)
        for b in gifts:
            await conn.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,'__gift',$2,$3)",
                               bets[win]["uid"], b["gift"], b["bet"])
            if b["uid"] != bets[win]["uid"]:
                await conn.execute("INSERT INTO cb_item(user_id, amount) VALUES($1,$2)",
                                   bets[win]["uid"], b["bet"])
    chance = bets[win]["bet"] / pot * 100
    await feed_add(bets[win]["uid"], "⚔️", f"забрал банк {fmt(prize)} ⭐ (шанс {chance:.1f}%)", True, 7)


async def arena_loop():
    for row in await pool.fetch("DELETE FROM arena WHERE res IS NULL RETURNING uid, bet"):
        await add_balance(row["uid"], row["bet"], "refund")     # ставки из старой арены на двоих
    while True:
        try:
            async with ARENA_LOCK:
                await arena_resolve()
        except Exception as e:
            logging.warning("арена: %r", e)
        await asyncio.sleep(1)


async def arena_top(order):
    """Победитель и банк одного сыгранного раунда: крупнейшего (pot) или последнего (r.id)."""
    r = await pool.fetchrow(
        "SELECT r.id, r.res, sum(b.bet)::bigint AS pot FROM arena_round r JOIN arena_bet b ON b.round=r.id "
        f"WHERE r.res IS NOT NULL GROUP BY r.id ORDER BY {order} DESC LIMIT 1")
    if not r:
        return None
    winner = (await arena_bets(r["id"]))[json.loads(r["res"])["win"]]
    return {"name": winner["name"], "pot": fmt(r["pot"])}


def arena_players(bets, uid):
    return [{"name": b["name"], "cents": b["bet"], "bet": fmt(b["bet"]), "you": b["uid"] == uid,
             "gift": GIFTS.get(b["gift"], {}).get("emoji", "🎁") if b["gift"] else None} for b in bets]


async def do_arena(uid, u, act, body, client, out):
    async with ARENA_LOCK:
        await arena_resolve()
        r = await arena_current()
        bets = await arena_bets(r["id"]) if r else []
        joined = any(b["uid"] == uid for b in bets)
        if act == "a_cancel" and joined and not r["ends"]:
            async with pool.acquire() as conn, conn.transaction():
                old = await conn.fetchrow("DELETE FROM arena_bet WHERE round=$1 AND uid=$2 RETURNING bet, gift",
                                          r["id"], uid)
                if old and old["gift"]:     # подарок возвращается подарком, а не звёздами
                    await conn.execute("INSERT INTO inv(uid,gift,model,price) VALUES($1,'__gift',$2,$3)",
                                       uid, old["gift"], old["bet"])
            if old and not old["gift"]:
                await add_balance(uid, old["bet"], "refund")
        elif act == "a_join" and not joined:
            item = body.get("item")
            if item is not None and (type(item) is not int or not 0 < item < 2 ** 31):
                return "Неверный запрос"
            if item is None and not await try_take(uid, u["bet"]):
                return "Не хватает баланса"
            if not r:
                await pool.execute("INSERT INTO arena_round(seed) VALUES($1)", secrets.token_hex(32))
                r = await arena_current()
            name = json.loads(dict(parse_qsl(body["initData"]))["user"]).get("first_name") or "Игрок"
            # подарок списывается и ставка создаётся вместе
            async with pool.acquire() as conn, conn.transaction():
                bet, gift = u["bet"], None
                if item is not None:
                    own = await conn.fetchrow(
                        "DELETE FROM inv WHERE id=$1 AND uid=$2 AND gift='__gift' RETURNING model, price", item, uid)
                    if not own or not own["price"]:
                        return "Подарок не найден"
                    bet, gift = own["price"], own["model"]
                await conn.execute("INSERT INTO arena_bet(round,uid,bet,name,word,gift) VALUES($1,$2,$3,$4,$5,$6)",
                                   r["id"], uid, bet, name[:20], client, gift)
            if not r["ends"] and len(await arena_bets(r["id"])) >= 2:
                await pool.execute("UPDATE arena_round SET ends=$1 WHERE id=$2", time.time() + ARENA_WAIT, r["id"])
        r = await arena_current()
        if r:
            bets = await arena_bets(r["id"])
            out["round"] = {"id": r["id"], "hash": sha(r["seed"]), "players": arena_players(bets, uid),
                            "left": max(0, math.ceil(r["ends"] - time.time())) if r["ends"] else None}
        out["top"] = {"best": await arena_top("pot"), "last": await arena_top("r.id")}
        out["gifts"] = [gift_card(g["model"], g["price"], g["id"]) for g in await pool.fetch(
            "SELECT * FROM inv WHERE uid=$1 AND gift='__gift' AND price>0 ORDER BY price DESC, id LIMIT 50", uid)]
        seen = body.get("seen")
        if type(seen) is int and 0 < seen < 2 ** 31:
            old = await pool.fetchrow("SELECT res FROM arena_round WHERE id=$1 AND res IS NOT NULL", seen)
            if old:
                out["result"] = dict(json.loads(old["res"]), players=arena_players(await arena_bets(seen), uid))


# ---------- общая ракета: один раунд на всех ----------
ROCKET_LOCK = asyncio.Lock()
ROCKET_WAIT = 20    # секунд на ставки
ROCKET_PAUSE = 4    # секунд показываем взрыв


async def rocket_current():
    return await pool.fetchrow("SELECT * FROM rocket_round ORDER BY id DESC LIMIT 1")


async def rocket_bets(rid):
    return await pool.fetch("SELECT * FROM rocket_bet WHERE round=$1 ORDER BY id", rid)


def rocket_point(seed, words, rtp=None):
    h = int(fair_hex(seed, words, 0)[:13], 16) / 2 ** 52
    return max(1.0, math.floor((rtp or RTP_DEFAULT) / (1 - h) * 100) / 100)


def rocket_x(t):
    return math.floor(math.exp(ROCKET_K * min(t, 60)) * 100) / 100


async def rocket_pay(b, x):
    """Выплата одной ставки; повторно не платит."""
    prize = min(int(b["bet"] * x), b["bet"] + MAX_WIN_C)
    async with pool.acquire() as conn, conn.transaction():
        paid = await conn.fetchval("UPDATE rocket_bet SET x=$1, win=$2 WHERE id=$3 AND x IS NULL RETURNING 1",
                                   x, prize, b["id"])
        if paid:
            await conn.execute("UPDATE users SET balance = balance + $1 WHERE id=$2", prize, b["uid"])
            await conn.execute("INSERT INTO tx(user_id, kind, amount) VALUES($1,'win',$2)", b["uid"], prize)
    if paid:
        await feed_add(b["uid"], "🚀", f"+{fmt(prize)} ⭐ (×{x:g})", True)


async def rocket_resolve():
    """Вызывать под ROCKET_LOCK. Заканчивает раунд, когда ракета взорвалась или дошла до потолка."""
    r = await rocket_current()
    if not r or r["ended"] or time.time() < r["t0"]:
        return
    bets = await rocket_bets(r["id"])
    crash = rocket_point(r["seed"], "|".join(b["word"] for b in bets), r["rtp"])
    if rocket_x(time.time() - r["t0"]) < min(crash, MAX_MULT):
        return
    if crash > MAX_MULT:                  # долетела до потолка: платим всем, кто ещё летит
        for b in bets:
            if b["x"] is None:
                await rocket_pay(b, MAX_MULT)
    await pool.execute("UPDATE rocket_round SET ended=$1 WHERE id=$2", time.time(), r["id"])
    if crash <= MAX_MULT:
        for b in bets:
            if b["x"] is None:
                await feed_add(b["uid"], "🚀", f"−{fmt(b['bet'])} ⭐ (взрыв ×{crash:g})", False)


async def rocket_next():
    """Вызывать под ROCKET_LOCK. Открывает новый раунд после паузы, даже если никто не смотрит."""
    r = await rocket_current()
    if r and not (r["ended"] and time.time() - r["ended"] >= ROCKET_PAUSE):
        return r
    await pool.execute("INSERT INTO rocket_round(seed,t0,rtp) VALUES($1,$2,$3)",
                       secrets.token_hex(32), time.time() + ROCKET_WAIT, rtp_frac("rocket"))
    r = await rocket_current()
    # пустые старые раунды не копим
    await pool.execute("DELETE FROM rocket_round WHERE id < $1 AND NOT EXISTS "
                       "(SELECT 1 FROM rocket_bet WHERE round = rocket_round.id)", r["id"] - 100)
    return r


async def rocket_loop():
    # незаконченные личные полёты из старой версии: возвращаем ставки
    for row in await pool.fetch("DELETE FROM rocket RETURNING uid, bet"):
        await add_balance(row["uid"], row["bet"], "refund")
    while True:
        try:
            async with ROCKET_LOCK:
                await rocket_resolve()
                await rocket_next()
        except Exception as e:
            logging.warning("ракета: %r", e)
        await asyncio.sleep(1)


async def do_rocket(uid, u, act, body, client, out):
    async with ROCKET_LOCK:
        await rocket_resolve()
        r = await rocket_next()
        bets = await rocket_bets(r["id"])
        me = next((b for b in bets if b["uid"] == uid), None)
        t = time.time() - r["t0"]
        if act == "rstart" and not me:
            if r["ended"] or t >= 0:
                return "Ставки закрыты, дождитесь следующего раунда"
            if not await try_take(uid, u["bet"]):
                return "Не хватает баланса"
            name = json.loads(dict(parse_qsl(body["initData"]))["user"]).get("first_name") or "Игрок"
            await pool.execute("INSERT INTO rocket_bet(round,uid,bet,name,word) VALUES($1,$2,$3,$4,$5)",
                               r["id"], uid, u["bet"], name[:20], client)
        elif act == "rcash" and me and me["x"] is None and not r["ended"] and t >= 0:
            x = rocket_x(t)
            if x < rocket_point(r["seed"], "|".join(b["word"] for b in bets), r["rtp"]):
                await rocket_pay(me, min(x, MAX_MULT))
        await rocket_resolve()
        r, bets = await rocket_current(), await rocket_bets(r["id"])
        t = time.time() - r["t0"]
        out["r"] = data = {
            "id": r["id"], "hash": sha(r["seed"]), "k": ROCKET_K, "t": t, "max": MAX_MULT,
            "phase": "end" if r["ended"] else "fly" if t >= 0 else "bet",
            "players": [{"name": b["name"], "bet": fmt(b["bet"]), "x": b["x"],
                         "win": fmt(b["win"]) if b["win"] else None, "you": b["uid"] == uid} for b in bets]}
        past = await pool.fetch("SELECT * FROM rocket_round WHERE ended IS NOT NULL ORDER BY id DESC LIMIT 6")
        data["history"] = [min(rocket_point(p["seed"], "|".join(
            b["word"] for b in await rocket_bets(p["id"])), p["rtp"]), MAX_MULT) for p in past]
        if r["ended"]:      # секрет и точку взрыва отдаём только после конца раунда
            words = "|".join(b["word"] for b in bets)
            data["crash"] = rocket_point(r["seed"], words, r["rtp"])
            data["fair"] = {"kind": "rocket", "seed": r["seed"], "hash": sha(r["seed"]), "client": words,
                            "rtp": r["rtp"] or RTP_DEFAULT}


async def webapp_topup(request: web.Request):
    """Пополнение из мини-аппа: ссылка на счёт; chat=true — запасной путь, счёт в чат. stars=0 — только баланс."""
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        stars = body["stars"]
    except (ValueError, KeyError, TypeError):
        return web.json_response({"error": "Неверный запрос"})
    if uid is None:
        return web.json_response({"error": f"Вход не прошёл: {WEBAPP_WHY}"})
    if not is_admin(uid) and await missing_channels(uid):
        return web.json_response({"error": "Сначала подпишитесь на канал (напишите боту /start)"})
    u = await get_user(uid)
    lang = u["lang"]
    if type(stars) is int and stars == 0:
        return web.json_response({"balance": fmt(u["balance"])})
    if not STARS_ON:
        return web.json_response({"error": T(lang, "demo_alert")})
    if type(stars) is not int or not 1 <= stars <= STAR_MAX:
        return web.json_response({"error": T(lang, "stars_range", mx=STAR_MAX)})
    try:
        if body.get("chat"):
            await send_stars_invoice(uid, uid, stars)
            return web.json_response({"ok": "Счёт отправлен в чат с ботом, оплатите его там"})
        title = T(lang, "stars_inv_title")
        link = await bot.create_invoice_link(
            title=title, description=T(lang, "stars_inv_desc", a=fmt(stars * STAR_C)),
            payload=f"stars:{uid}:{stars}", currency="XTR", provider_token="",
            prices=[LabeledPrice(label=title, amount=stars)])
    except Exception:
        logging.exception("не удалось создать счёт для %s", uid)
        # ссылку сервер мог не поддержать: мини-апп попробует счёт в чат
        return web.json_response({"error": "Не удалось создать счёт", "retry_chat": not body.get("chat")})
    return web.json_response({"link": link})


async def webapp_social(request: web.Request):
    """Топ и чеки для мини-приложения."""
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        act = str(body["act"])
    except (ValueError, KeyError, TypeError):
        return web.json_response({"error": "Неверный запрос"})
    if uid is None:
        return web.json_response({"error": f"Вход не прошёл: {WEBAPP_WHY}"})
    if not is_admin(uid) and await missing_channels(uid):
        return web.json_response({"error": "Сначала подпишитесь на канал (напишите боту /start)"})
    out = {}
    async with LOCKS[uid]:
        u = await get_user(uid)
        lang = u["lang"]
        if act in ("profile", "ref_claim", "cb_claim", "incognito"):
            if act == "ref_claim":
                await claim_ref(uid)
            elif act == "cb_claim":
                await claim_cashback(uid)
            elif act == "incognito":
                await pool.execute("UPDATE users SET name_mode = CASE WHEN $1 THEN 'anon' "
                                   "WHEN COALESCE(nick, '') <> '' THEN 'nick' ELSE 'tg' END WHERE id=$2",
                                   bool(body.get("on")), uid)
            row = await pool.fetchrow(
                "SELECT balance, name_mode, ref_units, referrer, "
                "(SELECT count(*) FROM users WHERE referrer=$1) AS n FROM users WHERE id=$1", uid)
            inviter = None
            if row["referrer"]:
                inviter = await pool.fetchrow(
                    "SELECT name_mode, nick, full_name FROM users WHERE id=$1", row["referrer"])
            async with pool.acquire() as conn:
                cb = await cashback_avail(conn, uid)
            return web.json_response({
                "cb": fmt(cb), "cb_can": cb > 0, "cb_pct": round(CB_PCT * 100, 1), "cb_cap": round(CB_CAP * 100, 1),
                "link": await ref_link(uid), "n": row["n"], "avail": fmt(row["ref_units"] // RB_UNIT),
                "can": row["ref_units"] >= RB_UNIT, "pct": round(REF_UNITS_PER_CENT * 100 / RB_UNIT, 2),
                "anon": row["name_mode"] == "anon", "balance": fmt(row["balance"]),
                "inviter": public_name(inviter, lang) if inviter else None})
        if act == "top":
            period = body.get("period")
            if period not in ("all", "today", "yday", "week", "month"):
                period = "all"
            rows = await top_rows(period)
            users = await pool.fetch("SELECT id, name_mode, nick, full_name FROM users "
                                     "WHERE id = ANY($1::bigint[])", [i for i, _ in rows])
            names = {r["id"]: public_name(r, lang) for r in users}
            mine, place = await top_me(period, uid)
            out["rows"] = [{"name": names.get(i) or T(lang, "top_anon"), "sum": fmt_big(t)}
                           for i, t in rows]
            out["me"] = {"sum": fmt_big(mine), "place": place}
        elif act == "create":
            amount, n = body.get("amount"), body.get("n")
            if (type(amount) is not int or type(n) is not int
                    or not CHECK_MIN_C <= amount <= CHECK_MAX_C or not 1 <= n <= CHECK_MAX_N):
                return web.json_response({"error": f"Сумма от {fmt(CHECK_MIN_C)} до {fmt(CHECK_MAX_C)} ⭐, "
                                                   f"активаций от 1 до {CHECK_MAX_N}"})
            if not await create_check(uid, amount, n):
                return web.json_response({"error": "Не хватает баланса"})
            out["ok"] = "Чек создан"
        elif act == "claim":
            code = str(body.get("code", "")).strip().split("start=C")[-1]
            res = await activate_check(uid, code)
            if res[0] != "ok":
                msg = {"gone": "Чек не найден или закончился", "used": "Вы уже активировали этот чек",
                       "own": "Свой чек активировать нельзя"}
                return web.json_response({"error": msg[res[0]]})
            out["ok"] = f"Получено {fmt(res[1])} ⭐"
        elif act == "revoke":
            back = await revoke_check(uid, str(body.get("code", "")))
            if not back:
                return web.json_response({"error": "Отзывать нечего"})
            out["ok"] = f"Возвращено {fmt(back)} ⭐"
        if act != "top":
            mine = await pool.fetch("SELECT code, amount, total, used FROM checks "
                                    "WHERE creator=$1 AND status='active'", uid)
            out["checks"] = [{"code": c["code"], "link": await check_link(c["code"]),
                              "amount": fmt(c["amount"]), "used": c["used"], "total": c["total"]}
                             for c in mine]
            out["balance"] = fmt((await get_user(uid))["balance"])
    return web.json_response(out)


async def webapp_extra(request: web.Request):
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        act = body["act"]
        client = str(body.get("client", ""))[:32]
    except (ValueError, KeyError, TypeError):
        return web.json_response({"error": "Неверный запрос"})
    if uid is None:
        return web.json_response({"error": f"Вход не прошёл: {WEBAPP_WHY}"})
    if not is_admin(uid) and await missing_channels(uid):
        return web.json_response({"error": "Сначала подпишитесь на канал (напишите боту /start)"})
    out = {}
    async with LOCKS[uid]:
        u = await get_user(uid)
        g = await pool.fetchrow("SELECT * FROM mines WHERE uid=$1", uid)
        bet = u["bet"]

        async def finish(win_x):
            nonlocal g
            await pool.execute("DELETE FROM mines WHERE uid=$1", uid)
            prize = min(int(g["bet"] * win_x), g["bet"] + MAX_WIN_C)
            if prize:
                await add_balance(uid, prize, "win")
            await feed_add(uid, "💣", f"+{fmt(prize)} ⭐ (×{win_x:g})" if prize else f"−{fmt(g['bet'])} ⭐", prize)
            out.update(over=True, win=fmt(prize) if prize else None, bet=fmt(g["bet"]),
                       mines=mine_cells(g["seed"], g["client"], g["cnt"]), opened=list(g["opened"]),
                       fair={"kind": "mines", "seed": g["seed"], "hash": sha(g["seed"]),
                             "client": g["client"], "count": g["cnt"]})
            g = None

        if act.startswith("a_"):
            if err := await do_arena(uid, u, act, body, client, out):
                return web.json_response({"error": err})
        elif act in ("inv", "upgrade", "gift_buy", "gift_sell", "nft_sell", "item_wd"):
            if act.startswith("gift_"):
                if err := await do_gift(uid, act, body):
                    return web.json_response({"error": err})
            if act == "nft_sell":
                if err := await do_nft_sell(uid, body, out):
                    return web.json_response({"error": err})
            if act == "item_wd":
                if err := await do_item_wd(uid, body, out):
                    return web.json_response({"error": err})
            if act == "upgrade":
                try:
                    err = await do_upgrade(uid, u, body, client, out)
                except (ValueError, KeyError, TypeError):
                    err = "Неверный запрос"
                if err:
                    return web.json_response({"error": err})
            out["items"] = [await nft_card(r) for r in
                            await pool.fetch("SELECT * FROM inv WHERE uid=$1 ORDER BY id DESC LIMIT 50", uid)]
            out["shop"] = [gift_card(g, v["cents"]) for g, v in sorted(GIFTS.items(), key=lambda i: i[1]["cents"])]
            out["targets"] = [await nft_card(r, cached=True) for r in
                              await pool.fetch("SELECT * FROM nft_models ORDER BY gift,model LIMIT 500")]
            up_k = (rtp_frac("upgrade") if rtp_pct("upgrade") else 1) * UP_BOOST / 100
            for t in out["targets"]:
                t["k"] = up_k
            out["targets"] += [{**gift_card(g, v["cents"]), "id": f"g{g}", "k": rtp_frac("upgrade") * UP_BOOST / 100} for g, v in GIFTS.items()]
            out["targets"].sort(key=lambda t: t["cents"])
        elif act == "start" and not g:
            cnt = body.get("count")
            if cnt not in (1, 3, 5, 10):
                return web.json_response({"error": "Неверный запрос"})
            if not await try_take(uid, bet):
                return web.json_response({"error": "Не хватает баланса"})
            await pool.execute("INSERT INTO mines(uid,bet,cnt,seed,client,rtp) VALUES($1,$2,$3,$4,$5,$6)",
                               uid, bet, cnt, await fair_take(uid), client, rtp_frac("mines"))
            g = await pool.fetchrow("SELECT * FROM mines WHERE uid=$1", uid)
        elif act == "open" and g:
            cell = body.get("cell")
            if type(cell) is int and 0 <= cell < 25 and cell not in g["opened"]:
                if cell in mine_cells(g["seed"], g["client"], g["cnt"]):
                    await finish(0)
                else:
                    await pool.execute("UPDATE mines SET opened=array_append(opened,$1) WHERE uid=$2", cell, uid)
                    g = await pool.fetchrow("SELECT * FROM mines WHERE uid=$1", uid)
                    k = len(g["opened"])
                    if k == 25 - g["cnt"] or mine_mult(g["cnt"], k, g["rtp"]) >= MAX_MULT:
                        await finish(mine_mult(g["cnt"], k, g["rtp"]))
        elif act == "cash" and g and g["opened"]:
            await finish(mine_mult(g["cnt"], len(g["opened"]), g["rtp"]))
        elif act in ("rstart", "rstate", "rcash"):
            if err := await do_rocket(uid, u, act, body, client, out):
                return web.json_response({"error": err})
        if g:
            k = len(g["opened"])
            out["game"] = {"opened": list(g["opened"]), "x": mine_mult(g["cnt"], k, g["rtp"]),
                           "cash": fmt(int(g["bet"] * mine_mult(g["cnt"], k, g["rtp"]))) if k else None}
        u = await get_user(uid)
        out.update(balance=fmt(u["balance"]), stake=fmt(u["bet"]), total=fmt(u["bet"]),
                   hash=sha(await fair_seed(uid)))
        if "r" in out:
            out["hash"] = out["r"]["hash"]
    return web.json_response(out)


# выплаты слотов в мини-апп (возврат игрокам около 89%)
SLOT_PAY = {3: 18, 2: 9, 1: 7, 0: 5}     # три одинаковых: 7, лимон, виноград, BAR
SLOT_TWO_SEVENS = 2
SLOT_ROWS = [("7️⃣7️⃣7️⃣", 18), ("🍋🍋🍋", 9), ("🍇🍇🍇", 7), ("BAR BAR BAR", 5), ("Две 7️⃣", 2)]


def slot_x(x):
    """Выплата слотов с учётом RTP из админки (стандартная таблица даёт 57/64)."""
    p = rtp_pct("slots")
    return min(math.floor(x * p / (5700 / 64) * 100) / 100, MAX_MULT) if p else x


def slot_pay(v: int):
    a, b, c = reels = slot_syms(v)
    if a == b == c:
        return slot_x(SLOT_PAY[a])
    return slot_x(SLOT_TWO_SEVENS) if reels.count(3) == 2 else 0


ONLINE = {}   # uid -> (игра, когда был последний сигнал)


async def webapp_online(request: web.Request):
    """Кто сейчас в какой игре: настоящие открытые экраны за последние 40 секунд."""
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        game = str(body.get("game", ""))[:12]
    except Exception:
        return web.json_response({})
    now = time.time()
    if uid is not None:
        ONLINE[uid] = (game, now)
    counts = {}
    for key, (g, t) in list(ONLINE.items()):
        if now - t > 40:
            del ONLINE[key]
        elif g:
            counts[g] = counts.get(g, 0) + 1
    return web.json_response(counts)


AVATARS = {}   # uid -> (картинка или None, когда скачана)


async def webapp_avatar(request: web.Request):
    """Фото профиля через бота: сервер не всегда кладёт photo_url в initData."""
    try:
        uid = webapp_user((await request.json())["initData"])
    except Exception:
        uid = None
    if uid is None:
        return web.Response(status=404)
    data, at = AVATARS.get(uid, (None, 0))
    if time.time() - at > 600:
        try:
            photos = await raw_api("getUserProfilePhotos", user_id=uid, limit=1)
            if photos.get("photos"):
                size = min(photos["photos"][0], key=lambda p: abs(p.get("width", 0) - 160))
                f = await raw_api("getFile", file_id=size["file_id"])
                url = bot.session.api.file_url(TOKEN, f["file_path"])
                async with http.get(url, timeout=aiohttp.ClientTimeout(total=20)) as r:
                    r.raise_for_status()
                    data = await r.read()
            else:
                data = None
        except Exception as e:
            logging.warning("аватарка %s: %s", uid, e)
        AVATARS[uid] = (data, time.time())
    if not data:
        return web.Response(status=404)
    return web.Response(body=data, content_type="image/jpeg", headers={"Cache-Control": "private, max-age=600"})


async def webapp_play(request: web.Request):
    """Те же игры, исходы, броски и выплаты, что и в боте."""
    try:
        body = await request.json()
        uid = webapp_user(body["initData"])
        gkey, pick = body["game"], body.get("pick")
        game = GAMES[gkey]
        n = body.get("n", 1)
        if type(n) is not int or n not in game["layouts"]:
            raise ValueError
        outs = game["outcomes"][n]
        if pick is not None and (type(pick) is not int or not 0 <= pick < len(outs)):
            raise ValueError
    except (ValueError, KeyError, TypeError):
        return web.json_response({"error": "Неверный запрос"})
    if uid is None:              # исходы показываем, но баланс и ставки недоступны
        return web.json_response({
            "error": f"Вход не прошёл: {WEBAPP_WHY}", "throws": game["max_throws"],
            "bets": [{"name": name, "x": round(mult(gkey, n, i) * (1 - COMMISSION), 2)}
                     for i, (name, _) in enumerate(outs)]})
    if not is_admin(uid) and await missing_channels(uid):
        return web.json_response({"error": "Сначала подпишитесь на канал (напишите боту /start)"})
    async with LOCKS[uid]:
        u = await get_user(uid)
        new = body.get("stake")
        if type(new) is int and not MIN_BET_C <= new <= MAX_BET_C:
            return web.json_response({"error": f"Ставка от {fmt(MIN_BET_C)} до {fmt(MAX_BET_C)} ⭐"})
        if type(new) is int:
            await pool.execute("UPDATE users SET bet=$1 WHERE id=$2", new, uid)
            u = await get_user(uid)
        total, out = u["bet"] * n, {}
        if pick is not None:
            if total > MAX_BET_C:
                return web.json_response({"error": f"Максимальная сумма ставки: {fmt(MAX_BET_C)} ⭐"})
            x = slot_x(SLOT_PAY[3]) if gkey == "slots" else mult(gkey, n, pick)
            if gkey == "slots" and n != 1:
                return web.json_response({"error": "Слоты крутятся по одному"})
            gross = round(total * x)
            prize = gross - round(gross * COMMISSION)
            if prize - total > MAX_WIN_C:
                return web.json_response({"error": "Выигрыш выше лимита, уменьшите ставку"})
            if not await try_take(uid, total):
                return web.json_response({"error": "Не хватает баланса"})
            seed, client = await fair_take(uid), str(body.get("client", ""))[:32]
            values = [int(fair_hex(seed, client, i), 16) % game["size"] + 1 for i in range(n)]
            out["fair"] = {"kind": "dice", "seed": seed, "hash": sha(seed), "client": client,
                           "size": game["size"], "values": values}
            if gkey == "slots":
                x = slot_pay(values[0])
                won, prize, out["x"] = x > 0, round(total * x), x
            else:
                won = outs[pick][1](values)
            if won:
                await add_balance(uid, prize, "win")
            await pool.executemany("INSERT INTO rolls(game, value) VALUES($1,$2)",
                                   [(gkey, v) for v in values])
            await live_post(uid, gkey, outs[pick][0], total, won, prize, x)
            out.update(values=values, win=fmt(prize) if won else None)
            if gkey == "slots":
                out["reels"] = [slot_syms(v) for v in values]
            u = await get_user(uid)
        out["bets"] = [{"name": name, "x": round(mult(gkey, n, i) * (1 - COMMISSION), 2)}
                       for i, (name, _) in enumerate(outs)]
        out.update(balance=fmt(u["balance"]), stake=fmt(u["bet"]), total=fmt(u["bet"] * n),
                   throws=1 if gkey == "slots" else game["max_throws"], hash=sha(await fair_seed(uid)))
        if gkey == "slots":
            out["bets"] = [{"name": name, "x": slot_x(k)} for name, k in SLOT_ROWS]
    return web.json_response(out)


@dp.message(Command("app"), F.chat.type == "private")
async def cmd_app(m: Message):
    base = os.environ.get("RENDER_EXTERNAL_URL", "").rstrip("/")
    if not base:
        return await m.answer("Адрес мини-аппа не настроен")
    await m.answer("🎮 Мини-апп (виртуальный баланс)", reply_markup=InlineKeyboardMarkup(
        inline_keyboard=[[InlineKeyboardButton(text="Открыть", web_app=WebAppInfo(url=base + "/app"))]]))


# ---------- оригинальные .tgs анимации Telegram ----------
ANIM_DIR = Path(__file__).with_name("anim")


def anim_names(game):
    """Имена файлов в порядке стикеров набора (core.telegram.org/api/dice)."""
    if game != "slots":                      # 0 = превью, дальше номер = значение
        return [f"{game}{i}" for i in range(GAMES[game]["size"] + 1)]
    names = ["bg", "bg_win", "lever"]
    for r in (1, 2, 3):
        names += [f"r{r}_{s}" for s in ("win", "seven", "bar", "grape", "lemon")] + [f"spin{r}"]
    return names


APP_EMOJI = {"rocket": "🚀", "arena": "⚔️", "upgrade": "💎", "mines": "💣", "slots": "🎰", "dice": "🎲", "soccer": "⚽", "basket": "🏀", "darts": "🎯", "bowl": "🎳", "tree": "🎄", "gift": "🎁", "boom": "💥"}


async def _save_anim(client, doc, path):
    """Качает во временный файл, чтобы после обрыва не остался битый .tgs."""
    tmp = path.with_suffix(".part")
    await client.download_media(doc, file=str(tmp))
    tmp.replace(path)


async def _fetch_anim_once():
    """Скачивает анимации через MTProto. Нужны API_ID и API_HASH с my.telegram.org."""
    api_id, api_hash = os.environ.get("API_ID"), os.environ.get("API_HASH")
    if not (api_id and api_hash):
        logging.warning("API_ID/API_HASH не заданы: мини-апп покажет свои SVG-анимации")
        return
    from telethon import TelegramClient, functions, types
    from telethon.sessions import MemorySession
    client = TelegramClient(MemorySession(), int(api_id), api_hash)
    await client.start(bot_token=os.environ.get("ANIM_BOT_TOKEN") or TOKEN)
    try:
        if not (ANIM_DIR / "star.tgs").exists():
            emo = await client(functions.messages.GetStickerSetRequest(
                stickerset=types.InputStickerSetAnimatedEmoji(), hash=0))
            docs = {d.id: d for d in emo.documents}
            for p in emo.packs:
                if p.emoticon.rstrip("\ufe0f") == "⭐":
                    await _save_anim(client, docs[p.documents[0]], ANIM_DIR / "star.tgs")
                    break
        # анимированные эмодзи Telegram для карточек мини-апп (anim/e_*.tgs)
        want = {k: v for k, v in APP_EMOJI.items() if not (ANIM_DIR / f"e_{k}.tgs").exists()}
        if want:
            emo = await client(functions.messages.GetStickerSetRequest(
                stickerset=types.InputStickerSetAnimatedEmoji(), hash=0))
            docs = {d.id: d for d in emo.documents}
            found = {x.emoticon.rstrip("\ufe0f"): x.documents[0] for x in emo.packs}
            for key, char in want.items():
                if doc_id := found.get(char.rstrip("\ufe0f")):
                    await _save_anim(client, docs[doc_id], ANIM_DIR / f"e_{key}.tgs")
                else:
                    logging.info("нет анимированного эмодзи %s", char)
        # мечи арены: ⚔️ берём из кастомных эмодзи по ID (переменная ARENA_EMOJI_ID)
        sword_id = os.environ.get("ARENA_EMOJI_ID", "").strip()
        if sword_id.isdigit() and not (ANIM_DIR / "e_arena.tgs").exists():
            found = await client(functions.messages.GetCustomEmojiDocumentsRequest(
                document_id=[int(sword_id)]))
            if found and found[0].mime_type == "application/x-tgsticker":
                await _save_anim(client, found[0], ANIM_DIR / "e_arena.tgs")
            else:
                logging.warning("ARENA_EMOJI_ID: нужен анимированный .tgs эмодзи")
        for gkey, game in GAMES.items():
            names = anim_names(gkey)
            if all((ANIM_DIR / f"{x}.tgs").exists() for x in names):
                continue
            pack = await client(functions.messages.GetStickerSetRequest(
                stickerset=types.InputStickerSetDice(game["emoji"]), hash=0))
            for name, doc in zip(names, pack.documents):
                await _save_anim(client, doc, ANIM_DIR / f"{name}.tgs")
            logging.info("anim %s: %s файлов", gkey, len(pack.documents))
    finally:
        await client.disconnect()


async def fetch_anim():
    """Повторяет загрузку, пока не получится. Уже скачанные файлы пропускаются."""
    delay = 30
    while True:
        try:
            return await _fetch_anim_once()
        except Exception as e:
            # Telegram при FloodWait сам говорит, сколько секунд ждать
            wait = max(delay, getattr(e, "seconds", 0) + 5)
            logging.exception("не удалось скачать анимации, повтор через %s с", wait)
            await asyncio.sleep(wait)
            delay = min(delay * 2, 1800)


async def migrate_to_stars():
    """Один раз переводит все суммы из центов в звёзды (100 единиц = 1 ⭐)."""
    k = 100 // OLD_STAR_C
    async with pool.acquire() as conn, conn.transaction():
        await conn.execute("LOCK TABLE settings IN EXCLUSIVE MODE")
        if await conn.fetchval("SELECT 1 FROM settings WHERE key='unit_stars'"):
            return
        cols = ("balance", "turnover", "bonus_total", "rb_units", "ref_units",
                "ref_claimed", "rl_turn", "wk_turn", "mo_turn")
        await conn.execute(f"UPDATE users SET {', '.join(f'{c} = {c} * {k}' for c in cols)}, "
                           f"bet = GREATEST(100, ROUND(bet * {k} / 100.0) * 100)")
        await conn.execute("ALTER TABLE users ALTER COLUMN bet SET DEFAULT 1000")
        for table in ("tx", "withdrawals", "checks", "invoices", "star_payments"):
            await conn.execute(f"UPDATE {table} SET amount = amount * {k}")
        prizes = await conn.fetchval("SELECT value FROM settings WHERE key='tour_prizes'")
        if prizes:
            await set_setting(conn, "tour_prizes", " ".join(str(int(x) * k) for x in prizes.split()))
        await conn.execute("INSERT INTO settings VALUES('unit_stars', '1')")
        logging.info("база переведена в звёзды, коэффициент %s", k)


async def sub_stub(request: web.Request):
    return web.json_response({"ok": True})


@web.middleware
async def sub_wall(request: web.Request, handler):
    """Мини-приложение работает только при подписке на каналы из «📢 Каналы подписки»."""
    if request.method != "POST" or not request.path.startswith("/api/"):
        return await handler(request)
    try:
        uid = webapp_user((await request.json())["initData"])
    except Exception:
        uid = None
    if uid is None:
        if request.path == "/api/sub":
            return web.json_response({"error": "Откройте приложение заново из бота"}, status=401)
        return await handler(request)          # обработчик сам отклонит чужой запрос
    if CHANNELS and not is_admin(uid):
        missing = await missing_channels(uid)
        if missing:
            return web.json_response({
                "error": "Подпишитесь на спонсоров",
                "sub": [{"title": c["title"], "url": c["url"]} for c in missing]}, status=403)
    if request.path == "/api/sub":
        return web.json_response({"ok": True})
    return await handler(request)


async def on_startup(app: web.Application):
    global pool, http
    pool = await asyncpg.create_pool(DATABASE_URL, min_size=0, max_size=5,
                                     max_inactive_connection_lifetime=60,
                                     statement_cache_size=0)
    await pool.execute(SCHEMA)
    await pool.execute(NFT_SQL)
    await pool.execute("ALTER TABLE nft_models ADD COLUMN IF NOT EXISTS price BIGINT")
    await pool.execute("CREATE TABLE IF NOT EXISTS nft_nowd(gift TEXT, model TEXT, PRIMARY KEY(gift, model))")
    await load_nft_prices()
    await load_rtp()
    await pool.execute(FAIR_SQL)
    await pool.execute("ALTER TABLE mines ADD COLUMN IF NOT EXISTS rtp DOUBLE PRECISION")
    await pool.execute("ALTER TABLE rocket_round ADD COLUMN IF NOT EXISTS rtp DOUBLE PRECISION")
    await pool.execute("ALTER TABLE inv ADD COLUMN IF NOT EXISTS price BIGINT")
    await pool.execute("ALTER TABLE arena_bet ADD COLUMN IF NOT EXISTS gift TEXT")
    await pool.execute(
        "CREATE TABLE IF NOT EXISTS item_wd(id SERIAL PRIMARY KEY, uid BIGINT NOT NULL, gift TEXT NOT NULL, "
        "model TEXT NOT NULL, price BIGINT, status TEXT NOT NULL DEFAULT 'pending', "
        "created TIMESTAMPTZ NOT NULL DEFAULT now())")
    await pool.execute("ALTER TABLE item_wd ADD COLUMN IF NOT EXISTS fee BIGINT NOT NULL DEFAULT 0")
    # перезапуск во время отправки: исход неизвестен, повторять нельзя
    for table in ("withdrawals", "item_wd"):
        await pool.execute(f"UPDATE {table} SET status='check' WHERE status='sending'")
    http = aiohttp.ClientSession()
    auto_start(floors_warmer())
    if STARS_ON:
        auto_start(userbot.run(pool, credit_nft) if userbot.SESSION else poll_nft_deposits())
    app["arena_task"] = asyncio.create_task(arena_loop())
    app["rocket_task"] = asyncio.create_task(rocket_loop())
    app["gifts_task"] = asyncio.create_task(fetch_gifts())
    await migrate_to_stars()
    await seed_channels()
    try:                                            # меню команд не критично для работы
        await bot.set_my_commands(COMMANDS["ru"])                   # по умолчанию
        await bot.set_my_commands(COMMANDS["en"], language_code="en")
    except Exception as e:
        logging.warning("set_my_commands не поддерживается: %s", e)
    await bot.set_webhook(f"{BASE_URL}{WEBHOOK_PATH}", secret_token=SECRET,
                          allowed_updates=dp.resolve_used_update_types() + ["business_message"])
    logging.info("Webhook set: %s%s", BASE_URL, WEBHOOK_PATH)
    app["backup_task"] = asyncio.create_task(backup_loop())
    app["keepalive_task"] = asyncio.create_task(keepalive_loop())
    app["live_task"] = asyncio.create_task(live_loop())
    app["tour_task"] = asyncio.create_task(tour_loop())
    app["anim_task"] = asyncio.create_task(fetch_anim())
    try:                                            # кнопка «Играть» рядом с полем ввода
        from aiogram.types import MenuButtonWebApp
        await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
            text="🎮 Играть", web_app=WebAppInfo(url=f"{BASE_URL.rstrip('/')}/app")))
    except Exception as e:
        logging.warning("кнопка меню не установлена: %s", e)


async def on_shutdown(app: web.Application):
    app["backup_task"].cancel()
    app["keepalive_task"].cancel()
    app["live_task"].cancel()
    app["tour_task"].cancel()
    if "cp_task" in app:
        app["cp_task"].cancel()
    await http.close()
    await bot.session.close()
    await pool.close()


def main():
    app = web.Application(middlewares=[nft_watch, sub_wall])
    app.router.add_get("/", lambda r: web.Response(text="ok"))   # health check
    app.router.add_get("/app", lambda r: web.FileResponse(
        Path(__file__).with_name("webapp.html"), headers={"Cache-Control": "no-store"}))
    app.router.add_post("/api/play", webapp_play)
    app.router.add_post("/api/avatar", webapp_avatar)
    app.router.add_post("/api/online", webapp_online)
    app.router.add_post("/api/sub", sub_stub)          # отвечает sub_wall
    app.router.add_post("/api/feed", webapp_feed)
    app.router.add_get("/api/nft", webapp_nft)
    app.router.add_post("/api/g", webapp_extra)
    app.router.add_post("/api/social", webapp_social)
    app.router.add_post("/api/withdraw", webapp_withdraw)
    app.router.add_post("/api/topup", webapp_topup)
    app.router.add_get("/api/nftdep", webapp_nftdep)
    ANIM_DIR.mkdir(exist_ok=True)
    app.router.add_static("/anim/", ANIM_DIR)
    app.router.add_static("/assets/", Path(__file__).with_name("assets"))
    app.router.add_get("/checkimg/{cents}_{n}.jpg", check_image_handler)
    SimpleRequestHandler(dispatcher=dp, bot=bot, secret_token=SECRET).register(
        app, path=WEBHOOK_PATH)
    setup_application(app, dp, bot=bot)
    app.on_startup.append(on_startup)
    app.on_shutdown.append(on_shutdown)
    logging.getLogger("telethon").setLevel(logging.WARNING)
    # без access-лога: форк передаёт данные входа прямо в адресе
    web.run_app(app, host="0.0.0.0", port=PORT, access_log=None)


if __name__ == "__main__":
    main()
