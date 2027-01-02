"""Общие параметры сервера Flashgram (из его документации)."""
from telethon import TelegramClient
from telethon.crypto import rsa
from telethon.sessions import StringSession

HOST, PORT, DC = "31.76.29.36", 2398, 2
KEY = """-----BEGIN RSA PUBLIC KEY-----
MIIBCgKCAQEAvXoliv9doaaoZZTh2xz5eNRaI24REVge4vpfc7XSbm33no1Iz8w5
Uyu8BoLYkz25oBWzfPgSFciybGYzcDFNJM0wTjq6Rj3ELtr+TZ/kizy3UWbxzbNv
ajfyyhLC48QcSLhSEA3Jp4vNpsh3oRjhhnEyPlCOM/WZkZ4LeZhdm+OUHzPtViYj
hIlj7wSlU/85KwRHWD9pRDHTfa3RqNkJvCCJn9olUcISjPWy5CTglapXjdkpqwWz
xcDOUF+lSWF9jIBks/zqy4UOfgct/9jBlInIO9kB3sfO2yjpl2x1ZxKnYZrsDNc0
TL70pdpTLJl2X0VRIY5hAshmjoUxcum5dQIDAQAB
-----END RSA PUBLIC KEY-----"""


def make_client(api_id, api_hash, session=""):
    rsa.add_key(KEY, old=False)
    s = StringSession(session)
    if not session:
        s.set_dc(DC, HOST, PORT)
    return TelegramClient(s, int(api_id), api_hash)
