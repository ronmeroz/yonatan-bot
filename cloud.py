# -*- coding: utf-8 -*-
"""
Cloud runner for the Yonatan Atias alert bot (GitHub Actions).

Each scheduled run (every ~10 min):
  1. answers pending Telegram commands (/start /stop /status)
  2. sends the 10:00 game-day reminder
  3. if a Ramat Gan game is about to start or in progress, stays alive and watches it live
     (polling every 10 s, exactly like the desktop version) until the final buzzer.

Subscriber list + progress are kept in state.enc, encrypted with a key derived from the
bot token (the repo is public, the token lives only in GitHub's encrypted secrets).
"""
import base64
import hashlib
import hmac
import json
import os
import secrets
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bot  # noqa: E402

STATE_ENC = os.path.join(HERE, "state.enc")
CLOUD_SETTINGS = {
    "watch_before_minutes": 60,     # scheduled runs can start a few minutes late
    "poll_seconds": 10,
    "max_game_hours": 3,            # keeps one run (window + game) inside GitHub's 6-hour limit
}
RUN_LIMIT_MIN = 300                 # hand over to a fresh run before GitHub's limit (job timeout 355)
HANDOVER_IF_WATCH_STARTS_AFTER_MIN = 55
HOLD_BEFORE_HOURS = 20


def start_next_run():
    """Ask the workflow to start a fresh run - but only AFTER this run's state is saved.
    (Dispatching from here let the next run start before our state was pushed, so it read
    stale state - e.g. it didn't know today's reminder was already sent.)"""
    with open(os.path.join(HERE, ".handover"), "w") as f:
        f.write("1")
    bot.log("hand-over requested (runs after state is saved)")
    return True


# ------------------------------------------------------------- tiny encryption (stdlib only)
def _keys(token):
    root = hashlib.sha256(b"yonatan-bot-state:" + token.encode()).digest()
    return hashlib.sha256(root + b"enc").digest(), hashlib.sha256(root + b"mac").digest()


def _stream(key, nonce, n):
    out, i = bytearray(), 0
    while len(out) < n:
        out += hashlib.sha256(key + nonce + i.to_bytes(8, "big")).digest()
        i += 1
    return bytes(out[:n])


def encrypt(token, obj):
    ek, mk = _keys(token)
    data = json.dumps(obj, ensure_ascii=False, sort_keys=True).encode()
    nonce = secrets.token_bytes(16)
    ct = bytes(a ^ b for a, b in zip(data, _stream(ek, nonce, len(data))))
    tag = hmac.new(mk, nonce + ct, hashlib.sha256).digest()
    return base64.b64encode(nonce + tag + ct).decode()


def decrypt(token, blob):
    ek, mk = _keys(token)
    raw = base64.b64decode(blob)
    nonce, tag, ct = raw[:16], raw[16:48], raw[48:]
    if not hmac.compare_digest(tag, hmac.new(mk, nonce + ct, hashlib.sha256).digest()):
        raise ValueError("state.enc doesn't match this bot token")
    return json.loads(bytes(a ^ b for a, b in zip(ct, _stream(ek, nonce, len(ct)))))


def load_state(token):
    try:
        with open(STATE_ENC, encoding="utf-8") as f:
            return decrypt(token, f.read().strip())
    except FileNotFoundError:
        return {}
    except Exception as e:
        bot.log(f"couldn't read state.enc ({e}) - starting fresh")
        return {}


def save_state(token, state, previous):
    if state == previous:
        return False
    with open(STATE_ENC, "w", encoding="utf-8") as f:
        f.write(encrypt(token, state) + "\n")
    return True


# ------------------------------------------------------------- run
def main():
    token = os.environ.get("TELEGRAM_TOKEN", "").strip()
    if "--check" in sys.argv:
        ok = True

        def note(good, text):
            nonlocal ok
            ok = ok and good
            print(f"::{'notice' if good else 'error'}::{'OK' if good else 'FAILED'} - {text}")

        try:
            games = bot.team_games(bot.DEFAULTS, bot.http_get_json(bot.SCHEDULE_URL))
            note(bool(games), f"league schedule ({len(games)} Ramat Gan games)")
            past = [g for g in games if (g.get("score_team1") or g.get("score_team2")) and str(g.get("ExternalID", "0")) != "0"]
            if past:
                d = bot.http_get_json(bot.GAME_URL.format(ext=past[-1]["ExternalID"]))
                n = len((d.get("actions") or {}).get("actions") or [])
                note(n > 0, f"live-stats feed (game {past[-1]['ExternalID']}: {n} events)")
            now = bot.datetime.now()
            for g in games:                       # recent / upcoming games, for diagnosis
                if g["_start"] and abs((g["_start"] - now).days) <= 14:
                    print(f"::notice::game {g.get('ExternalID')} | {g.get('game_date_txt')} {g.get('game_time')} | "
                          f"{g.get('team_name_eng_1')} vs {g.get('team_name_eng_2')} | "
                          f"{g.get('score_team1')}-{g.get('score_team2')} | type {g.get('game_type')} | isLive {g.get('isLive')}")
            nxt = bot.next_game(games)
            if nxt:
                note(True, f"next game: {nxt.get('team_name_eng_1')} vs {nxt.get('team_name_eng_2')} {nxt.get('game_date_txt')} {nxt.get('game_time')}")
        except Exception as e:
            note(False, f"league site: {e}")
        if token:
            try:
                me = bot.Telegram(token).call("getMe")
                note(True, f"Telegram token (bot @{me['username']})")
            except Exception as e:
                note(False, f"Telegram token: {e}")
        else:
            note(False, "TELEGRAM_TOKEN secret is not set")
        sys.exit(0 if ok else 1)

    if not token:
        print("TELEGRAM_TOKEN secret is missing - add it under Settings > Secrets and variables > Actions.")
        sys.exit(1)

    stored = load_state(token)

    announce = os.environ.get("ANNOUNCE", "").strip()
    if announce:                                   # one-off message to all subscribers (read-only on state)
        tg = bot.Telegram(token)
        ids = stored.get("chat_ids") or []
        ok = sum(1 for c in ids if tg.send(c, announce))
        print(f"::notice::announcement sent to {ok}/{len(ids)} chats")
        sys.exit(0 if ok == len(ids) and ids else 1)

    final_ext = os.environ.get("FINAL_GAME", "").strip()
    if final_ext:                                  # one-off: (re)send the final summary of a game
        cfg = dict(bot.DEFAULTS, **CLOUD_SETTINGS, telegram_token=token, chat_ids=stored.get("chat_ids") or [])
        b = bot.Bot(cfg)
        b.refresh_schedule()
        g = next(x for x in b.games if str(x.get("ExternalID")) == final_ext)
        w = bot.GameWatcher(cfg, g)
        w.process(bot.http_get_json(bot.GAME_URL.format(ext=final_ext)), silent=True)
        if not w.finished:
            print(f"::error::game {final_ext} isn't finished in the feed")
            sys.exit(1)
        b.broadcast(w.final_text())
        print(f"::notice::sent final of game {final_ext} to {len(b.subscribers())} chats: {w.final_text()}")
        return
    work = tempfile.mkdtemp()
    bot.CONFIG_PATH = os.path.join(work, "config.json")
    bot.STATE_PATH = os.path.join(work, "state.json")
    bot.LOG_PATH = os.path.join(work, "bot.log")

    # seed subscribers on first run (copied from the desktop install)
    chat_ids = stored.get("chat_ids") or [c.strip() for c in os.environ.get("SEED_CHAT_IDS", "").split(",") if c.strip()]
    cfg = dict(bot.DEFAULTS, **CLOUD_SETTINGS, telegram_token=token, chat_ids=chat_ids)
    bot.save_json(bot.CONFIG_PATH, cfg)
    run_state = {"done_games": stored.get("done_games", []), "tg_offset": stored.get("tg_offset", 0),
                 "reminded": stored.get("reminded")}
    bot.save_json(bot.STATE_PATH, run_state)

    b = bot.Bot(cfg)

    def persist():
        new = {"chat_ids": b.subscribers(), "done_games": b.state.get("done_games", []),
               "tg_offset": b.state.get("tg_offset", 0), "reminded": b.state.get("reminded"),
               "day": bot.datetime.now().strftime("%Y-%m-%d")}   # one tiny commit a day keeps the schedule alive
        if save_state(token, new, stored):
            stored.clear()
            stored.update(new)
            bot.log("state saved")

    b.refresh_schedule()            # load the schedule first, so /status knows the next game
    try:
        b.handle_updates(0)
    except Exception as e:
        bot.log(f"telegram updates failed: {e}")

    try:
        b.maybe_remind()
    except Exception as e:
        bot.log(f"reminder error: {e}")
    persist()

    print(f"::notice::subscribers: {len(b.subscribers())} "
          f"({sum(1 for c in b.subscribers() if c.startswith('-'))} group, "
          f"{sum(1 for c in b.subscribers() if not c.startswith('-'))} private)")
    import threading
    import time as _time
    began = _time.time()
    elapsed_min = lambda: (_time.time() - began) / 60 + float(os.environ.get("RUN_ELAPSED_OFFSET", 0))
    listening = False

    def game_today_ahead():
        # Stay up from HOLD_BEFORE_HOURS before tip-off: GitHub's scheduler can leave gaps of several
        # hours, so we don't count on it firing close to the game.
        now = bot.datetime.now()
        for g in b.games:
            if g.get("game_time") and g["_start"] and str(g.get("ExternalID")) not in set(b.state["done_games"]) \
                    and g["_start"] - bot.timedelta(hours=HOLD_BEFORE_HOURS) <= now \
                    < g["_start"] + bot.timedelta(hours=b.cfg["max_game_hours"]):
                return g
        return None

    while True:
        g = bot.game_to_watch(b.cfg, b.games, set(b.state["done_games"]))
        if g:
            if elapsed_min() > HANDOVER_IF_WATCH_STARTS_AFTER_MIN and start_next_run():
                persist()                     # a fresh run will watch the whole game
                return
            if not listening:
                threading.Thread(target=b.command_loop, daemon=True).start()   # live /status during the game
            try:
                b.watch(g)
            except Exception as e:          # last line of defence: let a fresh run pick the game up
                import traceback
                bot.log(f"watch crashed: {e}\n{traceback.format_exc()}")
                persist()
                start_next_run()
                return
            persist()
            return

        if not game_today_ahead():
            nxt = bot.next_game(b.games)
            bot.log(f"no game right now. next: {nxt.get('team_name_eng_1')} vs {nxt.get('team_name_eng_2')} "
                    f"{nxt.get('game_date_txt')} {nxt.get('game_time')}" if nxt else "no game right now.")
            return

        # Game day: don't rely on GitHub's (sometimes late) scheduler - stay up until the game.
        if not listening:
            listening = True
            bot.log("game within 20 hours - staying up until tip-off")
            threading.Thread(target=b.command_loop, daemon=True).start()
        if elapsed_min() > RUN_LIMIT_MIN:
            persist()
            start_next_run()
            return
        _time.sleep(60)
        try:
            b.maybe_remind()              # covers runs that started before 10:00
        except Exception as e:
            bot.log(f"reminder error: {e}")
        if int(elapsed_min()) % 10 == 0:
            b.refresh_schedule()
            persist()

if __name__ == "__main__":
    main()
