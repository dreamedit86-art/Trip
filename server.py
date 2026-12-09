#!/usr/bin/env python3
"""Server for the multiplayer bus trip game (no packages to install).

Run:   python3 server.py            (then open http://localhost:8000)
Host:  works on any host that runs Python 3.9+ (Render, Railway, Fly, a VPS).
       It reads the PORT environment variable if the host sets one.

What it does:
  * serves index.html (the game) and the optional songs/ and assets/ folders
  * a WebSocket at /ws where players meet:
      - a DRIVER creates a room (their own bus) on one route
      - a RIDER joins a room and rides along, watching the driver's bus
      - every driver also sees the other drivers' buses on the same route
The driver's browser runs the bus physics and the halts; the server only
checks the messages and passes them on.
"""
import argparse
import asyncio
import base64
import hashlib
import json
import math
import mimetypes
import os
import random
import struct
import time

BASE = os.path.dirname(os.path.abspath(__file__))
GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
MAX_FRAME = 64 * 1024
MAX_CLIENTS = 300
MAX_ROOMS = 60
MAX_RIDERS = 30
CODE_CHARS = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"

clients = {}   # id -> Client
rooms = {}     # code -> Room
matches = {}   # code -> Match
MATCH_MAX = 8
MAX_MATCHES = 30
_next_id = [1]


def clean_name(v, fallback):
    if not isinstance(v, str):
        return fallback
    v = " ".join(v.split())[:24]
    return v or fallback


def clean(o, depth=0):
    """Copy of o with strings, lists, numbers and depth limited."""
    if depth > 4:
        return None
    if isinstance(o, bool) or o is None:
        return o
    if isinstance(o, (int, float)):
        return o if math.isfinite(o) else 0
    if isinstance(o, str):
        return o[:48]
    if isinstance(o, list):
        return [clean(x, depth + 1) for x in o[:80]]
    if isinstance(o, dict):
        return {str(k)[:12]: clean(v, depth + 1) for k, v in list(o.items())[:40]}
    return None


def num(v, lo=-1e6, hi=1e6, default=0.0):
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v):
        return default
    return max(lo, min(hi, v))


class Client:
    def __init__(self, writer):
        self.id = _next_id[0]
        _next_id[0] += 1
        self.writer = writer
        self.name = "Player"
        self.room = None      # Room or None
        self.role = None      # 'driver' / 'rider'
        self.route = None     # route of own room (for ghost buses)
        self.closed = False
        self.window_start = time.monotonic()
        self.count = 0
        self.last_chat = 0.0
        self.talking = False
        self.named = False
        self.match = None
        self.color = 0
        self.prog = 0
        self.vwin = 0.0
        self.vbytes = 0

    def send(self, obj):
        if self.closed:
            return
        data = json.dumps(obj, separators=(",", ":")).encode("utf8")
        n = len(data)
        if n < 126:
            head = bytes([0x81, n])
        elif n < 65536:
            head = bytes([0x81, 126]) + struct.pack(">H", n)
        else:
            head = bytes([0x81, 127]) + struct.pack(">Q", n)
        try:
            if self.writer.transport.get_write_buffer_size() > 1_000_000:
                self.close()           # too slow to keep up
                return
            self.writer.write(head + data)
        except Exception:
            self.close()

    def send_binary(self, data):
        if self.closed:
            return
        n = len(data)
        if n < 126:
            head = bytes([0x82, n])
        elif n < 65536:
            head = bytes([0x82, 126]) + struct.pack(">H", n)
        else:
            head = bytes([0x82, 127]) + struct.pack(">Q", n)
        try:
            if self.writer.transport.get_write_buffer_size() > 1_000_000:
                self.close()
                return
            self.writer.write(head + data)
        except Exception:
            self.close()

    def close(self):
        if self.closed:
            return
        self.closed = True
        try:
            self.writer.write(b"\x88\x00")
            self.writer.close()
        except Exception:
            pass


class Room:
    def __init__(self, code, route, driver):
        self.code = code
        self.route = route
        self.driver = driver
        self.riders = []
        self.started = time.time()

    def info(self):
        return {"code": self.code, "route": self.route, "driver": self.driver.name,
                "riders": len(self.riders)}

    def broadcast_room(self):
        msg = {"t": "room", "driver": self.driver.name, "riders": [r.name for r in self.riders]}
        for c in [self.driver] + self.riders:
            c.send(msg)


def new_code():
    for _ in range(200):
        code = "".join(random.choice(CODE_CHARS) for _ in range(4))
        if code not in rooms and code not in matches:
            return code
    return None


class Match:
    def __init__(self, code, route, host):
        self.code = code
        self.route = route
        self.host = host
        self.members = [host]
        self.state = "wait"      # wait -> race
        self.results = []
        self.last_pos = 0.0
        self.last_order = None

    def order(self):
        done = [r["id"] for r in sorted(self.results, key=lambda r: r["tm"])]
        out = []
        for i in done:
            for m in self.members:
                if m.id == i:
                    out.append([m.id, m.name, m.color, 1])
        rest = sorted([m for m in self.members if m.id not in done], key=lambda m: -m.prog)
        for m in rest:
            out.append([m.id, m.name, m.color, 0])
        return out

    def push_pos(self, force=False):
        now = time.monotonic()
        if not force and now - self.last_pos < 0.4:
            return
        self.last_pos = now
        o = self.order()
        if force or o != self.last_order:
            self.last_order = o
            self.send({"t": "pos", "o": o})

    def info(self):
        return {"code": self.code, "route": self.route, "host": self.host.name, "n": len(self.members)}

    def send(self, obj):
        for m in self.members:
            m.send(obj)

    def waiting(self):
        return {"t": "mw", "code": self.code, "route": self.route, "host": self.host.id,
                "state": self.state,
                "members": [{"id": m.id, "name": m.name, "col": m.color} for m in self.members]}

    def ranks(self):
        rs = sorted(self.results, key=lambda r: r["tm"])
        return {"t": "mres", "route": self.route, "ranks": rs,
                "left": max(0, len(self.members) - len(self.results))}


def match_leave(c):
    m = c.match
    if m is None:
        return
    c.match = None
    if c in m.members:
        m.members.remove(c)
    if not m.members:
        matches.pop(m.code, None)
        return
    if m.host is c:
        m.host = m.members[0]
    if m.state == "wait":
        m.send(m.waiting())
    else:
        m.send(m.ranks())


def leave(c, reason=None):
    """Take a client out of whatever room it is in."""
    room = c.room
    if room is None:
        return
    c.room = None
    role = c.role
    c.role = None
    c.route = None
    if role == "driver":
        rooms.pop(room.code, None)
        for r in list(room.riders):
            r.room = None
            r.role = None
            r.send({"t": "closed", "why": reason or "The driver left."})
        room.riders = []
        for o in clients.values():
            if o is not c and o.role == "driver" and o.route == room.route:
                o.send({"t": "gx", "id": c.id})
    else:
        if c in room.riders:
            room.riders.remove(c)
        room.broadcast_room()


def broadcast_who():
    people = [[o.id, o.name] for o in clients.values() if o.named]
    msg = {"t": "who", "p": people[:60]}
    for o in clients.values():
        if o.named:
            o.send(msg)


def handle(c, msg):
    t = msg.get("t")
    if t == "hello":
        c.name = clean_name(msg.get("name"), "Player")
        c.named = True
        c.send({"t": "hi", "id": c.id})
        broadcast_who()
    elif t == "lobby":
        c.send({"t": "lobby", "rooms": [r.info() for r in rooms.values()],
                "matches": [m.info() for m in matches.values() if m.state == "wait"][:20],
                "online": len(clients)})
    elif t == "color":
        c.color = int(num(msg.get("col"), 0, 7, 0))
        if c.match is not None and c.match.state == "wait":
            c.match.send(c.match.waiting())
    elif t == "mcreate":
        leave(c)
        match_leave(c)
        if len(matches) >= MAX_MATCHES:
            c.send({"t": "err", "why": "Too many matches. Try again soon."})
            return
        route = int(num(msg.get("route"), 0, 9, 0))
        m = Match(new_code(), route, c)
        matches[m.code] = m
        c.match = m
        c.send(m.waiting())
    elif t == "mjoin":
        code = str(msg.get("code", "")).upper()[:4]
        m = matches.get(code)
        if m is None or m.state != "wait":
            c.send({"t": "err", "why": "That match is not open any more."})
            return
        if c.match is m:
            c.send(m.waiting())
            return
        if len(m.members) >= MATCH_MAX:
            c.send({"t": "err", "why": "That match is full."})
            return
        leave(c)
        match_leave(c)
        m.members.append(c)
        c.match = m
        m.send(m.waiting())
    elif t == "mleave":
        match_leave(c)
        c.send({"t": "mleft"})
    elif t == "mstart":
        m = c.match
        if m is None or m.host is not c or m.state != "wait":
            return
        if len(m.members) < 2:
            c.send({"t": "err", "why": "Wait for at least one more player."})
            return
        m.state = "race"
        m.results = []
        m.last_order = None
        for o in m.members:
            o.prog = 0
        for o in list(m.members):
            leave(o)
            code = new_code()
            room = Room(code, m.route, o)
            rooms[code] = room
            o.room, o.role, o.route = room, "driver", m.route
            o.send({"t": "joined", "role": "driver", "room": code, "route": m.route, "match": 1})
            room.broadcast_room()
    elif t == "create":
        leave(c)
        match_leave(c)
        route = int(num(msg.get("route"), 0, 9, 0))
        if len(rooms) >= MAX_ROOMS:
            c.send({"t": "err", "why": "Too many buses are running. Try again soon."})
            return
        code = new_code()
        room = Room(code, route, c)
        rooms[code] = room
        c.room, c.role, c.route = room, "driver", route
        c.send({"t": "joined", "role": "driver", "room": code, "route": route})
        room.broadcast_room()
    elif t == "join":
        leave(c)
        match_leave(c)
        code = str(msg.get("room", "")).upper()[:4]
        room = rooms.get(code)
        if room is None:
            c.send({"t": "err", "why": "That bus is not running any more."})
            return
        if len(room.riders) >= MAX_RIDERS:
            c.send({"t": "err", "why": "That bus is full."})
            return
        room.riders.append(c)
        c.room, c.role, c.route = room, "rider", room.route
        c.send({"t": "joined", "role": "rider", "room": code, "route": room.route,
                "driver": room.driver.name})
        room.broadcast_room()
    elif t == "chat":
        # short text message: to everyone in the same bus, or to everyone in the lobby
        text = msg.get("text")
        if not isinstance(text, str):
            return
        text = "".join(ch for ch in text if ch.isprintable())
        text = " ".join(text.split())[:120]
        now = time.monotonic()
        if not text or now - c.last_chat < 0.4:
            return
        c.last_chat = now
        out = {"t": "c", "from": c.name, "text": text}
        if c.match is not None:
            c.match.send(out)
        elif c.room is not None:
            for m in [c.room.driver] + c.room.riders:
                m.send(out)
        else:
            for o in clients.values():
                if o.room is None:
                    o.send(out)
    elif t == "ptt":
        # push to talk: open voice channel, everyone online can hear
        if not c.named:
            return
        c.talking = bool(msg.get("on"))
        out = {"t": "v", "id": c.id, "from": c.name, "on": 1 if c.talking else 0}
        for m in clients.values():
            if m is not c and m.named:
                m.send(out)
    elif t == "leave":
        leave(c)
        c.send({"t": "left"})
    elif t == "s" and c.role == "driver":
        # live bus state: x, z, heading, speed, steering, gear, rpm, ...
        room = c.room
        s = {"t": "s"}
        for k in ("x", "z", "h", "v", "st", "acc", "k", "rpm"):
            s[k] = round(num(msg.get(k)), 3)
        for k in ("g", "i"):
            s[k] = int(num(msg.get(k), -1, 100000, 0))
        for k in ("thr", "brk", "off", "horn", "auto"):
            s[k] = 1 if msg.get(k) else 0
        tr = msg.get("tr")
        if isinstance(tr, list):
            s["tr"] = [[round(num(a[0], 0, 1e6), 1), round(num(a[1], -100, 100), 1),
                        1 if a[2] else 0]
                       for a in tr[:16] if isinstance(a, list) and len(a) >= 3]
        for r in room.riders:
            r.send(s)
        ghost = {"t": "g", "id": c.id, "name": c.name, "x": s["x"], "z": s["z"], "h": s["h"],
                 "v": s["v"], "st": s["st"], "col": c.color}
        for o in clients.values():
            if o is not c and o.role == "driver" and o.route == c.route:
                o.send(ghost)
        mm = c.match
        if mm is not None and mm.state == "race":
            c.prog = s["i"]
            mm.push_pos()
    elif t == "h" and c.role == "driver":
        out = clean(msg)
        for r in c.room.riders:
            r.send(out)
    elif t == "m" and c.role == "driver":
        out = {"t": "m", "text": str(msg.get("text", ""))[:60]}
        for r in c.room.riders:
            r.send(out)
    elif t == "end" and c.role == "driver":
        room = c.room
        out = clean(msg)
        mm = c.match
        if mm is not None and mm.state == "race" and all(r["id"] != c.id for r in mm.results):
            mm.results.append({"id": c.id, "name": c.name, "col": c.color,
                               "tm": int(num(msg.get("tm"), 0, 100000, 0)),
                               "f": int(num(msg.get("f"), 0, 1000000, 0))})
            mm.send(mm.ranks())
            mm.push_pos(True)
        for r in list(room.riders):
            r.send(out)
            r.room = None
            r.role = None
            r.route = None
        room.riders = []
        rooms.pop(room.code, None)
        c.room = None
        c.role = None
        for o in clients.values():
            if o is not c and o.role == "driver" and o.route == room.route:
                o.send({"t": "gx", "id": c.id})
        c.route = None
        c.send({"t": "left"})


def handle_binary(c, data):
    """Voice: [1] + mu-law audio from a client; passed on as [1, id hi, id lo] + audio."""
    if not c.talking or len(data) < 3 or len(data) > 4100 or data[0] != 1:
        return
    now = time.monotonic()
    if now - c.vwin > 1:
        c.vwin, c.vbytes = now, 0
    c.vbytes += len(data)
    if c.vbytes > 40000:
        return              # more than about 2.5 seconds of audio in one second: ignore
    out = bytes([1, (c.id >> 8) & 255, c.id & 255]) + data[1:]
    for m in clients.values():
        if m is not c and m.named:
            m.send_binary(out)


async def read_frames(reader, c):
    buf = b""
    opcode0 = None
    while not c.closed:
        head = await reader.readexactly(2)
        b1, b2 = head
        fin = b1 & 0x80
        op = b1 & 0x0F
        masked = b2 & 0x80
        n = b2 & 0x7F
        if n == 126:
            n = struct.unpack(">H", await reader.readexactly(2))[0]
        elif n == 127:
            n = struct.unpack(">Q", await reader.readexactly(8))[0]
        if n > MAX_FRAME or not masked:
            return
        mask = await reader.readexactly(4)
        data = bytearray(await reader.readexactly(n))
        for i in range(n):
            data[i] ^= mask[i & 3]
        if op == 8:
            return
        if op == 9:
            try:
                c.writer.write(bytes([0x8A, len(data)]) + bytes(data)[:125])
            except Exception:
                return
            continue
        if op == 10:
            continue
        if op == 2:
            if fin:
                handle_binary(c, bytes(data))
            continue
        if op in (1, 0):
            if op == 1:
                buf = bytes(data)
                opcode0 = 1
            else:
                buf += bytes(data)
            if len(buf) > MAX_FRAME:
                return
            if fin and opcode0 == 1:
                text, buf, opcode0 = buf, b"", None
                now = time.monotonic()
                if now - c.window_start > 1:
                    c.window_start, c.count = now, 0
                c.count += 1
                if c.count > 80:
                    continue        # too many messages this second: ignore
                try:
                    msg = json.loads(text.decode("utf8"))
                except Exception:
                    continue
                if isinstance(msg, dict):
                    try:
                        handle(c, msg)
                    except Exception:
                        pass


def http_response(status, ctype, body, extra=""):
    head = ("HTTP/1.1 %s\r\nContent-Type: %s\r\nContent-Length: %d\r\n"
            "Cache-Control: no-cache\r\nX-Content-Type-Options: nosniff\r\n"
            "Connection: close\r\n%s\r\n" % (status, ctype, len(body), extra)).encode()
    return head + body


def static_file(path):
    path = path.split("?", 1)[0].split("#", 1)[0]
    if path in ("/", "/index.html"):
        rel = "index.html"
    elif path.startswith("/songs/") or path.startswith("/assets/"):
        rel = path.lstrip("/")
    else:
        return None
    full = os.path.realpath(os.path.join(BASE, rel))
    if not (full == os.path.join(BASE, "index.html") or full.startswith(os.path.join(BASE, "songs") + os.sep)
            or full.startswith(os.path.join(BASE, "assets") + os.sep)):
        return None
    if not os.path.isfile(full):
        return None
    ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
    if ctype.startswith("text/") or ctype in ("application/json", "application/javascript"):
        ctype += "; charset=utf-8"
    with open(full, "rb") as f:
        return ctype, f.read()


async def on_connect(reader, writer):
    c = None
    try:
        raw = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 10)
        lines = raw.decode("latin1").split("\r\n")
        method, path = lines[0].split(" ")[:2]
        hdr = {}
        for ln in lines[1:]:
            if ":" in ln:
                k, v = ln.split(":", 1)
                hdr[k.strip().lower()] = v.strip()
        if path.split("?")[0] == "/ws" and hdr.get("upgrade", "").lower() == "websocket":
            if len(clients) >= MAX_CLIENTS:
                writer.write(http_response("503 Service Unavailable", "text/plain", b"Full"))
                return
            key = hdr.get("sec-websocket-key", "")
            acc = base64.b64encode(hashlib.sha1(key.encode() + GUID).digest()).decode()
            writer.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"
                          "Connection: Upgrade\r\nSec-WebSocket-Accept: %s\r\n\r\n" % acc).encode())
            c = Client(writer)
            clients[c.id] = c
            await read_frames(reader, c)
        elif method == "GET" and path.split("?")[0] == "/health":
            writer.write(http_response("200 OK", "text/plain", b"ok"))
        elif method == "GET":
            res = static_file(path)
            if res is None:
                writer.write(http_response("404 Not Found", "text/plain", b"Not found"))
            else:
                writer.write(http_response("200 OK", res[0], res[1]))
        else:
            writer.write(http_response("405 Method Not Allowed", "text/plain", b"No"))
        await writer.drain()
    except (asyncio.IncompleteReadError, asyncio.TimeoutError, asyncio.LimitOverrunError,
            ConnectionError, ValueError, UnicodeDecodeError):
        pass
    except Exception:
        pass
    finally:
        if c is not None:
            leave(c, "The driver disconnected.")
            match_leave(c)
            clients.pop(c.id, None)
            c.closed = True
            if c.talking:
                c.talking = False
                for m in clients.values():
                    m.send({"t": "v", "id": c.id, "from": c.name, "on": 0})
            if c.named:
                broadcast_who()
        try:
            writer.close()
        except Exception:
            pass


async def main(host, port):
    server = await asyncio.start_server(on_connect, host, port, limit=2 ** 16)
    print("Bus trip server running: http://localhost:%d  (Ctrl+C to stop)" % port, flush=True)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8000")))
    a = ap.parse_args()
    try:
        asyncio.run(main(a.host, a.port))
    except KeyboardInterrupt:
        pass
