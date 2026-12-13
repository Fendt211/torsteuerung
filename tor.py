#!/usr/bin/env python3
"""
Torsteuerung – Handsender als Web-App.

Der Raspberry Pi drückt über Relais die Tasten eines echten Handsenders:
  Taste 1 (Tor 1) = GPIO 4, Taste 2 (Tor 2) = GPIO 17,
  Hoch = GPIO 18, Stopp = GPIO 27, Runter = GPIO 22.
Relais schalten bei LOW (aktiv-low), jede Taste wird 1 Sekunde gedrückt.

Bedienung im Browser (wie der Handsender) oder per iPhone-Kurzbefehl mit persönlichem Schlüssel.
Start:  gunicorn -w 1 --threads 8 tor:app   (genau EIN Prozess, weil er die GPIOs besitzt)
"""
import base64, datetime, hashlib, hmac, ipaddress, os, re, secrets, sqlite3, sys, threading, time
from collections import deque
from urllib.parse import urlsplit
from flask import Flask, request, session, redirect, g, jsonify, abort, render_template_string, Response
from werkzeug.security import generate_password_hash, check_password_hash

VERSION = "2026.12.13-5"
UPDATE_STANDARD = "https://raw.githubusercontent.com/Fendt211/torsteuerung/main/tor.py"
HIER = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HIER, "tor.db")
CERT, KEY = os.path.join(HIER, "cert.pem"), os.path.join(HIER, "key.pem")

# ---------- Verdrahtung ----------
TORE = {1: 4, 2: 17}                                   # Taste am Handsender -> GPIO
TASTEN = {"auf": 18, "stop": 27, "zu": 22}
DRUECKEN = 1.0                                         # Sekunden je Tastendruck
PAUSE = 0.5                                            # zwischen zwei Tasten
WAHL_GILT = 60                                         # so lange merkt sich der Handsender die gewählte Taste (s)
FAKTOR = float(os.environ.get("TOR_ZEITFAKTOR", "1"))   # nur für Tests (z. B. 0.01)

app = Flask(__name__)
app.config.update(DEBUG=False, PROPAGATE_EXCEPTIONS=False, MAX_CONTENT_LENGTH=64 * 1024,
                  SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax",
                  SESSION_COOKIE_SECURE=os.path.exists(CERT) and os.path.exists(KEY),
                  PERMANENT_SESSION_LIFETIME=datetime.timedelta(days=90))

# ---------- Passwörter: Argon2id, sonst scrypt ----------
try:
    from argon2 import PasswordHasher as _A2
    _ARGON2 = _A2()
except Exception:
    _ARGON2 = None

def pw_hash(pw):
    if _ARGON2:
        return _ARGON2.hash(pw)
    try:
        return generate_password_hash(pw, method="scrypt")
    except Exception:
        return generate_password_hash(pw, method="pbkdf2:sha256:600000")

def pw_ok(h, pw):
    if not h or not pw:
        return False
    if h.startswith("$argon2"):
        try:
            return bool(_ARGON2) and _ARGON2.verify(h, pw)
        except Exception:
            return False
    try:
        return check_password_hash(h, pw)
    except Exception:
        return False

def schluessel_hash(s):
    return hashlib.sha256(s.encode()).hexdigest()

# ---------- Datenbank ----------
def db():
    if "db" not in g:
        g.db = sqlite3.connect(DB, timeout=10)
        g.db.row_factory = sqlite3.Row
    return g.db

@app.teardown_appcontext
def _zu(e):
    d = g.pop("db", None)
    if d:
        d.close()

def init_db():
    c = sqlite3.connect(DB)
    c.executescript("""
    CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
    CREATE TABLE IF NOT EXISTS benutzer(id INTEGER PRIMARY KEY, name TEXT UNIQUE COLLATE NOCASE, pw_hash TEXT,
        admin INT DEFAULT 0, ablaeufe INT DEFAULT 0, sitzung INT DEFAULT 0, schluessel TEXT, schluessel_tip TEXT);
    CREATE TABLE IF NOT EXISTS login_fehler(ip TEXT, name TEXT, zeit REAL);
    CREATE TABLE IF NOT EXISTS protokoll(id INTEGER PRIMARY KEY, zeit TEXT, wer TEXT, was TEXT, ok INT);
    CREATE TABLE IF NOT EXISTS gast(id INTEGER PRIMARY KEY, name TEXT, token TEXT UNIQUE, tore TEXT, bis REAL,
        von TEXT, erstellt TEXT, widerrufen INT DEFAULT 0, benutzt INT DEFAULT 0);
    """)
    if "gaeste" not in [r[1] for r in c.execute("PRAGMA table_info(benutzer)")]:
        c.execute("ALTER TABLE benutzer ADD COLUMN gaeste INT DEFAULT 0")     # darf Gastzugänge vergeben
    c.commit()
    c.close()
    for pfad in (DB, KEY, os.path.join(HIER, ".env")):
        try:
            if os.path.exists(pfad):
                os.chmod(pfad, 0o600)
        except OSError:
            pass

def meta_get(k, standard=""):
    r = sqlite3.connect(DB).execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    return r[0] if r else standard

def meta_set(k, v):
    c = sqlite3.connect(DB)
    c.execute("INSERT OR REPLACE INTO meta VALUES(?,?)", (k, str(v)))
    c.commit()
    c.close()

def geheimer_schluessel():
    if len(os.environ.get("TOR_SECRET_KEY", "")) >= 32:
        return os.environ["TOR_SECRET_KEY"]
    s = meta_get("secret")
    if not s:
        s = secrets.token_hex(32)
        meta_set("secret", s)
    return s

def protokoll(wer, was, ok=True):
    c = sqlite3.connect(DB)
    c.execute("INSERT INTO protokoll(zeit,wer,was,ok) VALUES(?,?,?,?)",
              (datetime.datetime.now().strftime("%d.%m.%Y %H:%M:%S"), wer, was, 1 if ok else 0))
    c.execute("DELETE FROM protokoll WHERE id NOT IN (SELECT id FROM protokoll ORDER BY id DESC LIMIT 1000)")
    c.commit()
    c.close()

def zeiten():
    try:
        pkw = min(max(int(meta_get("pkw_s", "15")), 3), 60)
        auto = min(max(int(meta_get("auto_min", "3")), 1), 30)
    except ValueError:
        pkw, auto = 15, 3
    return pkw, auto

# ---------- Relais ----------
class Relais:
    """Schaltet die GPIOs (aktiv-low). Ohne gpiozero (z. B. am PC) läuft ein Simulationsmodus."""
    def __init__(self):
        self.log = deque(maxlen=200)
        self.sim = os.environ.get("TOR_SIMULATION") == "1"
        self.pins = {}
        self.fehler = ""
        if not self.sim:
            try:
                from gpiozero import OutputDevice
                for pin in list(TORE.values()) + list(TASTEN.values()):
                    self.pins[pin] = OutputDevice(pin, active_high=False, initial_value=False)
            except Exception as e:          # kein stiller Simulationsmodus: Fehler anzeigen statt „geklappt“
                self.fehler = str(e)
                print("GPIO nicht verfügbar:", e, file=sys.stderr)

    def druecken(self, pin):
        if self.fehler:
            raise RuntimeError("GPIO nicht verfügbar: " + self.fehler)
        self.log.append((time.monotonic(), pin, "an"))
        if not self.sim:
            self.pins[pin].on()
        try:
            time.sleep(DRUECKEN * FAKTOR)
        finally:
            if not self.sim:
                self.pins[pin].off()
            self.log.append((time.monotonic(), pin, "aus"))

class Steuerung:
    """Eine Taste nach der anderen. Ein neuer Befehl bricht einen laufenden Ablauf (PKW/Automatik) ab."""
    def __init__(self):
        self.relais = Relais()
        self.sperre = threading.Lock()
        self.abbruch = threading.Event()
        self.ablauf = None              # laufender Ablauf-Thread
        self.ablauf_name = ""
        self.gewaehlt = (None, 0.0)     # (Tor, Zeitpunkt) – was am Handsender gerade gewählt ist

    def _waehlen(self, tor):
        if self.gewaehlt[0] != tor or time.monotonic() - self.gewaehlt[1] > WAHL_GILT * FAKTOR:
            self.relais.druecken(TORE[tor])
            time.sleep(PAUSE * FAKTOR)
        self.gewaehlt = (tor, time.monotonic())

    def ablauf_stoppen(self):
        if self.ablauf and self.ablauf.is_alive():
            self.abbruch.set()
            self.ablauf.join(timeout=10)
        self.abbruch.clear()

    def waehlen(self, tor):
        self.ablauf_stoppen()
        with self.sperre:
            self.relais.druecken(TORE[tor])
            self.gewaehlt = (tor, time.monotonic())

    def fahren(self, tor, aktion):
        self.ablauf_stoppen()
        with self.sperre:
            self._waehlen(tor)
            self.relais.druecken(TASTEN[aktion])
            self.gewaehlt = (tor, time.monotonic())

    def starte_ablauf(self, name, wer):
        self.ablauf_stoppen()
        pkw, auto = zeiten()
        if name == "pkw":
            schritte = [("fahren", 1, "auf"), ("warten", pkw), ("fahren", 1, "stop")]
        else:   # automatik
            schritte = [("fahren", 1, "auf"), ("warten", pkw), ("fahren", 1, "stop"),
                        ("warten", auto * 60), ("fahren", 1, "zu")]

        def lauf():
            for s in schritte:
                if s[0] == "warten":
                    if self.abbruch.wait(s[1] * FAKTOR):
                        protokoll(wer, f"Ablauf „{NAMEN[name]}“ abgebrochen", False)
                        return
                else:
                    with self.sperre:
                        if self.abbruch.is_set():
                            return
                        self._waehlen(s[1])
                        self.relais.druecken(TASTEN[s[2]])
            self.ablauf_name = ""

        self.ablauf_name = name
        self.ablauf = threading.Thread(target=lauf, daemon=True)
        self.ablauf.start()

NAMEN = {"auf": "Hoch", "stop": "Stopp", "zu": "Runter", "pkw": "PKW", "automatik": "Tor 1 Automatik"}
_steuerung = None
def steuerung():
    global _steuerung
    if _steuerung is None:
        _steuerung = Steuerung()
    return _steuerung

# ---------- Sicherheit ----------
def ip_privat(ip):
    try:
        a = ipaddress.ip_address(ip)
        if getattr(a, "ipv4_mapped", None):
            a = a.ipv4_mapped
        return a.is_private or a.is_loopback or a.is_link_local
    except ValueError:
        return False

_BREMSE, _BREMSE_SPERRE = {}, threading.Lock()
def zu_viele(k, anzahl, sekunden):
    jetzt = time.monotonic()
    with _BREMSE_SPERRE:
        q = _BREMSE.setdefault(k, deque())
        while q and q[0] < jetzt - sekunden:
            q.popleft()
        if len(q) >= anzahl:
            return True
        q.append(jetzt)
        if len(_BREMSE) > 5000:
            for kk in [kk for kk, v in _BREMSE.items() if not v or v[-1] < jetzt - 600]:
                _BREMSE.pop(kk, None)
        return False

def fehlversuche(ip, name=None):
    """Sperre: 10 Fehlversuche je IP oder 5 je Name in 15 Minuten."""
    d = db()
    d.execute("DELETE FROM login_fehler WHERE zeit < ?", (time.time() - 900,))
    d.commit()
    n_ip = d.execute("SELECT COUNT(*) FROM login_fehler WHERE ip=?", (ip,)).fetchone()[0]
    n_name = d.execute("SELECT COUNT(*) FROM login_fehler WHERE name=?", (name.lower(),)).fetchone()[0] if name else 0
    return n_ip >= 10 or n_name >= 5

def fehler_merken(ip, name=""):
    db().execute("INSERT INTO login_fehler(ip,name,zeit) VALUES(?,?,?)", (ip, (name or "").lower(), time.time()))
    db().commit()

def benutzer_aktuell():
    uid = session.get("uid")
    if not uid:
        return None
    u = db().execute("SELECT * FROM benutzer WHERE id=?", (uid,)).fetchone()
    if not u or session.get("sv", -1) != (u["sitzung"] or 0):
        return None
    return u

def anmelden(u):
    session.clear()
    session.permanent = True
    session["uid"], session["sv"] = u["id"], u["sitzung"] or 0

def sitzungen_beenden(uid):
    db().execute("UPDATE benutzer SET sitzung=COALESCE(sitzung,0)+1 WHERE id=?", (uid,))

def seite(titel, inhalt, code=200):
    return render_template_string(RAHMEN, titel=titel, inhalt=inhalt), code

@app.before_request
def schutz():
    ip = request.remote_addr or "?"
    if not request.is_secure and not ip_privat(ip) and os.environ.get("TOR_HTTP_ERLAUBT") != "1":
        return seite("Nur über https", "<p>Von unterwegs geht die Torsteuerung nur verschlüsselt.</p>", 403)
    if zu_viele(("alle", ip), 300, 60) or (request.method == "POST" and zu_viele(("post", ip), 60, 60)):
        return seite("Zu viele Anfragen", "<p>Bitte kurz warten.</p>", 429)
    if request.method == "POST" and request.endpoint != "api_fahren":
        herkunft = request.headers.get("Origin") or request.headers.get("Referer")
        if herkunft and herkunft != "null" and urlsplit(herkunft).netloc != request.host:
            return seite("Nicht erlaubt", "<p>Diese Anfrage kam nicht von der App selbst.</p>", 403)
    for k in request.form.keys():
        for v in request.form.getlist(k):
            if len(v) > 300 or "\x00" in v:
                return seite("Eingabe prüfen", "<p>Eine Eingabe ist zu lang oder ungültig.</p>", 400)
    g.user = None
    if request.endpoint in ("login", "einrichten", "icon", "manifest", "api_fahren", "logout", "gast_seite", "gast_tor"):
        return
    g.user = benutzer_aktuell()
    if not g.user:
        if request.path.startswith("/tor/"):
            return jsonify(ok=False, fehler="Bitte neu anmelden."), 401
        return redirect("/login")

@app.after_request
def kopfzeilen(r):
    r.headers.setdefault("X-Frame-Options", "DENY")
    r.headers.setdefault("X-Content-Type-Options", "nosniff")
    r.headers.setdefault("Referrer-Policy", "same-origin")
    r.headers.setdefault("Permissions-Policy", "camera=(), microphone=(), geolocation=(), payment=(), usb=()")
    r.headers.setdefault("Cross-Origin-Opener-Policy", "same-origin")
    r.headers.setdefault("Content-Security-Policy",
        "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; "
        "connect-src 'self'; object-src 'none'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'")
    if request.endpoint not in ("icon", "manifest"):
        r.headers.setdefault("Cache-Control", "no-store")
    if request.is_secure:
        r.headers.setdefault("Strict-Transport-Security", "max-age=31536000")
    return r

for _code, _titel, _text in ((400, "Ungültige Anfrage", "Bitte noch einmal versuchen."),
                             (403, "Nicht erlaubt", "Dafür fehlt dir die Berechtigung."),
                             (404, "Nicht gefunden", "Diese Seite gibt es nicht."),
                             (405, "Nicht erlaubt", "So geht das nicht."),
                             (413, "Zu groß", "Die Anfrage ist zu groß."),
                             (500, "Fehler", "Da ist etwas schiefgegangen.")):
    app.register_error_handler(_code, (lambda t, x, c: lambda e: seite(t, f"<p>{x}</p>", c))(_titel, _text, _code))

# ---------- Aussehen ----------
RAHMEN = """<!doctype html><html lang="de"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="apple-mobile-web-app-capable" content="yes"><meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="theme-color" content="#16191b">
<link rel="manifest" href="/manifest.webmanifest"><link rel="apple-touch-icon" href="/icon.png">
<title>{{ titel }}</title>
<style>
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
body{margin:0;min-height:100vh;background:radial-gradient(ellipse at 50% 0%,#2b3236,#121516 70%);color:#e9edee;
 font:16px/1.45 -apple-system,system-ui,"Segoe UI",sans-serif;padding:env(safe-area-inset-top) 16px calc(24px + env(safe-area-inset-bottom))}
a{color:#7fd49a}
.seite{max-width:520px;margin:0 auto;padding-top:18px}
h1{font-size:24px;margin:10px 0 14px}
.box{background:#1e2427;border:1px solid #2f383c;border-radius:16px;padding:16px;margin:12px 0}
label{display:block;font-size:14px;color:#a9b4b8;margin:10px 0 4px}
input,select{width:100%;font-size:16px;padding:12px;border-radius:10px;border:1px solid #3a4549;background:#121718;color:#fff}
button,.btn{display:inline-block;font:600 16px system-ui,sans-serif;padding:12px 16px;border-radius:10px;border:0;
 background:#2f7d4c;color:#fff;text-decoration:none;cursor:pointer;min-height:44px}
.btn.grau,button.grau{background:#3a4549}.btn.rot,button.rot{background:#a33a30}
.zeile{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.muted{color:#93a0a5;font-size:14px}.fehler{color:#ff8a80}.ok{color:#7fd49a}
table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:6px 4px;border-bottom:1px solid #2f383c;text-align:left;vertical-align:top}
code{background:#121718;padding:2px 6px;border-radius:6px;word-break:break-all}
</style></head><body><div class="seite">{{ inhalt|safe }}</div>
<script>
/* Wie in der Maschinen-App: Formulare im Hintergrund abschicken und nur den Inhalt austauschen –
   die Seite bleibt an ihrer Stelle, nichts springt. Geht etwas schief, wird ganz normal abgeschickt. */
(function(){
  if (!window.fetch || !window.DOMParser || window.__ohneNeuladen) return;
  window.__ohneNeuladen = true;
  document.addEventListener('submit', function(e){
    var f = e.target, sub = e.submitter;
    if (e.defaultPrevented || f.dataset.normal !== undefined || (f.method || '').toLowerCase() !== 'post') return;
    var ziel = new URL(f.getAttribute('action') || location.href, location.href);
    if (ziel.origin !== location.origin || ziel.pathname === '/login' || ziel.pathname === '/einrichten') return;
    e.preventDefault();
    var daten = new FormData(f);
    if (sub && sub.name) daten.append(sub.name, sub.value);
    var knoepfe = f.querySelectorAll('button'); knoepfe.forEach(function(b){ b.disabled = true; });
    var normal = function(){ knoepfe.forEach(function(b){ b.disabled = false; }); f.dataset.normal = ''; HTMLFormElement.prototype.submit.call(f); };
    fetch(ziel.href, {method: 'POST', body: daten, credentials: 'same-origin'}).then(function(r){
      var url = new URL(r.url || ziel.href);
      if (url.pathname !== location.pathname) { location.assign(r.url); return; }
      if ((r.headers.get('Content-Type') || '').indexOf('text/html') < 0) throw 0;
      return r.text().then(function(html){
        var neu = new DOMParser().parseFromString(html, 'text/html'), alt = document.querySelector('.seite'), inhalt = neu.querySelector('.seite');
        if (!alt || !inhalt) throw 0;
        var y = window.scrollY;
        alt.innerHTML = inhalt.innerHTML;
        alt.querySelectorAll('script').forEach(function(a){ var b = document.createElement('script'); b.textContent = a.textContent; a.replaceWith(b); });
        window.scrollTo(0, y);
        var m = alt.querySelector('.ok, .fehler');
        if (m) { var rr = m.getBoundingClientRect(); if (rr.top < 0 || rr.bottom > innerHeight) m.scrollIntoView({block: 'center'}); }
      });
    }).catch(normal);
  });
})();
</script></body></html>"""

FERNBEDIENUNG = """
<style>
.fb{--k:min(19vw,84px);position:relative;margin:6px auto 0;width:calc(var(--k)*4.3);padding:calc(var(--k)*.34) calc(var(--k)*.26) calc(var(--k)*.3);
 border-radius:calc(var(--k)*1.15) calc(var(--k)*1.15) calc(var(--k)*1.7) calc(var(--k)*1.7)/calc(var(--k)*1.05) calc(var(--k)*1.05) calc(var(--k)*1.4) calc(var(--k)*1.4);
 background:radial-gradient(120% 70% at 50% 8%,#3a3d3f,#161819 55%,#0a0b0c);
 box-shadow:0 22px 50px rgba(0,0,0,.65),inset 0 2px 1px rgba(255,255,255,.12),inset 0 -8px 16px rgba(0,0,0,.7)}
.fb::before,.fb::after{content:"";position:absolute;top:24%;height:56%;width:calc(var(--k)*.09);border-radius:4px;
 background:repeating-linear-gradient(#0c0d0e 0 calc(var(--k)*.33),#2b2e30 calc(var(--k)*.33) calc(var(--k)*.37),#0c0d0e calc(var(--k)*.37) calc(var(--k)*.38))}
.fb::before{left:calc(var(--k)*.06)}.fb::after{right:calc(var(--k)*.06)}
.kerbe{position:absolute;left:50%;top:calc(var(--k)*.17);transform:translateX(-50%);width:34%;height:calc(var(--k)*.3);
 background:linear-gradient(#050606,#151718);clip-path:polygon(0 0,100% 0,86% 100%,14% 100%);border-radius:4px}
.feld{position:relative;background:linear-gradient(175deg,#62686c,#4d5357 60%,#464c50);border-radius:calc(var(--k)*.95) calc(var(--k)*.95) calc(var(--k)*1.25) calc(var(--k)*1.25);
 padding:calc(var(--k)*.42) calc(var(--k)*.24) calc(var(--k)*.38);box-shadow:inset 0 2px 3px rgba(255,255,255,.14),inset 0 -4px 8px rgba(0,0,0,.35),0 0 0 2px #0b0c0d}
.led{width:calc(var(--k)*.13);height:calc(var(--k)*.13);margin:0 auto calc(var(--k)*.2);border-radius:50%;
 background:radial-gradient(circle at 35% 35%,#4a1d1a,#240c0b);box-shadow:inset 0 1px 2px rgba(0,0,0,.6);transition:background .08s,box-shadow .08s}
.led.gruen{background:radial-gradient(circle at 35% 35%,#e0ffe7,#34d158);box-shadow:0 0 12px 4px rgba(52,209,88,.75)}
.led.rot{background:radial-gradient(circle at 35% 35%,#ffd6d2,#ff3b30);box-shadow:0 0 12px 4px rgba(255,59,48,.8)}
.reihe{display:flex;justify-content:center;gap:calc(var(--k)*.16);margin:calc(var(--k)*.13) 0}
.t{width:var(--k);height:var(--k);border-radius:50%;padding:0;cursor:pointer;color:#f4f4f4;display:flex;align-items:center;justify-content:center;
 font:700 calc(var(--k)*.44)/1 system-ui,-apple-system,sans-serif;border:calc(var(--k)*.045) solid #141617;
 background:radial-gradient(circle at 42% 30%,#4a4e51,#232628 45%,#0e1011 80%);
 box-shadow:0 0 0 calc(var(--k)*.04) #3b4044,0 4px 0 #08090a,0 7px 12px rgba(0,0,0,.45),inset 0 2px 2px rgba(255,255,255,.16);transition:transform .06s,box-shadow .06s}
.t:active,.t.blitz{transform:translateY(3px);box-shadow:0 0 0 calc(var(--k)*.04) #3b4044,0 1px 0 #08090a,0 2px 5px rgba(0,0,0,.45),inset 0 2px 4px rgba(0,0,0,.5)}
.t svg{width:46%;height:46%}
.t[data-ablauf] svg{width:60%;height:60%}
.t.stop{border-color:#5a0f0a;background:radial-gradient(circle at 42% 30%,#ff7a6c,#e52a1f 45%,#9e140c 85%);
 box-shadow:0 0 0 calc(var(--k)*.04) #3b4044,0 4px 0 #5e0d07,0 0 16px rgba(255,60,40,.45),inset 0 2px 3px rgba(255,255,255,.3)}
.t.stop .ring{display:block;width:48%;height:48%;border:calc(var(--k)*.055) solid #fde9e7;border-radius:50%}
.t.gewaehlt{box-shadow:0 0 0 calc(var(--k)*.05) #34d158,0 4px 0 #08090a,0 0 18px rgba(52,209,88,.55),inset 0 2px 2px rgba(255,255,255,.16)}
.schild{margin:calc(var(--k)*.3) auto 0;width:62%;height:calc(var(--k)*.62);border-radius:calc(var(--k)*.4) calc(var(--k)*.4) 50% 50%/calc(var(--k)*.35) calc(var(--k)*.35) 60% 60%;
 background:linear-gradient(#7b8286,#575d61);display:flex;align-items:center;justify-content:center;color:#2a2f32;
 font:800 calc(var(--k)*.2)/1 system-ui,sans-serif;letter-spacing:.14em;box-shadow:inset 0 2px 2px rgba(255,255,255,.35),inset 0 -3px 5px rgba(0,0,0,.35),0 0 0 2px #0b0c0d}
.status{text-align:center;min-height:24px;margin:14px 0 4px;color:#a9b4b8;font-size:15px}
.unten{display:flex;justify-content:space-between;margin-top:22px;font-size:14px}
.unten a{color:#93a0a5;text-decoration:none;padding:8px}
</style>
<div class="fb">
  <div class="kerbe"></div>
  <div class="feld">
    <div class="led" id="led"></div>
    <div class="reihe">
      <button class="t" data-aktion="auf" aria-label="Hoch"><svg viewBox="0 0 24 24"><path d="M12 3l7.5 9H15v9H9v-9H4.5z" fill="#fff"/></svg></button>
      <button class="t stop" data-aktion="stop" aria-label="Stopp"><span class="ring"></span></button>
      <button class="t" data-aktion="zu" aria-label="Runter"><svg viewBox="0 0 24 24"><path d="M12 21l-7.5-9H9V3h6v9h4.5z" fill="#fff"/></svg></button>
    </div>
    <div class="reihe">
      {% for t in tore %}<button class="t" data-tor="{{ t }}" aria-label="Tor {{ t }}">{{ t }}</button>{% endfor %}
    </div>
    {% if ablaeufe %}<div class="reihe">
      <button class="t" data-ablauf="pkw" aria-label="PKW"><svg viewBox="0 0 24 24"><path fill="#fff" d="M5.2 10.2l1.5-4.1C7 5.4 7.6 5 8.4 5h7.2c.8 0 1.4.4 1.7 1.1l1.5 4.1c1 .3 1.7 1.2 1.7 2.3V17c0 .6-.4 1-1 1h-1v1.2c0 .5-.4.8-.8.8h-1.4c-.5 0-.8-.3-.8-.8V18H7.5v1.2c0 .5-.4.8-.8.8H5.3c-.5 0-.8-.3-.8-.8V18h-1c-.6 0-1-.4-1-1v-4.5c0-1.1.7-2 1.7-2.3zm2.1-.2h9.4l-1.1-3.1c-.1-.3-.4-.4-.6-.4H9c-.3 0-.5.2-.6.4zM6.5 15.3c.8 0 1.4-.6 1.4-1.4s-.6-1.4-1.4-1.4-1.4.6-1.4 1.4.6 1.4 1.4 1.4zm11 0c.8 0 1.4-.6 1.4-1.4s-.6-1.4-1.4-1.4-1.4.6-1.4 1.4.6 1.4 1.4 1.4z"/></svg></button>
      <button class="t" data-ablauf="automatik" aria-label="Tor 1 Automatik"><svg viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M20 12a8 8 0 0 1-13.7 5.6M4 12a8 8 0 0 1 13.7-5.6"/><path d="M17.7 3v3.6h-3.6M6.3 21v-3.6h3.6"/><circle cx="12" cy="12" r="2.2"/><path d="M12 7.6v1.4M12 15v1.4M7.6 12h1.4M15 12h1.4M8.9 8.9l1 1M14.1 14.1l1 1M8.9 15.1l1-1M14.1 9.9l1-1"/></svg></button>
    </div>{% endif %}
  </div>
  <div class="schild">{{ schild }}</div>
</div>
<div class="status" id="status">{{ hinweis }}</div>
{% if gast %}<p class="muted" style="text-align:center">Gastzugang „{{ gast }}“ · gültig bis {{ bis }}</p>
{% else %}{% if update_neu %}<p style="text-align:center"><a href="/verwaltung" style="background:#e3b341;color:#1a1a1a;padding:4px 10px;border-radius:12px;text-decoration:none;font-size:14px">⬆︎ Update verfügbar</a></p>{% endif %}<div class="unten"><a href="/konto">Mein Konto</a>{% if gaeste %}<a href="/gaeste">Gäste</a>{% endif %}{% if admin %}<a href="/verwaltung">Verwaltung</a>{% endif %}<a href="/logout">Abmelden</a></div>{% endif %}
<script>
{
const led = document.getElementById('led'), status = document.getElementById('status');
let gewaehlt = null, wahlZeit = 0, uhr = null, warte = false;
const WAHL_GILT = 60000, BASIS = {{ basis|tojson }}, HINWEIS = {{ hinweis|tojson }};
const aus = () => { clearInterval(uhr); clearTimeout(uhr); led.className = 'led'; };
const an = (f) => { aus(); led.className = 'led ' + f; };
const blinken = (f, mal, ms, danach) => { aus(); let n = 0; uhr = setInterval(() => {
  led.className = n % 2 ? 'led' : 'led ' + f; if (++n >= mal * 2) { aus(); if (danach) danach(); } }, ms); };
const dauerBlinken = () => { aus(); let n = 0; uhr = setInterval(() => { led.className = n++ % 2 ? 'led' : 'led gruen'; }, 140); };
const wahlZeigen = () => { document.querySelectorAll('[data-tor]').forEach(b => b.classList.toggle('gewaehlt', +b.dataset.tor === gewaehlt));
  if (gewaehlt) an('gruen'); else aus(); };
const vibrieren = (ms) => { try { navigator.vibrate && navigator.vibrate(ms); } catch (e) {} };
const blitz = (b) => { b.classList.add('blitz'); setTimeout(() => b.classList.remove('blitz'), 250); };
async function senden(url, daten) {
  const r = await fetch(url, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(daten), credentials: 'same-origin'});
  let j = {}; try { j = await r.json(); } catch (e) {}
  if (r.status === 401 && BASIS === '/tor') { location.href = '/login'; }
  if (!r.ok || !j.ok) throw new Error(j.fehler || 'Keine Verbindung zur Steuerung');
  return j;
}
document.querySelectorAll('[data-tor]').forEach(b => b.addEventListener('click', async () => {
  if (warte) return; warte = true; vibrieren(15); blitz(b);
  const tor = +b.dataset.tor; dauerBlinken(); status.textContent = 'Tor ' + tor + ' wird gewählt …';
  try { await senden(BASIS + '/waehlen', {tor}); gewaehlt = tor; wahlZeit = Date.now(); wahlZeigen(); status.textContent = 'Tor ' + tor + ' gewählt';
  } catch (e) { gewaehlt = null; blinken('rot', 4, 120, wahlZeigen); status.textContent = e.message; }
  warte = false;
}));
document.querySelectorAll('[data-aktion]').forEach(b => b.addEventListener('click', async () => {
  if (warte) return; vibrieren(15); blitz(b);
  if (!gewaehlt || Date.now() - wahlZeit > WAHL_GILT) { gewaehlt = null; wahlZeigen(); blinken('rot', 2, 150); status.textContent = HINWEIS; return; }
  warte = true; dauerBlinken(); const name = b.getAttribute('aria-label');
  status.textContent = 'Tor ' + gewaehlt + ': ' + name + ' …';
  try { await senden(BASIS + '/fahren', {tor: gewaehlt, aktion: b.dataset.aktion}); wahlZeit = Date.now();
        blinken('gruen', 3, 160, wahlZeigen); status.textContent = 'Tor ' + gewaehlt + ': ' + name + ' ✓'; vibrieren([20, 60, 20]);
  } catch (e) { blinken('rot', 4, 120, wahlZeigen); status.textContent = e.message; vibrieren(200); }
  warte = false;
}));
document.querySelectorAll('[data-ablauf]').forEach(b => b.addEventListener('click', async () => {
  if (warte) return; warte = true; vibrieren(15); blitz(b); dauerBlinken(); status.textContent = b.getAttribute('aria-label') + ' wird gestartet …';
  try { const j = await senden('/tor/ablauf', {ablauf: b.dataset.ablauf}); gewaehlt = 1; wahlZeit = Date.now();
        blinken('gruen', 3, 160, wahlZeigen); status.textContent = j.text;
  } catch (e) { blinken('rot', 4, 120, wahlZeigen); status.textContent = e.message; }
  warte = false;
}));
setInterval(() => { if (gewaehlt && Date.now() - wahlZeit > WAHL_GILT) { gewaehlt = null; wahlZeigen(); status.textContent = HINWEIS; } }, 2000);
}
</script>"""

def esc(s):
    return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            .replace('"', "&quot;").replace("'", "&#39;"))

# ---------- Seiten ----------
@app.route("/")
def start():
    inhalt = render_template_string(FERNBEDIENUNG, schild=meta_get("schild", "TOR"), basis="/tor", tore=list(TORE),
                                    hinweis="Tor wählen: 1 oder 2", gast=None,
                                    ablaeufe=bool(g.user["ablaeufe"] or g.user["admin"]), admin=bool(g.user["admin"]),
                                    gaeste=bool(g.user["gaeste"] or g.user["admin"]),
                                    update_neu=bool(g.user["admin"] and meta_get("update_neu")))
    return seite("Tor", inhalt)

def json_eingabe():
    d = request.get_json(silent=True)
    return d if isinstance(d, dict) else {}

def tor_aus(d):
    try:
        t = int(d.get("tor"))
    except (TypeError, ValueError):
        return None
    return t if t in TORE else None

@app.route("/tor/waehlen", methods=["POST"])
def tor_waehlen():
    tor = tor_aus(json_eingabe())
    if not tor:
        return jsonify(ok=False, fehler="Unbekanntes Tor."), 400
    try:
        steuerung().waehlen(tor)
    except Exception:
        protokoll(g.user["name"], f"Tor {tor} wählen", False)
        return jsonify(ok=False, fehler="Steuerung antwortet nicht."), 500
    return jsonify(ok=True)

@app.route("/tor/fahren", methods=["POST"])
def tor_fahren():
    d = json_eingabe()
    tor, aktion = tor_aus(d), d.get("aktion")
    if not tor or aktion not in TASTEN:
        return jsonify(ok=False, fehler="Unbekannter Befehl."), 400
    try:
        steuerung().fahren(tor, aktion)
    except Exception:
        protokoll(g.user["name"], f"Tor {tor}: {NAMEN[aktion]}", False)
        return jsonify(ok=False, fehler="Steuerung antwortet nicht."), 500
    protokoll(g.user["name"], f"Tor {tor}: {NAMEN[aktion]}")
    return jsonify(ok=True)

def ablauf_starten(name, wer):
    steuerung().starte_ablauf(name, wer)
    protokoll(wer, f"Ablauf „{NAMEN[name]}“ gestartet")
    pkw, auto = zeiten()
    return (f"PKW: Tor 1 öffnet, Stopp nach {pkw} s" if name == "pkw"
            else f"Automatik: Tor 1 öffnet, schließt nach {auto} min wieder")

@app.route("/tor/ablauf", methods=["POST"])
def tor_ablauf():
    name = json_eingabe().get("ablauf")
    if name not in ("pkw", "automatik"):
        return jsonify(ok=False, fehler="Unbekannter Ablauf."), 400
    if not (g.user["ablaeufe"] or g.user["admin"]):
        return jsonify(ok=False, fehler="Dafür hast du keine Freigabe."), 403
    return jsonify(ok=True, text=ablauf_starten(name, g.user["name"]))

# ---------- Kurzbefehle (iPhone) ----------
@app.route("/api/fahren", methods=["POST"])
def api_fahren():
    """Für iPhone-Kurzbefehle: POST mit Feldern tor + aktion (auf/stop/zu) oder ablauf (pkw/automatik)
    und dem persönlichen Schlüssel im Header X-Tor-Schluessel (oder Feld schluessel)."""
    ip = request.remote_addr or "?"
    d = request.get_json(silent=True) if request.is_json else request.form
    d = d if hasattr(d, "get") else {}
    s = (request.headers.get("X-Tor-Schluessel") or d.get("schluessel") or "").strip()
    if fehlversuche(ip):
        return jsonify(ok=False, fehler="Zu viele Fehlversuche. Bitte 15 Minuten warten."), 429
    u = db().execute("SELECT * FROM benutzer WHERE schluessel=?", (schluessel_hash(s),)).fetchone() if len(s) >= 20 else None
    if not u:
        fehler_merken(ip, "api")
        time.sleep(1)
        return jsonify(ok=False, fehler="Schlüssel ungültig."), 403
    ablauf = d.get("ablauf")
    if ablauf:
        if ablauf not in ("pkw", "automatik"):
            return jsonify(ok=False, fehler="Unbekannter Ablauf."), 400
        if not (u["ablaeufe"] or u["admin"]):
            return jsonify(ok=False, fehler="Dafür hast du keine Freigabe."), 403
        return jsonify(ok=True, text=ablauf_starten(ablauf, u["name"] + " (Kurzbefehl)"))
    tor, aktion = tor_aus(d), d.get("aktion")
    if not tor or aktion not in TASTEN:
        return jsonify(ok=False, fehler="tor (1 oder 2) und aktion (auf, stop, zu) angeben."), 400
    try:
        steuerung().fahren(tor, aktion)
    except Exception:
        protokoll(u["name"] + " (Kurzbefehl)", f"Tor {tor}: {NAMEN[aktion]}", False)
        return jsonify(ok=False, fehler="Steuerung antwortet nicht."), 500
    protokoll(u["name"] + " (Kurzbefehl)", f"Tor {tor}: {NAMEN[aktion]}")
    return jsonify(ok=True, text=f"Tor {tor}: {NAMEN[aktion]}")

# ---------- Gastzugänge (z. B. für Lieferanten, höchstens 24 Stunden) ----------
def gast_aus(token):
    """Gültigen, nicht widerrufenen Gastzugang zum Link-Token holen – sonst None."""
    if not token or len(token) < 20 or len(token) > 100:
        return None
    gz = db().execute("SELECT * FROM gast WHERE token=?", (schluessel_hash(token),)).fetchone()
    if not gz or gz["widerrufen"] or gz["bis"] < time.time():
        return None
    return gz

def gast_fehler(ip):
    fehler_merken(ip, "gast")
    time.sleep(1)

@app.route("/g/<token>")
def gast_seite(token):
    ip = request.remote_addr or "?"
    if fehlversuche(ip):
        return seite("Gesperrt", "<p>Zu viele Fehlversuche. Bitte 15 Minuten warten.</p>", 429)
    gz = gast_aus(token)
    if not gz:
        gast_fehler(ip)
        return seite("Link abgelaufen", "<h1>Link nicht mehr gültig</h1><p>Dieser Gastzugang ist abgelaufen oder wurde zurückgezogen.</p>", 403)
    tore = [int(t) for t in gz["tore"].split(",") if t.isdigit() and int(t) in TORE]
    inhalt = render_template_string(FERNBEDIENUNG, schild=meta_get("schild", "TOR"), basis="/g/" + token, tore=tore,
                                    hinweis="Tor wählen: " + " oder ".join(map(str, tore)), gast=gz["name"],
                                    bis=datetime.datetime.fromtimestamp(gz["bis"]).strftime("%d.%m. %H:%M Uhr"),
                                    ablaeufe=False, admin=False, gaeste=False)
    return seite("Tor", inhalt)

@app.route("/g/<token>/<was>", methods=["POST"])
def gast_tor(token, was):
    ip = request.remote_addr or "?"
    if fehlversuche(ip):
        return jsonify(ok=False, fehler="Zu viele Fehlversuche."), 429
    gz = gast_aus(token)
    if not gz:
        gast_fehler(ip)
        return jsonify(ok=False, fehler="Link nicht mehr gültig."), 403
    d = json_eingabe()
    tor = tor_aus(d)
    if not tor or str(tor) not in gz["tore"].split(","):
        return jsonify(ok=False, fehler="Dieses Tor ist für dich nicht freigegeben."), 403
    wer = "Gast: " + gz["name"]
    try:
        if was == "waehlen":
            steuerung().waehlen(tor)
            return jsonify(ok=True)
        if was == "fahren" and d.get("aktion") in TASTEN:
            steuerung().fahren(tor, d["aktion"])
            db().execute("UPDATE gast SET benutzt=benutzt+1 WHERE id=?", (gz["id"],))
            db().commit()
            protokoll(wer, f"Tor {tor}: {NAMEN[d['aktion']]}")
            return jsonify(ok=True)
    except Exception:
        protokoll(wer, f"Tor {tor}", False)
        return jsonify(ok=False, fehler="Steuerung antwortet nicht."), 500
    return jsonify(ok=False, fehler="Unbekannter Befehl."), 400

DAUERN = {"1": "1 Stunde", "2": "2 Stunden", "4": "4 Stunden", "8": "8 Stunden", "12": "12 Stunden", "24": "24 Stunden"}

@app.route("/gaeste", methods=["GET", "POST"])
def gaeste():
    if not (g.user["admin"] or g.user["gaeste"]):
        abort(403)
    meldung, link = "", ""
    if request.method == "POST":
        f, art = request.form, request.form.get("art")
        if art == "neu":
            name = f.get("name", "").strip()
            tore = [t for t in f.getlist("tor") if t.isdigit() and int(t) in TORE]
            if not name or len(name) > 40:
                meldung = "<p class='fehler'>Bitte einen Namen eingeben (z. B. „Lieferant Müller“).</p>"
            elif not tore:
                meldung = "<p class='fehler'>Bitte mindestens ein Tor auswählen.</p>"
            elif f.get("dauer") not in DAUERN:
                meldung = "<p class='fehler'>Bitte eine Dauer wählen.</p>"
            else:
                token = secrets.token_urlsafe(24)
                bis = time.time() + int(f["dauer"]) * 3600
                db().execute("INSERT INTO gast(name,token,tore,bis,von,erstellt) VALUES(?,?,?,?,?,?)",
                             (name, schluessel_hash(token), ",".join(tore), bis, g.user["name"],
                              datetime.datetime.now().strftime("%d.%m.%Y %H:%M")))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{name}“ für Tor {', '.join(tore)} erstellt ({DAUERN[f['dauer']]})")
                link = (meta_get("adresse") or request.host_url.rstrip("/")) + "/g/" + token
        elif art == "widerrufen":
            gz = db().execute("SELECT * FROM gast WHERE id=?", (f.get("gid", ""),)).fetchone()
            if gz:
                db().execute("UPDATE gast SET widerrufen=1 WHERE id=?", (gz["id"],))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{gz['name']}“ zurückgezogen")
                meldung = "<p class='ok'>Zurückgezogen – der Link geht ab sofort nicht mehr.</p>"
    db().execute("DELETE FROM gast WHERE bis < ?", (time.time() - 30 * 86400,))    # alte nach 30 Tagen aufräumen
    db().commit()
    liste = db().execute("SELECT * FROM gast ORDER BY id DESC LIMIT 50").fetchall()
    jetzt = time.time()
    zeilen = ""
    for gz in liste:
        aktiv = not gz["widerrufen"] and gz["bis"] > jetzt
        stand = ("<span class='ok'>aktiv bis " + datetime.datetime.fromtimestamp(gz["bis"]).strftime("%d.%m. %H:%M") + "</span>" if aktiv
                 else "<span class='muted'>zurückgezogen</span>" if gz["widerrufen"] else "<span class='muted'>abgelaufen</span>")
        zeilen += f"""<tr><td><b>{esc(gz['name'])}</b><br><span class="muted">Tor {esc(gz['tore'].replace(',', ', '))} · von {esc(gz['von'])} · {esc(gz['erstellt'])} · {gz['benutzt']}× benutzt</span></td>
<td>{stand}{f'<form method="post" style="margin-top:6px"><input type="hidden" name="art" value="widerrufen"><input type="hidden" name="gid" value="{gz["id"]}"><button class="rot" style="padding:6px 10px;min-height:36px">Zurückziehen</button></form>' if aktiv else ''}</td></tr>"""
    tor_wahl = "".join(f'<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="tor" value="{t}" style="width:auto" {"checked" if t == 1 else ""}> Tor {t}</label>' for t in TORE)
    dauer_wahl = "".join(f'<option value="{k}" {"selected" if k == "8" else ""}>{v}</option>' for k, v in DAUERN.items())
    neu_link = ""
    if link:
        neu_link = f"""<div class="box"><p class="ok"><b>Link erstellt</b> – nur jetzt sichtbar, gleich verschicken:</p>
<p><code id="gl">{esc(link)}</code></p><div class="zeile">
<button type="button" id="teilen">Teilen …</button><button type="button" class="grau" id="kopieren">Kopieren</button></div>
<script>{{const l={json_str(link)};document.getElementById('teilen').onclick=()=>{{if(navigator.share)navigator.share({{title:'Tor',text:'Dein Link zum Tor (zeitlich begrenzt):',url:l}}).catch(()=>{{}});else location.href='https://wa.me/?text='+encodeURIComponent(l);}};
document.getElementById('kopieren').onclick=()=>{{navigator.clipboard&&navigator.clipboard.writeText(l).then(()=>{{document.getElementById('kopieren').textContent='Kopiert';}});}};}}</script></div>"""
    inhalt = f"""<p><a href="/">‹ Zurück</a></p><h1>Gastzugänge</h1>{meldung}{neu_link}
<form method="post" class="box"><b>Neuer Gastzugang</b><input type="hidden" name="art" value="neu">
<label>Für wen?</label><input name="name" placeholder="z. B. Lieferant Müller" maxlength="40" required>
<label>Welche Tore?</label>{tor_wahl}
<label>Wie lange gültig?</label><select name="dauer">{dauer_wahl}</select>
<p class="muted">Der Gast bekommt einen Link und kann damit ohne Anmeldung Hoch, Stopp und Runter drücken – nur für die gewählten Tore und nur so lange wie eingestellt. Jede Benutzung steht im Protokoll.</p>
<p><button>Link erstellen</button></p></form>
<div class="box"><b>Bisherige Gastzugänge</b><table>{zeilen or '<tr><td class="muted">Noch keine.</td></tr>'}</table></div>"""
    return seite("Gäste", inhalt)

def json_str(s):
    import json
    return json.dumps(s).replace("<", "\\u003c")

# ---------- Anmeldung ----------
LOGIN = """<div style="text-align:center;margin-top:8vh"><img src="/icon.png" alt="" width="96" height="96" style="border-radius:22px"></div>
<h1 style="text-align:center">{{ titel }}</h1>
<form method="post" class="box">
{% if fehler %}<p class="fehler">{{ fehler }}</p>{% endif %}
{% if neu %}<p class="muted">Ersten Admin anlegen (Passwort mindestens 10 Zeichen).</p>{% endif %}
<label>Name</label><input name="name" value="{{ name }}" autocomplete="username" autocapitalize="off" required>
<label>Passwort</label><input name="pw" type="password" autocomplete="{{ 'new-password' if neu else 'current-password' }}" required>
{% if neu %}<label>Passwort wiederholen</label><input name="pw2" type="password" autocomplete="new-password" required>{% endif %}
<p><button style="width:100%">{{ 'Admin anlegen' if neu else 'Anmelden' }}</button></p></form>"""

def pw_pruefen(pw, pw2):
    if len(pw) < 10:
        return "Das Passwort muss mindestens 10 Zeichen haben."
    if pw != pw2:
        return "Die Passwörter sind nicht gleich."
    return None

@app.route("/login", methods=["GET", "POST"])
def login():
    if not db().execute("SELECT 1 FROM benutzer").fetchone():
        return redirect("/einrichten")
    fehler, name = None, ""
    if request.method == "POST":
        ip, name, pw = request.remote_addr or "?", request.form.get("name", "").strip(), request.form.get("pw", "")
        if fehlversuche(ip, name):
            fehler = "Zu viele Fehlversuche. Bitte 15 Minuten warten."
        else:
            u = db().execute("SELECT * FROM benutzer WHERE name=?", (name,)).fetchone()
            if u and pw_ok(u["pw_hash"], pw):
                db().execute("DELETE FROM login_fehler WHERE name=?", (name.lower(),))
                db().commit()
                anmelden(u)
                return redirect("/")
            fehler_merken(ip, name)
            time.sleep(1.5)
            fehler = "Name oder Passwort falsch."
    return seite("Anmelden", render_template_string(LOGIN, titel="Torsteuerung", fehler=fehler, name=name, neu=False))

@app.route("/einrichten", methods=["GET", "POST"])
def einrichten():
    if db().execute("SELECT 1 FROM benutzer").fetchone():
        return redirect("/login")
    if not ip_privat(request.remote_addr or ""):      # ersten Admin nur im eigenen Netz anlegen
        return seite("Einrichtung", "<p>Den ersten Admin bitte im eigenen WLAN anlegen.</p>", 403)
    fehler, name = None, ""
    if request.method == "POST":
        name, pw = request.form.get("name", "").strip(), request.form.get("pw", "")
        fehler = ("Bitte einen Namen eingeben (höchstens 40 Zeichen)." if not name or len(name) > 40
                  else pw_pruefen(pw, request.form.get("pw2", "")))
        if not fehler:
            db().execute("INSERT INTO benutzer(name,pw_hash,admin,ablaeufe,gaeste) VALUES(?,?,1,1,1)", (name, pw_hash(pw)))
            db().commit()
            anmelden(db().execute("SELECT * FROM benutzer WHERE name=?", (name,)).fetchone())
            return redirect("/")
    return seite("Einrichten", render_template_string(LOGIN, titel="Torsteuerung einrichten", fehler=fehler, name=name, neu=True))

@app.route("/logout")
def logout():
    session.clear()
    return redirect("/login")

# ---------- Mein Konto: Passwort + Schlüssel für Kurzbefehle ----------
def kurzbefehl_hilfe(schluessel):
    adresse = esc(meta_get("adresse") or request.host_url.rstrip("/"))
    s = esc(schluessel) if schluessel else "DEIN-SCHLÜSSEL"
    return f"""<div class="box"><b>So richtest du den Kurzbefehl ein</b> (Kurzbefehle-App am iPhone):
<ol class="muted" style="padding-left:20px">
<li>Neuer Kurzbefehl → Aktion <b>„Inhalte von URL abrufen“</b>.</li>
<li>URL: <code>{adresse}/api/fahren</code></li>
<li>Pfeil aufklappen → Methode <b>POST</b>.</li>
<li>Header hinzufügen: Schlüssel <code>X-Tor-Schluessel</code>, Wert <code>{s}</code></li>
<li>Anfragetext <b>Formular</b>: Feld <code>tor</code> = <code>1</code> und Feld <code>aktion</code> = <code>auf</code>
 (oder <code>stop</code>, <code>zu</code>). Für die Abläufe stattdessen Feld <code>ablauf</code> = <code>pkw</code> oder <code>automatik</code>.</li>
</ol><p class="muted">Pro Befehl einen Kurzbefehl anlegen, z. B. „Tor 1 auf“, „Tor 1 zu“. Siri: „Hey Siri, Tor 1 auf“.</p></div>"""

@app.route("/konto", methods=["GET", "POST"])
def konto():
    meldung, neuer = "", ""
    if request.method == "POST":
        art = request.form.get("art")
        if art == "pw":
            ip = request.remote_addr or "?"
            if fehlversuche(ip, g.user["name"]):
                meldung = "<p class='fehler'>Zu viele Fehlversuche. Bitte 15 Minuten warten.</p>"
            elif not pw_ok(g.user["pw_hash"], request.form.get("alt", "")):
                fehler_merken(ip, g.user["name"])
                time.sleep(1.5)
                meldung = "<p class='fehler'>Altes Passwort ist falsch.</p>"
            else:
                f = pw_pruefen(request.form.get("pw", ""), request.form.get("pw2", ""))
                if f:
                    meldung = f"<p class='fehler'>{esc(f)}</p>"
                else:
                    db().execute("UPDATE benutzer SET pw_hash=? WHERE id=?", (pw_hash(request.form["pw"]), g.user["id"]))
                    sitzungen_beenden(g.user["id"])
                    db().commit()
                    anmelden(db().execute("SELECT * FROM benutzer WHERE id=?", (g.user["id"],)).fetchone())
                    meldung = "<p class='ok'>Passwort geändert – andere Geräte sind abgemeldet.</p>"
        elif art == "schluessel":
            neuer = secrets.token_urlsafe(24)
            db().execute("UPDATE benutzer SET schluessel=?, schluessel_tip=? WHERE id=?",
                         (schluessel_hash(neuer), neuer[-4:], g.user["id"]))
            db().commit()
            protokoll(g.user["name"], "Neuen Kurzbefehl-Schlüssel erzeugt")
        elif art == "schluessel_weg":
            db().execute("UPDATE benutzer SET schluessel=NULL, schluessel_tip=NULL WHERE id=?", (g.user["id"],))
            db().commit()
            meldung = "<p class='ok'>Schlüssel gelöscht – Kurzbefehle gehen nicht mehr.</p>"
    u = db().execute("SELECT * FROM benutzer WHERE id=?", (g.user["id"],)).fetchone()
    tip = u["schluessel_tip"]
    inhalt = f"""<p><a href="/">‹ Zurück</a></p><h1>Mein Konto ({esc(u['name'])})</h1>{meldung}
<form method="post" class="box"><b>Passwort ändern</b><input type="hidden" name="art" value="pw">
<label>Altes Passwort</label><input type="password" name="alt" autocomplete="current-password" required>
<label>Neues Passwort (mind. 10 Zeichen)</label><input type="password" name="pw" autocomplete="new-password" required>
<label>Noch einmal</label><input type="password" name="pw2" autocomplete="new-password" required>
<p><button>Ändern</button></p></form>
<div class="box"><b>Schlüssel für Kurzbefehle</b>
{"<p class='ok'>Neuer Schlüssel – jetzt kopieren, er wird nur einmal angezeigt:</p><p><code id='sl'>" + esc(neuer) + "</code></p>" if neuer else
 ("<p class='muted'>Aktiver Schlüssel endet auf …" + esc(tip) + ". Ein neuer Schlüssel macht den alten ungültig.</p>" if tip else "<p class='muted'>Noch kein Schlüssel.</p>")}
<div class="zeile"><form method="post"><input type="hidden" name="art" value="schluessel"><button>{'Neuen Schlüssel erzeugen' if tip or neuer else 'Schlüssel erzeugen'}</button></form>
{"<form method='post' onsubmit=\"return confirm('Schlüssel löschen? Deine Kurzbefehle gehen dann nicht mehr.')\"><input type='hidden' name='art' value='schluessel_weg'><button class='rot'>Löschen</button></form>" if tip else ""}</div></div>
{kurzbefehl_hilfe(neuer)}"""
    return seite("Mein Konto", inhalt)

# ---------- Verwaltung (nur Admin, auf dem Server geprüft) ----------
@app.route("/verwaltung", methods=["GET", "POST"])
def verwaltung():
    if not g.user["admin"]:
        abort(403)
    meldung = ""
    if request.method == "POST":
        f, art = request.form, request.form.get("art")
        uid = f.get("uid", "")
        if art == "neu":
            name = f.get("name", "").strip()
            fehler = ("Bitte einen Namen eingeben (höchstens 40 Zeichen)." if not name or len(name) > 40 else
                      "Den Namen gibt es schon." if db().execute("SELECT 1 FROM benutzer WHERE name=?", (name,)).fetchone()
                      else pw_pruefen(f.get("pw", ""), f.get("pw", "")))
            if fehler:
                meldung = f"<p class='fehler'>{esc(fehler)}</p>"
            else:
                db().execute("INSERT INTO benutzer(name,pw_hash,ablaeufe,gaeste) VALUES(?,?,?,?)",
                             (name, pw_hash(f["pw"]), 1 if f.get("ablaeufe") else 0, 1 if f.get("gaeste") else 0))
                meldung = f"<p class='ok'>{esc(name)} angelegt.</p>"
        elif art == "ablaeufe":
            db().execute("UPDATE benutzer SET ablaeufe=1-COALESCE(ablaeufe,0) WHERE id=?", (uid,))
        elif art == "gaeste":
            db().execute("UPDATE benutzer SET gaeste=1-COALESCE(gaeste,0) WHERE id=?", (uid,))
        elif art == "admin" and uid != str(g.user["id"]):
            db().execute("UPDATE benutzer SET admin=1-COALESCE(admin,0) WHERE id=?", (uid,))
            sitzungen_beenden(uid)
        elif art == "pw":
            fehler = pw_pruefen(f.get("pw", ""), f.get("pw", ""))
            if fehler:
                meldung = f"<p class='fehler'>{esc(fehler)}</p>"
            else:
                db().execute("UPDATE benutzer SET pw_hash=? WHERE id=?", (pw_hash(f["pw"]), uid))
                sitzungen_beenden(uid)
                meldung = "<p class='ok'>Passwort gesetzt – dieser Benutzer ist überall abgemeldet.</p>"
        elif art == "schluessel_weg":
            db().execute("UPDATE benutzer SET schluessel=NULL, schluessel_tip=NULL WHERE id=?", (uid,))
            meldung = "<p class='ok'>Schlüssel gelöscht.</p>"
        elif art == "loeschen" and uid != str(g.user["id"]):
            db().execute("DELETE FROM benutzer WHERE id=?", (uid,))
        elif art == "einstellungen":
            try:
                pkw, auto = int(f.get("pkw_s", "15")), int(f.get("auto_min", "3"))
                if not (3 <= pkw <= 60 and 1 <= auto <= 30):
                    raise ValueError
                meta_set("pkw_s", pkw)
                meta_set("auto_min", auto)
                meta_set("schild", re.sub(r"[^\w ÄÖÜäöüß.-]", "", f.get("schild", "TOR"))[:16] or "TOR")
                adr = f.get("adresse", "").strip().rstrip("/")
                if adr and not re.fullmatch(r"https://[a-z0-9.-]+(:\d+)?", adr.lower()):
                    raise ValueError
                meta_set("adresse", adr)
                meldung = "<p class='ok'>Gespeichert.</p>"
            except ValueError:
                meldung = "<p class='fehler'>Bitte gültige Werte eingeben (PKW 3–60 s, Automatik 1–30 min, Adresse mit https://).</p>"
        db().commit()
        protokoll(g.user["name"], f"Verwaltung: {art}")
    nutzer = db().execute("SELECT * FROM benutzer ORDER BY name").fetchall()
    zeilen = ""
    for u in nutzer:
        ich = u["id"] == g.user["id"]
        zeilen += f"""<div class="box"><b>{esc(u['name'])}</b> <span class="muted">{'Admin · ' if u['admin'] else ''}{'PKW/Automatik · ' if u['ablaeufe'] or u['admin'] else ''}{'Gäste · ' if u['gaeste'] or u['admin'] else ''}{'Kurzbefehl-Schlüssel …' + esc(u['schluessel_tip']) if u['schluessel_tip'] else 'kein Schlüssel'}</span>
<div class="zeile" style="margin-top:8px">
<form method="post"><input type="hidden" name="art" value="ablaeufe"><input type="hidden" name="uid" value="{u['id']}"><button class="grau">{'PKW/Automatik sperren' if u['ablaeufe'] else 'PKW/Automatik freigeben'}</button></form>
<form method="post"><input type="hidden" name="art" value="gaeste"><input type="hidden" name="uid" value="{u['id']}"><button class="grau">{'Gäste-Recht entziehen' if u['gaeste'] else 'Darf Gäste einladen'}</button></form>
{'' if ich else f'<form method="post"><input type="hidden" name="art" value="admin"><input type="hidden" name="uid" value="{u["id"]}"><button class="grau">{"Admin entziehen" if u["admin"] else "Zum Admin machen"}</button></form>'}
{f'<form method="post"><input type="hidden" name="art" value="schluessel_weg"><input type="hidden" name="uid" value="{u["id"]}"><button class="grau">Schlüssel löschen</button></form>' if u['schluessel_tip'] else ''}
</div>
<form method="post" class="zeile" style="margin-top:8px"><input type="hidden" name="art" value="pw"><input type="hidden" name="uid" value="{u['id']}">
<input type="password" name="pw" placeholder="Neues Passwort (mind. 10)" autocomplete="new-password" style="flex:1;min-width:160px"><button class="grau">Setzen</button></form>
{'' if ich else f'<form method="post" style="margin-top:8px" data-frage="{esc(u["name"])} löschen?" onsubmit="return confirm(this.dataset.frage)"><input type="hidden" name="art" value="loeschen"><input type="hidden" name="uid" value="{u["id"]}"><button class="rot">Benutzer löschen</button></form>'}
</div>"""
    pkw, auto = zeiten()
    inhalt = f"""<p><a href="/">‹ Zurück</a></p><h1>Verwaltung</h1>{meldung}
<form method="post" class="box"><b>Neuer Benutzer</b><input type="hidden" name="art" value="neu">
<label>Name</label><input name="name" autocapitalize="off" required>
<label>Passwort (mind. 10 Zeichen)</label><input name="pw" type="password" autocomplete="new-password" required>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="ablaeufe" value="1" style="width:auto"> PKW und Tor-1-Automatik erlaubt</label>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="gaeste" value="1" style="width:auto"> darf Gastzugänge vergeben</label>
<p><button>Anlegen</button></p></form>
{zeilen}
<form method="post" class="box"><b>Einstellungen</b><input type="hidden" name="art" value="einstellungen">
<label>PKW: Tor 1 stoppt nach … Sekunden</label><input name="pkw_s" inputmode="numeric" value="{pkw}">
<label>Automatik: Tor 1 schließt nach … Minuten</label><input name="auto_min" inputmode="numeric" value="{auto}">
<label>Schriftzug unten am Handsender</label><input name="schild" value="{esc(meta_get('schild', 'TOR'))}" maxlength="16">
<label>Adresse von unterwegs (für die Kurzbefehl-Anleitung)</label><input name="adresse" placeholder="https://torsteuerung.xxxx.myfritz.net" value="{esc(meta_get('adresse'))}">
<p><button>Speichern</button></p></form>
{update_kasten()}
<p><a class="btn grau" href="/protokoll">Protokoll ansehen</a></p>
<p class="muted">Version {VERSION}{' · Simulationsmodus (keine Relais)' if steuerung().relais.sim else ''}</p>
{f'<p class="fehler">Relais-Fehler: {esc(steuerung().relais.fehler)}</p>' if steuerung().relais.fehler else ''}"""
    return seite("Verwaltung", inhalt)

# ---------- Updates von GitHub ----------
def version_tupel(v):
    return tuple(int(x) for x in re.findall(r"\d+", v or "")) or (0,)

def update_url():
    u = meta_get("update_url") or UPDATE_STANDARD
    return u if u.startswith("https://raw.githubusercontent.com/") else UPDATE_STANDARD

def update_holen():
    """Lädt die neue tor.py von GitHub. Gibt (Version, Text) oder wirft einen Fehler."""
    import urllib.request, ast
    with urllib.request.urlopen(update_url() + "?t=" + str(int(time.time())), timeout=20) as r:
        if r.status != 200:
            raise RuntimeError(f"GitHub antwortet mit {r.status}")
        text = r.read(2_000_000).decode("utf-8")
    m = re.search(r'^VERSION = "([^"]+)"', text, re.M)
    if not m or "app = Flask(" not in text:
        raise RuntimeError("Die Datei auf GitHub ist keine Torsteuerung.")
    ast.parse(text)                         # nur einspielen, was fehlerfrei ist
    return m.group(1), text

def neu_starten():
    """Nach dem Update: Prozess beenden, systemd startet die Torsteuerung mit der neuen Datei neu."""
    import signal
    def spaeter():
        time.sleep(1.5)
        try:
            os.kill(os.getppid(), signal.SIGTERM)    # gunicorn-Hauptprozess
        except Exception:
            os._exit(0)
    threading.Thread(target=spaeter, daemon=True).start()

@app.route("/update", methods=["POST"])
def update():
    """Prüfen und Einspielen – das Ergebnis erscheint direkt im Kasten „Updates“ in der Verwaltung."""
    if not g.user["admin"]:
        abort(403)
    art = request.form.get("art")
    zurueck = redirect("/verwaltung#updates")
    try:
        neu, text = update_holen()
    except Exception as e:
        session["upd"] = ("fehler", f"Konnte nicht prüfen: {e}")
        return zurueck
    if version_tupel(neu) <= version_tupel(VERSION):
        meta_set("update_neu", "")
        session["upd"] = ("ok", f"Alles aktuell (Version {VERSION}).")
        return zurueck
    if art != "einspielen":
        meta_set("update_neu", neu)
        return zurueck
    pfad = os.path.join(HIER, "tor.py")
    try:
        if os.path.exists(pfad):
            with open(pfad, "rb") as a, open(pfad + ".vorher", "wb") as b:
                b.write(a.read())
        tmp = pfad + ".neu"
        with open(tmp, "w", encoding="utf-8") as fh:
            fh.write(text)
        os.replace(tmp, pfad)
    except Exception as e:
        session["upd"] = ("fehler", f"Update fehlgeschlagen: {e}")
        return zurueck
    meta_set("update_neu", "")
    protokoll(g.user["name"], f"Update auf Version {neu}")
    session["upd"] = ("laeuft", f"Version {neu} wird gestartet …")
    neu_starten()
    return zurueck

def update_kasten():
    art, text = session.pop("upd", (None, None)) or (None, None)
    neu = meta_get("update_neu")
    zeile = ""
    if art == "laeuft":
        zeile = f"<p class='ok'>{esc(text)}</p><script>setTimeout(()=>location.reload(),9000)</script>"
    elif art:
        zeile = f"<p class='{'ok' if art == 'ok' else 'fehler'}'>{esc(text)}</p>"
    if neu and art != "laeuft":
        zeile += f"""<p class="ok">Neue Version <b>{esc(neu)}</b> verfügbar.</p>
<form method="post" action="/update" style="margin-bottom:8px"><input type="hidden" name="art" value="einspielen"><button>Jetzt aktualisieren</button></form>"""
    return f"""<div class="box" id="updates"><b>Updates</b><p class="muted">Installiert: Version {VERSION}</p>{zeile}
<form method="post" action="/update"><button class="grau">Nach Update suchen</button></form></div>"""

@app.route("/protokoll")
def protokoll_seite():
    if not g.user["admin"]:
        abort(403)
    rows = db().execute("SELECT * FROM protokoll ORDER BY id DESC LIMIT 300").fetchall()
    zeilen = "".join(f"<tr><td>{esc(r['zeit'])}</td><td>{esc(r['wer'])}</td><td>{esc(r['was'])}{'' if r['ok'] else ' <span class=fehler>(Fehler)</span>'}</td></tr>" for r in rows)
    return seite("Protokoll", f"""<p><a href="/verwaltung">‹ Zurück</a></p><h1>Protokoll</h1>
<div class="box"><table><tr><th>Wann</th><th>Wer</th><th>Was</th></tr>{zeilen or '<tr><td colspan=3 class=muted>Noch nichts.</td></tr>'}</table></div>""")

# ---------- Symbol & Web-App ----------
ICON = base64.b64decode((
    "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"
    "BctRowEmw2vofE/DdPlfeulT3/1d3/l5n/cW10l4Cx/8lg98/BOf8HdRKn+zhUc33cO+WymBu+wZ2Mu4jTwyiiR0SF+A9mtmKfIK"
    "M7SCLugic/AZOvJVLuuuBf3wxqfilexcF0grVFG2lHUGxF0FzmG/dRNI9XqLkFaz7VowpqMB+zHX55kBXco+3tePnKBllMNMUNVM"
    "/Yf1OuO8OZrHns02pie/8m/wssbXfTX+ObZnxjj3ZZZhjGe/8f341eE//yX37Lw74ow+CoEM4tgqX7VeMzPACnVxmvzIfD74oW/b"
    "29vjftrd3f2mb/oAOqVJ8jeabbBr3oLvVqqIE9TnFJqowGpBxizuGrJ2jxMch1K2IlzukcObkF9NGdgK0wYFOopfiEN4iYEggzRU"
    "8GoIOdqIZ7Dua7Ncto4/ac3MOT/tPbTnceStx57TMfPKies5a/ZHsjy8qDXTwWqbrVYbe1mpO40WDrm2D7A6buH0oPd7/3bwkY/W"
    "v+Ddcz/4fZU3PmGeYJyZyZ58w+KP/mDjC97d/b0/PPmjZ7R9f4ZVD1QOwPEcAdxvt8FsKtpuGS1UzfYp8m9ubqB+5PTs9Qc++KGt"
    "ra1T5a9bfIqxlruTs9IBUYIxqoDu/hoAEZsoae08QxKAhpTY7mCc0TOuNLpBTzmHQysGIJ4h5BxJnvt3GARvAn5VWMK0ScPMt6gW"
    "R4cHteactu8xqRhM1pjFHBuANE/O+d0pbIsMRzi84PZOMZQ2JzLgn3nHT2t2AUWdn18yu2vcv/cfao23GZcwRj8wNs9NVcYmQ2BW"
    "++9+3w8ufP93Nd7z7vp73g3i0/vIR7e/5x8ZcuE0AykqehmNR43//VlzBkXqzOMkKvbe3XrrdPk/8pGP/MiP/Ojf+3vf8cM/8qPP"
    "PPPMdPmbMwvYUe2ZWfAAzysLgbuBfI1hHpnNa2t+eEPYql83amOTwCcUv1tO86i5EfGvqXHKEfgwY0aYuQksBCJe4pFDooLwc7nU"
    "8chTFjgHzj3i9JKqNOYXV/cebI7tfY4dO/a4l/Nc5ic+/on79+/fu3ePwlKKCwiTXZ1LK2uVastt+2QcZ6X6MZXd7yyc338wHpnZ"
    "HPPkR1bRmeWPGxvbf+fb2l/5vtaXvrf25jdhBYM/f/bkd3//8Fd/TduVOc5HIOHEmBWPwzx/sLzyarXWdvXnpn6VNTqLq/unyf9P"
    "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"
    "ar0AAAAASUVORK5CYII="))

@app.route("/icon.png")
@app.route("/apple-touch-icon.png")
def icon():
    return Response(ICON, mimetype="image/png", headers={"Cache-Control": "public, max-age=604800"})

@app.route("/manifest.webmanifest")
def manifest():
    return jsonify(name="Torsteuerung", short_name="Tor", start_url="/", display="standalone",
                   background_color="#121516", theme_color="#16191b",
                   icons=[{"src": "/icon.png", "sizes": "180x180", "type": "image/png"}])

# ---------- Start ----------
init_db()
app.secret_key = geheimer_schluessel()

if __name__ == "__main__":
    if "--passwort" in sys.argv:     # Notfall: python3 tor.py --passwort NAME
        import getpass
        i = sys.argv.index("--passwort")
        name = sys.argv[i + 1] if len(sys.argv) > i + 1 else input("Benutzername: ")
        c = sqlite3.connect(DB)
        if not c.execute("SELECT 1 FROM benutzer WHERE name=?", (name,)).fetchone():
            sys.exit(f"Benutzer „{name}“ gibt es nicht.")
        pw = getpass.getpass("Neues Passwort (mind. 10 Zeichen): ")
        if len(pw) < 10 or pw != getpass.getpass("Noch einmal: "):
            sys.exit("Zu kurz oder nicht gleich – nichts geändert.")
        c.execute("UPDATE benutzer SET pw_hash=?, sitzung=COALESCE(sitzung,0)+1 WHERE name=?", (pw_hash(pw), name))
        c.execute("DELETE FROM login_fehler")
        c.commit()
        sys.exit("Passwort gesetzt.")
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", "8080")))
