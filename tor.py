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

VERSION = "2026.12.31-41"
UPDATE_STANDARD = "https://raw.githubusercontent.com/Fendt211/torsteuerung/main/tor.py"
HIER = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HIER, "tor.db")
CERT, KEY = os.path.join(HIER, "cert.pem"), os.path.join(HIER, "key.pem")

# ---------- Verdrahtung ----------
TORE = {1: 4, 2: 17}                                   # Taste am Handsender -> GPIO
TASTEN = {"auf": 18, "stop": 27, "zu": 22}
DRUECKEN_MS = 400                                      # Standard: so lange wird eine Taste gedrückt (ms) – in Einstellungen änderbar
PAUSE_MS = 200                                         # Standard: Pause zwischen zwei Tasten (ms) – in Einstellungen änderbar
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

def _strom(nonce, n):
    """Schlüsselstrom aus HMAC-SHA256 (nur Standardbibliothek) – reicht, um den Gast-Token umkehrbar abzulegen."""
    key, out, i = app.secret_key.encode(), b"", 0
    while len(out) < n:
        out += hmac.new(key, b"gast-link" + nonce + i.to_bytes(4, "big"), hashlib.sha256).digest()
        i += 1
    return out[:n]

def token_sperren(token):
    nonce, roh = secrets.token_bytes(12), token.encode()
    ct = bytes(a ^ b for a, b in zip(roh, _strom(nonce, len(roh))))
    mac = hmac.new(app.secret_key.encode(), b"mac" + nonce + ct, hashlib.sha256).digest()[:16]
    return base64.urlsafe_b64encode(nonce + ct + mac).decode()

def token_oeffnen(s):
    """Gast-Token zurückholen – None, wenn nicht vorhanden oder verändert."""
    try:
        roh = base64.urlsafe_b64decode(s.encode())
        nonce, ct, mac = roh[:12], roh[12:-16], roh[-16:]
        if not hmac.compare_digest(mac, hmac.new(app.secret_key.encode(), b"mac" + nonce + ct, hashlib.sha256).digest()[:16]):
            return None
        return bytes(a ^ b for a, b in zip(ct, _strom(nonce, len(ct)))).decode()
    except Exception:
        return None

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
    if "endgueltig" not in [r[1] for r in c.execute("PRAGMA table_info(gast)")]:
        c.execute("ALTER TABLE gast ADD COLUMN endgueltig INT DEFAULT 0")     # 1 = verfällt endgültig, nicht wieder freigebbar
    if "po_key" not in [r[1] for r in c.execute("PRAGMA table_info(benutzer)")]:
        c.execute("ALTER TABLE benutzer ADD COLUMN po_key TEXT")              # eigener Pushover-User-Key
    c.execute("CREATE TABLE IF NOT EXISTS positionen(id INTEGER PRIMARY KEY, name TEXT UNIQUE COLLATE NOCASE, sekunden INT, zu_min INT)")   # benannte Öffnungshöhen (Sekunden hoch) mit eigener Zeit bis zum Schließen (Minuten, leer = Standard)
    if not c.execute("SELECT 1 FROM meta WHERE k='pos_seed'").fetchone():      # einmalig: PKW und Automatik als ganz normale Positionen anlegen
        mg = lambda k, d: (c.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone() or [d])[0]
        c.execute("INSERT OR IGNORE INTO positionen(name,sekunden,zu_min) VALUES('PKW',?,NULL)", (int(mg("pkw_s", 15)),))
        c.execute("INSERT OR IGNORE INTO positionen(name,sekunden,zu_min) VALUES('Automatik',?,?)", (int(mg("auto_hoch_s", 15)), float(str(mg("auto_min", 3)).replace(",", "."))))
        c.execute("INSERT OR REPLACE INTO meta VALUES('pos_seed','1')")
    c.execute("CREATE TABLE IF NOT EXISTS melden(empf INTEGER, quelle TEXT, PRIMARY KEY(empf, quelle))")   # wer meldet wem (quelle: 'gaeste' oder 'u:<id>')
    if "link_krypt" not in [r[1] for r in c.execute("PRAGMA table_info(gast)")]:
        c.execute("ALTER TABLE gast ADD COLUMN link_krypt TEXT")              # Gast-Token verschlüsselt, damit der Link erneut geteilt werden kann
    c.commit()
    c.close()
    for pfad in (DB, KEY, os.path.join(HIER, ".env")):
        try:
            if os.path.exists(pfad):
                os.chmod(pfad, 0o600)
        except OSError:
            pass

GEHEIM_ENV = {"po_token": "TOR_PUSHOVER_TOKEN"}          # Geheimnisse dürfen auch in der .env stehen (hat Vorrang)

def meta_get(k, standard=""):
    if k in GEHEIM_ENV and os.environ.get(GEHEIM_ENV[k]):
        return os.environ[GEHEIM_ENV[k]]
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

def minuten(text):
    """Minuten aus einer Eingabe wie „3“, „1,5“ oder „1.5“ (auf 0,1 genau). Wirft ValueError bei Unsinn."""
    x = round(float(str(text).strip().replace(",", ".")), 1)
    if x != x or x in (float("inf"), float("-inf")):
        raise ValueError
    return int(x) if x == int(x) else x

def fmt_min(x):
    """1.5 -> „1,5“, 3.0 -> „3“"""
    return str(minuten(x)).replace(".", ",")

def pos_zeile(name):
    """(Sekunden hoch, Minuten bis zu) der Position mit diesem Namen oder None."""
    try:
        r = sqlite3.connect(DB).execute("SELECT sekunden, zu_min FROM positionen WHERE name=?", (name,)).fetchone()
    except sqlite3.Error:
        r = None
    return (r[0], r[1]) if r else None

def zeiten():
    """(PKW: Sekunden hoch, Automatik: Minuten bis zu). Kommt aus den Positionen „PKW“ und „Automatik“; fehlen sie, gelten die alten Standardwerte."""
    try:
        z = pos_zeile("PKW")
        pkw = min(max(int(z[0] if z else meta_get("pkw_s", "15")), 1), 120)
        z = pos_zeile("Automatik")
        auto = min(max(minuten(z[1] if z and z[1] else meta_get("auto_min", "3")), 0.5), 240)
    except ValueError:
        pkw, auto = 15, 3
    return pkw, auto

def auto_hoch_s():
    """Wie lange die Automatik das Tor hochfahren lässt, bevor Stopp kommt (Sekunden)."""
    try:
        z = pos_zeile("Automatik")
        return min(max(int(z[0] if z else meta_get("auto_hoch_s", "15")), 1), 120)
    except ValueError:
        return 15

POS_RESERVIERT = ("auf", "stop", "zu")

def positionen():
    """Alle Positionen als Liste (Name, Sekunden hoch, Minuten bis zu oder None)."""
    try:
        return [(r[0], r[1], r[2]) for r in sqlite3.connect(DB).execute("SELECT name, sekunden, zu_min FROM positionen ORDER BY sekunden, name")]
    except sqlite3.Error:
        return []

def position_finden(name):
    """Position zum (tolerant eingegebenen) Namen: (Anzeigename, Sekunden, Minuten bis zu) oder None."""
    n = (name or "").strip().lower()
    for pos in positionen():
        if pos[0].lower() == n:
            return pos
    return None

def druckzeiten():
    """(Drückzeit, Pause) in Millisekunden aus den Einstellungen."""
    try:
        d = min(max(int(meta_get("druecken_ms", str(DRUECKEN_MS))), 100), 2000)
        p = min(max(int(meta_get("pause_ms", str(PAUSE_MS))), 0), 2000)
    except ValueError:
        d, p = DRUECKEN_MS, PAUSE_MS
    return d, p

# ---------- Relais ----------
RELAIS_PORT = 8765                                     # Port des Relais-Dienstes auf dem Pi mit den Relais (relais_dienst.py)

def relais_modus():
    """„direkt“ = Relais hängt an diesem Gerät (Standard, wie bisher). „dienst“ = Befehl geht an den Relais-Dienst im Heimnetz."""
    return "dienst" if meta_get("relais_modus", "direkt") == "dienst" else "direkt"

def gpio_pin(k, standard):
    try:
        p = int(meta_get(k, str(standard)))
        return p if 2 <= p <= 27 else standard
    except ValueError:
        return standard

def gpio_tor(tor):
    """GPIO-Nummer des Tors (einstellbar, Standard aus TORE)."""
    return gpio_pin(f"gpio_tor{tor}", TORE[tor])

def gpio_taste(aktion):
    """GPIO-Nummer der Taste Hoch/Stopp/Runter (einstellbar, Standard aus TASTEN)."""
    return gpio_pin(f"gpio_{aktion}", TASTEN[aktion])

def alle_gpios():
    return [gpio_tor(t) for t in TORE] + [gpio_taste(a) for a in TASTEN]

class Relais:
    """Schaltet die Relais, entweder direkt über die GPIOs (aktiv-low) oder über den Relais-Dienst im Heimnetz."""
    def __init__(self):
        self.log = deque(maxlen=200)
        self.sim = os.environ.get("TOR_SIMULATION") == "1"
        self.pins = {}
        self.fehler = ""
        if not self.sim and relais_modus() == "direkt":
            self._gpio_oeffnen()

    def _pin_oeffnen(self, pin):
        from gpiozero import OutputDevice
        # Nach einem Update läuft der alte Prozess noch kurz und hält die Pins belegt:
        # dann ein paar Sekunden warten, statt sofort „Pin is already in use“ zu melden.
        for versuch in range(20):
            try:
                self.pins[pin] = OutputDevice(pin, active_high=False, initial_value=False)
                return
            except Exception:
                if versuch == 19:
                    raise
                time.sleep(1)

    def _gpio_oeffnen(self):
        try:
            for pin in alle_gpios():
                self._pin_oeffnen(pin)
        except Exception as e:          # kein stiller Simulationsmodus: Fehler anzeigen statt „geklappt“
            self.fehler = str(e)
            print("GPIO nicht verfügbar:", e, file=sys.stderr)

    def schliessen(self):
        for geraet in self.pins.values():
            try:
                geraet.close()
            except Exception:
                pass
        self.pins = {}

    def _ueber_dienst(self, pin, ms):
        import json, urllib.request
        ip, schl = meta_get("relais_ip").strip(), meta_get("relais_schluessel").strip()
        if not ip or not schl:
            raise RuntimeError("Relais-Dienst: IP oder Schlüssel fehlt (Einstellungen)")
        anfrage = urllib.request.Request(
            f"http://{ip}:{RELAIS_PORT}/druecken", data=json.dumps({"pin": pin, "ms": ms}).encode(), method="POST",
            headers={"Content-Type": "application/json", "X-Relais-Schluessel": schl})
        try:
            with urllib.request.urlopen(anfrage, timeout=ms / 1000 + 5) as antwort:
                ergebnis = json.loads(antwort.read() or b"{}")
        except Exception as e:
            raise RuntimeError("Relais-Dienst nicht erreichbar: " + str(e))
        if not ergebnis.get("ok"):
            raise RuntimeError("Relais-Dienst: " + str(ergebnis.get("fehler", "unbekannter Fehler")))

    def druecken(self, pin):
        ms = druckzeiten()[0]
        self.log.append((time.monotonic(), pin, "an"))
        try:
            if self.sim:
                time.sleep(ms / 1000 * FAKTOR)
            elif relais_modus() == "dienst":
                self._ueber_dienst(pin, ms)
            else:
                if not self.pins and not self.fehler:      # Modus oder Pins wurden erst nachträglich geändert
                    self._gpio_oeffnen()
                if self.fehler:
                    raise RuntimeError("GPIO nicht verfügbar: " + self.fehler)
                if pin not in self.pins:
                    try:
                        self._pin_oeffnen(pin)
                    except Exception as e:
                        raise RuntimeError("GPIO %d nicht verfügbar: %s" % (pin, e))
                self.pins[pin].on()
                try:
                    time.sleep(ms / 1000 * FAKTOR)
                finally:
                    self.pins[pin].off()
        finally:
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
            self.relais.druecken(gpio_tor(tor))
            time.sleep(druckzeiten()[1] / 1000 * FAKTOR)
        self.gewaehlt = (tor, time.monotonic())

    def ablauf_stoppen(self):
        if self.ablauf and self.ablauf.is_alive():
            self.abbruch.set()
            self.ablauf.join(timeout=10)
        self.abbruch.clear()

    def waehlen(self, tor):
        self.ablauf_stoppen()
        with self.sperre:
            self.relais.druecken(gpio_tor(tor))
            self.gewaehlt = (tor, time.monotonic())

    def fahren(self, tor, aktion):
        self.ablauf_stoppen()
        with self.sperre:
            self._waehlen(tor)
            self.relais.druecken(gpio_taste(aktion))
            self.gewaehlt = (tor, time.monotonic())

    def starte_ablauf(self, name, wer, sek=None, label=None, zu_min=None):
        self.ablauf_stoppen()
        pkw, auto = zeiten()
        pkw = sek or pkw                # eigene Position: so lange hochfahren
        auto = zu_min or auto           # eigene Position: so lange offen lassen (Minuten)
        label = label or NAMEN[name]
        if name == "pkw":
            schritte = [("fahren", 1, "auf"), ("warten", pkw), ("fahren", 1, "stop")]
        else:   # automatik
            schritte = [("fahren", 1, "auf"), ("warten", sek or auto_hoch_s()), ("fahren", 1, "stop"),
                        ("warten", auto * 60), ("fahren", 1, "zu")]

        def lauf():
            for s in schritte:
                if s[0] == "warten":
                    if self.abbruch.wait(s[1] * FAKTOR):
                        protokoll(wer, f"Ablauf „{label}“ abgebrochen", False)
                        return
                else:
                    with self.sperre:
                        if self.abbruch.is_set():
                            return
                        self._waehlen(s[1])
                        self.relais.druecken(gpio_taste(s[2]))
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
        session.clear()                     # wie in der Maschinen-App: alter Cookie wird gleich mit entfernt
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
a{color:#7fd49a;text-decoration:none}
summary{cursor:pointer;padding:2px 0;-webkit-tap-highlight-color:transparent}details[open]>summary{margin-bottom:6px}
.back{color:#a9b4b8;font-size:15px;display:inline-block;padding:4px 0}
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
/* Meldungen wie in der Maschinen-App: farbige Hinweiskästen direkt am Knopf */
p.ok,div.ok,p.fehler,div.fehler{border-radius:12px;padding:10px 12px;font-size:14px;margin:10px 0;animation:hinweis .35s ease-out}
p.ok,div.ok{background:#183524;color:#9fd9b2}
p.fehler,div.fehler{background:#3d1a17;border:1px solid #6b2a24;color:#f5b5ad}
@keyframes hinweis{from{opacity:0;transform:translateY(-4px)}to{opacity:1;transform:none}}
/* Sofortige Rückmeldung beim Antippen aller Knöpfe und Links */
button,.btn,a.back{transition:transform .08s,filter .08s,opacity .08s}
button:active,.btn:active{transform:scale(.97);filter:brightness(1.25)}
a.back:active{opacity:.45}
.augewrap{position:relative;display:block}.zeile>.augewrap{flex:1;min-width:160px}.augewrap>input{padding-right:48px}
button.auge{position:absolute;right:0;top:0;bottom:0;width:46px;min-height:0;padding:0;background:none;font-size:20px;line-height:1;border-radius:10px;filter:grayscale(.3)}
button.wartet{opacity:.65;cursor:progress}
table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:6px 4px;border-bottom:1px solid #2f383c;text-align:left;vertical-align:top}
code{background:#121718;padding:2px 6px;border-radius:6px;word-break:break-all}
</style></head><body><div id="ptr" style="position:fixed;left:0;right:0;top:0;text-align:center;color:#a9b4b8;font-size:14px;padding-top:calc(6px + env(safe-area-inset-top));transform:translateY(-60px);transition:transform .2s;z-index:9;pointer-events:none">↓ Zum Neuladen ziehen</div><div class="seite">{{ inhalt|safe }}</div>
<script>
/* Wie in der Maschinen-App: Formulare im Hintergrund abschicken und nur den Inhalt austauschen –
   die Seite bleibt an ihrer Stelle, nichts springt. Geht etwas schief, wird ganz normal abgeschickt. */
(function(){
  if (!window.fetch || !window.DOMParser || window.__ohneNeuladen) return;
  window.__ohneNeuladen = true;
  function formschluessel(fm){ var w = function(n){ var i = fm.querySelector('[name=' + n + ']'); return i ? i.value : ''; };
    return [fm.getAttribute('action') || '', w('art'), w('uid'), w('gid')].join('|'); }
  document.addEventListener('submit', function(e){
    var f = e.target, sub = e.submitter;
    if (e.defaultPrevented || f.dataset.normal !== undefined || (f.method || '').toLowerCase() !== 'post') return;
    var ziel = new URL(f.getAttribute('action') || location.href, location.href);
    if (ziel.origin !== location.origin || ziel.pathname === '/login' || ziel.pathname === '/einrichten') return;
    e.preventDefault();
    var daten = new FormData(f);
    if (sub && sub.name) daten.append(sub.name, sub.value);
    var knoepfe = f.querySelectorAll('button'); knoepfe.forEach(function(b){ b.disabled = true; });
    var tb = (sub && sub.tagName === 'BUTTON') ? sub : f.querySelector('button'), tb_alt = tb ? tb.textContent : '';
    if (tb) { tb.classList.add('wartet'); tb.textContent = 'Moment …'; }   /* sofort sichtbar: es passiert etwas */
    var fkey = formschluessel(f);
    var normal = function(){ knoepfe.forEach(function(b){ b.disabled = false; }); if (tb) { tb.classList.remove('wartet'); tb.textContent = tb_alt; } f.dataset.normal = ''; HTMLFormElement.prototype.submit.call(f); };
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
        /* Meldung (steht oben auf der Seite) direkt unter den gedrückten Knopf setzen – wie in der Maschinen-App */
        var m = alt.querySelector(':scope > p.ok, :scope > p.fehler');
        var ziel_f = Array.prototype.find.call(alt.querySelectorAll('form'), function(x){ return formschluessel(x) === fkey; });
        if (m && ziel_f) { if (ziel_f.classList.contains('zeile')) ziel_f.insertAdjacentElement('afterend', m); else ziel_f.appendChild(m); }
        if (!m) m = alt.querySelector('.ok, .fehler');
        if (m) { var rr = m.getBoundingClientRect(); if (rr.top < 0 || rr.bottom > innerHeight) m.scrollIntoView({block: 'center'}); }
      });
    }).catch(normal);
  });
})();
/* Wie in der Maschinen-App: von oben nach unten ziehen lädt neu (Homescreen-App hat keinen Neuladen-Knopf) */
(function(){
  var y0 = null, d = 0, el = document.getElementById('ptr');
  addEventListener('touchstart', function(e){ y0 = (scrollY <= 0) ? e.touches[0].clientY : null; d = 0; }, {passive:true});
  addEventListener('touchmove', function(e){
    if (y0 === null) return;
    d = e.touches[0].clientY - y0;
    if (d > 0) { el.style.transition = 'none'; el.style.transform = 'translateY(' + (Math.min(d, 90) - 60) + 'px)';
                 el.textContent = d > 80 ? '↻ Loslassen zum Neuladen' : '↓ Zum Neuladen ziehen'; }
  }, {passive:true});
  addEventListener('touchend', function(){
    el.style.transition = 'transform .2s';
    if (y0 !== null && d > 80) { el.textContent = 'Lädt …'; el.style.transform = 'translateY(0)'; location.reload(); }
    else el.style.transform = 'translateY(-60px)';
    y0 = null;
  });
})();
/* Vom linken Rand nach rechts wischen = eine Seite zurück */
(function(){
  var x0 = null, y0 = 0, dx = 0, quer = false, seite = document.querySelector('.seite');
  seite.style.transition = 'transform .2s ease-out';
  addEventListener('touchstart', function(e){
    var t = e.touches[0]; x0 = (t.clientX < 40 && e.touches.length === 1) ? t.clientX : null; y0 = t.clientY; dx = 0; quer = false;
  }, {passive:true});
  addEventListener('touchmove', function(e){
    if (x0 === null) return;
    var t = e.touches[0]; dx = t.clientX - x0;
    if (!quer && Math.abs(t.clientY - y0) > 30 && Math.abs(t.clientY - y0) > Math.abs(dx)) { x0 = null; seite.style.transform = ''; return; }
    if (dx > 10) { quer = true; seite.style.transition = 'none'; seite.style.transform = 'translateX(' + Math.min(dx, innerWidth) * 0.6 + 'px)'; }
  }, {passive:true});
  addEventListener('touchend', function(){
    if (x0 === null) return;
    seite.style.transition = 'transform .2s ease-out';
    var zurueck = document.querySelector('a.back');
    if (quer && dx > 90 && zurueck) { seite.style.transform = 'translateX(' + innerWidth + 'px)'; setTimeout(function(){ location.href = zurueck.href; }, 150); }
    else seite.style.transform = '';
    x0 = null;
  });
  addEventListener('pageshow', function(){ seite.style.transform = ''; });
/* Auge im Passwortfeld: Tippen zeigt oder verbirgt das Passwort */
function augen(){
  document.querySelectorAll('input[type=password]:not([data-auge])').forEach(function(i){
    i.dataset.auge = '1';
    var w = document.createElement('span'); w.className = 'augewrap';
    i.parentNode.insertBefore(w, i); w.appendChild(i);
    var b = document.createElement('button'); b.type = 'button'; b.className = 'auge'; b.textContent = '👁';
    b.setAttribute('aria-label', 'Passwort anzeigen');
    b.onclick = function(){ var z = i.type === 'password'; i.type = z ? 'text' : 'password'; b.textContent = z ? '🙈' : '👁';
      b.setAttribute('aria-label', z ? 'Passwort verbergen' : 'Passwort anzeigen'); };
    w.appendChild(b);
  });
}
augen();
new MutationObserver(augen).observe(document.body, {childList: true, subtree: true});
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
.unten{display:flex;justify-content:center;flex-wrap:wrap;gap:4px 14px;margin-top:22px;font-size:14px}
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
{% else %}{% if update_neu %}<p style="text-align:center"><a href="/einstellungen#updates" style="background:#e3b341;color:#1a1a1a;padding:4px 10px;border-radius:12px;text-decoration:none;font-size:14px">⬆︎ Update verfügbar</a></p>{% endif %}<div class="unten"><a href="/konto">Mein Konto</a>{% if gaeste %}<a href="/gaeste">Gäste</a>{% endif %}{% if admin %}<a href="/verlauf">Verlauf</a><a href="/benutzer">Benutzer</a><a href="/einstellungen">Einstellungen</a>{% endif %}<a href="/logout">Abmelden</a></div>{% endif %}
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
    tor_push(f"u:{g.user['id']}", g.user["id"], g.user["name"], f"Tor {tor}: {NAMEN[aktion]}")
    return jsonify(ok=True)

# ---------- Push-Meldungen (Pushover) ----------
def po_sauber(s):
    """Eingefügten Pushover-Token/Key säubern: Leerzeichen, Zeilenumbrüche, Anführungszeichen und unsichtbare Zeichen raus."""
    return re.sub(r"[\s\u200b-\u200f\u2060\ufeff\"'`„“”]", "", s or "")


def push_senden(token, key, titel, text, url=""):
    """Eine Nachricht an einen Pushover-User-Key. Gibt (ok, Meldung) zurück."""
    import json, urllib.request, urllib.parse
    feld = {"token": token, "user": key, "title": titel[:250], "message": text[:1000]}
    if url:
        feld.update(url=url, url_title="Torsteuerung öffnen")
    try:
        with urllib.request.urlopen("https://api.pushover.net/1/messages.json", urllib.parse.urlencode(feld).encode(), timeout=10) as r:
            j = json.loads(r.read().decode())
        return j.get("status") == 1, "Gesendet." if j.get("status") == 1 else ", ".join(j.get("errors", ["Fehler"]))
    except Exception as e:
        try:
            return False, ", ".join(json.loads(e.read().decode()).get("errors", [str(e)]))     # Pushover sagt, was falsch ist
        except Exception:
            return False, f"Keine Verbindung zu Pushover ({e.__class__.__name__})."

def _push_thread(token, keys, titel, text, url):
    for k in keys:
        ok, msg = push_senden(token, k, titel, text, url)
        if not ok:
            print("Pushover:", msg, file=sys.stderr)

def tor_push(quelle, akteur_id, wer, text):
    """Meldet eine Torbewegung allen Admins, die diese Quelle beobachten ('gaeste' oder 'u:<id>').
    Empfänger werden hier gesammelt, gesendet wird im Hintergrund – das Tor wartet nie auf Pushover."""
    try:
        token = meta_get("po_token").strip()
        if not token:
            return
        quellen = [quelle]
        if quelle.startswith("u:"):          # Gruppen: „alle normalen Benutzer“ / „alle Admins“
            a = db().execute("SELECT admin FROM benutzer WHERE id=?", (quelle[2:],)).fetchone()
            quellen.append("admins" if a and a[0] else "normal")
        zeilen = db().execute(f"""SELECT DISTINCT b.po_key FROM melden m JOIN benutzer b ON b.id=m.empf
            WHERE m.quelle IN ({','.join('?' * len(quellen))}) AND trim(COALESCE(b.po_key,''))!='' AND b.id IS NOT ?""", (*quellen, akteur_id)).fetchall()
        keys = [z[0].strip() for z in zeilen]
        if keys:
            threading.Thread(target=_push_thread, daemon=True, args=(
                token, keys, "Tor – " + wer, f"{text} · {datetime.datetime.now().strftime('%H:%M')}", app_adresse()[0])).start()
    except Exception as e:
        print("Push-Fehler:", e, file=sys.stderr)

def ablauf_starten(name, wer, uid=None, pos=None, nur_pos=False):
    """name: pkw oder automatik; pos: optional (Positionsname, Sekunden, Minuten bis zu) – dann gilt diese Höhe statt der Standardzeit."""
    sek, label = (pos[1], f"Position {pos[0]}" if nur_pos else f"{NAMEN[name]} · {pos[0]}") if pos else (None, NAMEN[name])
    zu = pos[2] if pos else None
    steuerung().starte_ablauf(name, wer, sek, label, zu)
    protokoll(wer, f"Ablauf „{label}“ gestartet")
    if uid:
        tor_push(f"u:{uid}", uid, wer, f"Ablauf „{label}“ gestartet")
    pkw, auto = zeiten()
    hoch = sek or (pkw if name == "pkw" else auto_hoch_s())
    auto = zu or auto
    wo = f" (Position {pos[0]})" if pos else ""
    return (f"Position {pos[0]}: Tor 1 öffnet, Stopp nach {hoch} s" if nur_pos and pos else
            f"PKW{wo}: Tor 1 öffnet, Stopp nach {hoch} s" if name == "pkw"
            else f"Automatik{wo}: Tor 1 öffnet {hoch} s, schließt nach {fmt_min(auto)} min wieder")

@app.route("/tor/ablauf", methods=["POST"])
def tor_ablauf():
    name = json_eingabe().get("ablauf")
    if name not in ("pkw", "automatik"):
        return jsonify(ok=False, fehler="Unbekannter Ablauf."), 400
    if not (g.user["ablaeufe"] or g.user["admin"]):
        return jsonify(ok=False, fehler="Dafür hast du keine Freigabe."), 403
    return jsonify(ok=True, text=ablauf_starten(name, g.user["name"], g.user["id"]))

# ---------- Kurzbefehle (iPhone) ----------
@app.route("/api/fahren", methods=["POST"])
def api_fahren():
    """Für iPhone-Kurzbefehle: POST mit Feldern tor + aktion (auf/stop/zu) oder ablauf (pkw/automatik)
    und dem persönlichen Schlüssel im Header X-Tor-Schluessel (oder Feld schluessel)."""
    ip = request.remote_addr or "?"
    d = request.get_json(silent=True) if request.is_json else request.form
    d = d if hasattr(d, "get") else {}
    # iPhone schreibt gern groß ("Tor", "Auf") oder hängt Leerzeichen an – das alles verzeihen
    s = (request.headers.get("X-Tor-Schluessel") or d.get("schluessel") or d.get("Schluessel") or "").strip()
    d = {str(k).strip().lower(): str(v).strip().lower() for k, v in d.items()}
    if d.get("tor", "").startswith("tor"):
        d["tor"] = d["tor"][3:].strip()
    d["aktion"] = {"hoch": "auf", "runter": "zu", "stopp": "stop"}.get(d.get("aktion", ""), d.get("aktion", ""))
    if fehlversuche(ip):
        return jsonify(ok=False, fehler="Zu viele Fehlversuche. Bitte 15 Minuten warten."), 429
    u = db().execute("SELECT * FROM benutzer WHERE schluessel=?", (schluessel_hash(s),)).fetchone() if len(s) >= 20 else None
    if not u:
        fehler_merken(ip, "api")
        time.sleep(1)
        return jsonify(ok=False, fehler="Schlüssel ungültig."), 403
    ablauf, posname = d.get("ablauf"), d.get("position")
    if ablauf or posname:
        nur_pos = not ablauf
        ablauf = ablauf or "pkw"                       # nur Position angegeben: hochfahren und stoppen
        if ablauf not in ("pkw", "automatik"):
            return jsonify(ok=False, fehler="Unbekannter Ablauf."), 400
        if not (u["ablaeufe"] or u["admin"]):
            return jsonify(ok=False, fehler="Dafür hast du keine Freigabe."), 403
        pos = None
        if posname:
            pos = position_finden(posname)
            if not pos:
                return jsonify(ok=False, fehler=f"Position „{posname}“ gibt es nicht. Vorhanden: " + ", ".join(x[0] for x in positionen())), 400
        if pos and pos[0].lower() == "automatik" and not d.get("ablauf"):   # nur „Automatik“ gewählt = die Automatik mit ihren Werten
            ablauf, pos = "automatik", None
        return jsonify(ok=True, text=ablauf_starten(ablauf, u["name"] + " (Kurzbefehl)", u["id"], pos, nur_pos and bool(pos)))
    tor, aktion = tor_aus(d), d.get("aktion")
    if not tor or aktion not in TASTEN:
        return jsonify(ok=False, fehler="tor (1 oder 2) und aktion (auf, stop, zu) angeben. Angekommen: tor=" + repr(d.get("tor")) + ", aktion=" + repr(d.get("aktion"))), 400
    try:
        steuerung().fahren(tor, aktion)
    except Exception:
        protokoll(u["name"] + " (Kurzbefehl)", f"Tor {tor}: {NAMEN[aktion]}", False)
        return jsonify(ok=False, fehler="Steuerung antwortet nicht."), 500
    protokoll(u["name"] + " (Kurzbefehl)", f"Tor {tor}: {NAMEN[aktion]}")
    tor_push(f"u:{u['id']}", u["id"], u["name"] + " (Kurzbefehl)", f"Tor {tor}: {NAMEN[aktion]}")
    return jsonify(ok=True, text=f"Tor {tor}: {NAMEN[aktion]}")

@app.route("/api/positionen", methods=["GET", "POST"])
def api_positionen():
    """Für den Kurzbefehl: die vorhandenen Positionen, eine pro Zeile (zum Auswählen). Schlüssel wie bei /api/fahren."""
    ip = request.remote_addr or "?"
    s = (request.headers.get("X-Tor-Schluessel") or request.values.get("schluessel") or "").strip()
    if fehlversuche(ip):
        return Response("Zu viele Fehlversuche. Bitte 15 Minuten warten.", 429, mimetype="text/plain")
    u = db().execute("SELECT 1 FROM benutzer WHERE schluessel=?", (schluessel_hash(s),)).fetchone() if len(s) >= 20 else None
    if not u:
        fehler_merken(ip, "api")
        time.sleep(1)
        return Response("Schlüssel ungültig.", 403, mimetype="text/plain")
    return Response("\n".join(x[0] for x in positionen()), mimetype="text/plain")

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
            tor_push("gaeste", None, "Gast " + gz["name"], f"Tor {tor}: {NAMEN[d['aktion']]}")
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
                endg = 1 if f.get("endgueltig") else 0
                db().execute("INSERT INTO gast(name,token,tore,bis,von,erstellt,endgueltig,link_krypt) VALUES(?,?,?,?,?,?,?,?)",
                             (name, schluessel_hash(token), ",".join(tore), bis, g.user["name"],
                              datetime.datetime.now().strftime("%d.%m.%Y %H:%M"), endg, token_sperren(token)))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{name}“ für Tor {', '.join(tore)} erstellt ({DAUERN[f['dauer']]}{', verfällt endgültig' if endg else ''})")
                link = app_adresse()[0] + "/g/" + token
        elif art == "widerrufen":
            gz = db().execute("SELECT * FROM gast WHERE id=?", (f.get("gid", ""),)).fetchone()
            if gz:
                db().execute("UPDATE gast SET widerrufen=1 WHERE id=?", (gz["id"],))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{gz['name']}“ zurückgezogen")
                meldung = "<p class='ok'>Zurückgezogen – der Link geht ab sofort nicht mehr.</p>"
        elif art == "freigeben":
            # Gleicher Link, neue Frist: der Gast behält seinen Link, er gilt ab jetzt wieder so lange wie gewählt
            gz = db().execute("SELECT * FROM gast WHERE id=?", (f.get("gid", ""),)).fetchone()
            if gz and gz["endgueltig"]:
                meldung = "<p class='fehler'>Dieser Zugang verfällt endgültig und kann nicht wieder freigegeben werden – bitte einen neuen Link erstellen.</p>"
            elif gz and f.get("dauer") in DAUERN:
                db().execute("UPDATE gast SET widerrufen=0, bis=? WHERE id=?", (time.time() + int(f["dauer"]) * 3600, gz["id"]))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{gz['name']}“ wieder freigegeben ({DAUERN[f['dauer']]})")
                meldung = f"<p class='ok'>„{esc(gz['name'])}“ ist wieder freigegeben – derselbe Link gilt jetzt {esc(DAUERN[f['dauer']])}.</p>"
        elif art == "loeschen":
            # Eintrag ganz aus der Liste entfernen; ein noch aktiver Link funktioniert danach ebenfalls nicht mehr
            gz = db().execute("SELECT * FROM gast WHERE id=?", (f.get("gid", ""),)).fetchone()
            if gz:
                db().execute("DELETE FROM gast WHERE id=?", (gz["id"],))
                db().commit()
                protokoll(g.user["name"], f"Gastzugang „{gz['name']}“ gelöscht")
                meldung = "<p class='ok'>Gelöscht – der Eintrag ist aus der Liste verschwunden und der Link funktioniert nicht mehr.</p>"
    db().execute("DELETE FROM gast WHERE bis < ?", (time.time() - 365 * 86400,))   # ein Jahr nicht benutzt: aufräumen
    db().commit()
    liste = db().execute("SELECT * FROM gast ORDER BY id DESC LIMIT 100").fetchall()
    jetzt = time.time()
    zeilen = ""
    kurz_wahl = "".join(f'<option value="{k}" {"selected" if k == "24" else ""}>{v}</option>' for k, v in DAUERN.items())
    basis = app_adresse()[0]
    for gz in liste:
        aktiv = not gz["widerrufen"] and gz["bis"] > jetzt
        tok = token_oeffnen(gz["link_krypt"]) if gz["link_krypt"] else None
        if aktiv and tok:
            link_knoepfe = (f'<div class="zeile" style="margin-top:6px"><button type="button" class="gl-teilen" style="padding:6px 10px;min-height:36px" '
                            f'data-link="{esc(basis + "/g/" + tok)}" data-name="{esc(gz["name"])}">Link teilen …</button>'
                            f'<button type="button" class="grau gl-kopie" style="padding:6px 10px;min-height:36px" data-link="{esc(basis + "/g/" + tok)}">Link kopieren</button></div>')
        elif aktiv:
            link_knoepfe = '<div class="muted" style="margin-top:4px">Link nicht mehr abrufbar (älterer Zugang, vor dieser Funktion erstellt)</div>'
        else:
            link_knoepfe = ""
        stand = ("<span class='ok'>aktiv bis " + datetime.datetime.fromtimestamp(gz["bis"]).strftime("%d.%m. %H:%M") + "</span>" if aktiv
                 else "<span class='muted'>zurückgezogen</span>" if gz["widerrufen"] else "<span class='muted'>abgelaufen</span>")
        zeilen += f"""<tr><td style="position:relative;padding-right:46px"><b>{esc(gz['name'])}</b> · {stand}<br><span class="muted">Tor {esc(gz['tore'].replace(',', ', '))} · von {esc(gz['von'])} · {esc(gz['erstellt'])} · {gz['benutzt']}× benutzt</span>
{link_knoepfe}
{f'<form method="post" style="margin-top:6px"><input type="hidden" name="art" value="widerrufen"><input type="hidden" name="gid" value="{gz["id"]}"><button class="rot" style="padding:6px 10px;min-height:36px">Zurückziehen</button></form>' if aktiv else ''}
{f"""<form method="post" class="zeile" style="margin-top:6px"><input type="hidden" name="art" value="freigeben"><input type="hidden" name="gid" value="{gz["id"]}">
<select name="dauer" style="padding:6px;width:auto">{kurz_wahl}</select><button class="grau" style="padding:6px 10px;min-height:36px;white-space:nowrap">{'Verlängern' if aktiv else 'Wieder freigeben'}</button></form>""" if not gz["endgueltig"] else '<div class="muted" style="margin-top:4px">verfällt endgültig</div>'}
<form method="post" style="position:absolute;top:8px;right:8px;margin:0" onsubmit="return confirm('Diesen Gastzugang aus der Liste löschen? Der Link funktioniert danach nicht mehr.')"><input type="hidden" name="art" value="loeschen"><input type="hidden" name="gid" value="{gz["id"]}"><button class="rot" title="Löschen" aria-label="Löschen" style="padding:4px 8px;min-height:30px;width:auto;line-height:1">🗑</button></form></td></tr>"""
    tor_wahl = "".join(f'<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="tor" value="{t}" style="width:auto" {"checked" if t == 1 else ""}> Tor {t}</label>' for t in TORE)
    dauer_wahl = "".join(f'<option value="{k}" {"selected" if k == "8" else ""}>{v}</option>' for k, v in DAUERN.items())
    neu_link = ""
    if link:
        neu_link = f"""<div class="box"><p class="ok"><b>Link erstellt</b> – du findest ihn unten bei „Bisherige Gastzugänge“ jederzeit wieder, solange der Zugang aktiv ist:</p>
<p><code id="gl">{esc(link)}</code></p><div class="zeile">
<button type="button" id="teilen">Teilen …</button><button type="button" class="grau" id="kopieren">Kopieren</button></div>
<script>{{const l={json_str(link)};document.getElementById('teilen').onclick=()=>{{if(navigator.share)navigator.share({{title:'Tor',text:'Dein Link zum Tor (zeitlich begrenzt):',url:l}}).catch(()=>{{}});else location.href='https://wa.me/?text='+encodeURIComponent(l);}};
document.getElementById('kopieren').onclick=()=>{{navigator.clipboard&&navigator.clipboard.writeText(l).then(()=>{{document.getElementById('kopieren').textContent='Kopiert';}});}};}}</script></div>"""
    inhalt = f"""<p><a class="back" href="/">‹ Zurück</a></p><h1>Gastzugänge</h1>{meldung}{neu_link}
<form method="post" class="box"><b>Neuer Gastzugang</b><input type="hidden" name="art" value="neu">
<label>Für wen?</label><input name="name" placeholder="z. B. Lieferant Müller" maxlength="40" required>
<label>Welche Tore?</label>{tor_wahl}
<label>Wie lange gültig?</label><select name="dauer">{dauer_wahl}</select>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="endgueltig" value="1" style="width:auto"> Nach Ablauf endgültig verfallen (nicht wieder freigebbar)</label>
<p class="muted">Der Gast bekommt einen Link und kann damit ohne Anmeldung Hoch, Stopp und Runter drücken – nur für die gewählten Tore und nur so lange wie eingestellt. Jede Benutzung steht im Verlauf. Ist die Zeit um, kannst du den Zugang unten wieder freigeben – der Gast behält seinen Link. Ist „endgültig verfallen“ angehakt, geht das nicht.</p>
<p><button>Link erstellen</button></p></form>
<div class="box"><b>Bisherige Gastzugänge</b><table>{zeilen or '<tr><td class="muted">Noch keine.</td></tr>'}</table></div>
<script>{{document.querySelectorAll('.gl-teilen').forEach(function(b){{b.onclick=function(){{var l=b.dataset.link;
if(navigator.share)navigator.share({{title:'Tor',text:'Dein Link zum Tor (zeitlich begrenzt):',url:l}}).catch(function(){{}});else location.href='https://wa.me/?text='+encodeURIComponent(l);}};}});
document.querySelectorAll('.gl-kopie').forEach(function(b){{b.onclick=function(){{var l=b.dataset.link;function ok(){{var x=b.textContent;b.textContent='Kopiert ✓';setTimeout(function(){{b.textContent=x}},1500)}}
if(navigator.clipboard)navigator.clipboard.writeText(l).then(ok);else{{var a=document.createElement('textarea');a.value=l;document.body.appendChild(a);a.select();document.execCommand('copy');a.remove();ok()}}}};}});}}</script>"""
    return seite("Gäste", inhalt)

def json_str(s):
    import json
    return json.dumps(s).replace("<", "\\u003c")

# ---------- Anmeldung ----------
LOGIN = """<div style="text-align:center;margin-top:8vh"><img src="/icon.png" alt="" width="96" height="96" style="border-radius:22px"></div>
<h1 style="text-align:center">{{ titel }}</h1>
<form method="post" class="box">
{% if fehler %}<p class="fehler">{{ fehler }}</p>{% endif %}
{% if neu %}<p class="muted">Ersten Admin anlegen (Passwort mindestens 8 Zeichen).</p>{% endif %}
<label>Name</label><input name="name" value="{{ name }}" autocomplete="username" autocapitalize="off" required>
<label>Passwort</label><input name="pw" type="password" autocomplete="{{ 'new-password' if neu else 'current-password' }}" required>
{% if neu %}<label>Passwort wiederholen</label><input name="pw2" type="password" autocomplete="new-password" required>{% endif %}
<p><button style="width:100%">{{ 'Admin anlegen' if neu else 'Anmelden' }}</button></p></form>"""

def pw_pruefen(pw, pw2):
    if len(pw) < 8:
        return "Das Passwort muss mindestens 8 Zeichen haben."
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
def app_adresse():
    """Adresse der Torsteuerung von unterwegs. Gibt (Adresse, nur_im_wlan) zurück.
    1. die in den Einstellungen eingetragene (setzt das Installationsskript mit Zertifikat automatisch),
    2. sonst die Adresse, über die gerade per https geöffnet wurde (eigener Name, keine IP),
    3. sonst die WLAN-Adresse – dann geht der Link nur zu Hause."""
    a = meta_get("adresse")
    if a:
        return a, False
    host = request.host.split(":")[0]
    if request.scheme == "https" and not re.fullmatch(r"[\d.]+|\[?[0-9a-fA-F:]+\]?", host):
        return request.host_url.rstrip("/"), False
    return request.host_url.rstrip("/"), True

KOPIEREN_JS = """<script>{document.querySelectorAll('[data-kopie]').forEach(function(b){b.onclick=function(){
var t=document.getElementById(b.dataset.kopie).textContent;function ok(){var x=b.textContent;b.textContent='Kopiert ✓';setTimeout(function(){b.textContent=x},1500)}
if(navigator.clipboard)navigator.clipboard.writeText(t).then(ok);else{var r=document.createRange();r.selectNodeContents(document.getElementById(b.dataset.kopie));getSelection().removeAllRanges();getSelection().addRange(r);document.execCommand('copy');ok()}}})}</script>"""

def kurzbefehl_hilfe(schluessel):
    adr, nur_wlan = app_adresse()
    adresse = esc(adr)
    s = esc(schluessel) if schluessel else "DEIN-SCHLÜSSEL"
    hinweis = ("<p class='fehler'>Diese Adresse geht nur im eigenen WLAN. Für unterwegs trägt der Admin unter "
               "Einstellungen die Adresse von unterwegs ein (macht die Installation mit Zertifikat automatisch).</p>" if nur_wlan else "")
    return f"""<div class="box"><b>Dein Link für Kurzbefehle</b>
<p><code id="kb-url">{adresse}/api/fahren</code></p>{hinweis}
<div class="zeile"><button type="button" class="grau" data-kopie="kb-url">Link kopieren</button></div></div>
<div class="box"><b>So richtest du den Kurzbefehl ein</b> (Kurzbefehle-App am iPhone):
<ol class="muted" style="padding-left:20px">
<li>Neuer Kurzbefehl → Aktion <b>„Inhalte von URL abrufen“</b>.</li>
<li>URL: den Link von oben einfügen.</li>
<li>Pfeil aufklappen → Methode <b>POST</b>.</li>
<li>Header hinzufügen: Schlüssel <code>X-Tor-Schluessel</code>, Wert <code>{s}</code></li>
<li>Anfragetext <b>Formular</b>: Feld <code>tor</code> = <code>1</code> und Feld <code>aktion</code> = <code>auf</code>
 (oder <code>stop</code>, <code>zu</code>). Für die Tasten PKW und Automatik der Startseite stattdessen nur Feld <code>ablauf</code> = <code>pkw</code> oder <code>automatik</code>.</li>
</ol><p class="muted">Pro Befehl einen Kurzbefehl anlegen, z. B. „Tor 1 auf“, „Tor 1 zu“. Siri: „Hey Siri, Tor 1 auf“.</p></div>
<div class="box"><b>Ein Kurzbefehl mit Auswahl der Position</b>
<p class="muted">Die Positionen (z. B. PKW, Traktor) legt der Admin in den Einstellungen unter „Positionen“ an. Mit <b>einem</b> Kurzbefehl wählst du beim Start aus, wie weit das Tor hochfahren soll:</p>
<ol class="muted" style="padding-left:20px">
<li>Neuer Kurzbefehl → Aktion <b>„Inhalte von URL abrufen“</b>. URL: <code>{adresse}/api/positionen</code>, Methode <b>GET</b>, Header <code>X-Tor-Schluessel</code> = <code>{s}</code>. Das holt die Namen der Positionen.</li>
<li>Aktion <b>„Text aufteilen“</b> (Trennzeichen: Neue Zeilen) auf das Ergebnis, danach <b>„Aus Liste auswählen“</b>. Beim Start fragt dich der Kurzbefehl, welche Position.</li>
<li>Aktion <b>„Inhalte von URL abrufen“</b>: URL <code>{adresse}/api/fahren</code>, Methode <b>POST</b>, derselbe Header, Anfragetext <b>Formular</b> mit dem Feld <code>position</code> = <b>Ausgewählter Eintrag</b> (die Variable aus Schritt 2).</li>
</ol>
<p class="muted"><b>Nur öffnen:</b> So fährt das Tor die gewählte Höhe hoch und bleibt stehen.<br>
<b>Mit automatischem Schließen:</b> Zusätzlich das Feld <code>ablauf</code> = <code>automatik</code> eintragen. Dann schließt das Tor nach den Minuten, die bei der Position stehen (ohne Eintrag gilt die Zeit der Position „Automatik“).<br>
Am besten legst du zwei Kurzbefehle an, z. B. „Tor Position“ und „Tor Automatik“. Siri: „Hey Siri, Tor Automatik“ – Siri fragt dann nach der Position.</p></div>{KOPIEREN_JS}"""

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
        elif art == "push" and push_darf(g.user) and request.form.get("aktion") == "test":
            g.push_eingabe = (g.user["id"], po_sauber(request.form.get("po_key", "")))
            meldung = push_test_meldung(po_sauber(request.form.get("po_key", "")), g.user["po_key"])
        elif art == "push" and push_darf(g.user):
            key = po_sauber(request.form.get("po_key", ""))
            if key and not re.fullmatch(r"[A-Za-z0-9]{20,40}", key):
                g.push_eingabe = (g.user["id"], key)
                meldung = "<p class='fehler'>Der Pushover-User-Key besteht aus Buchstaben und Zahlen (30 Zeichen) – bitte genau so aus der Pushover-App kopieren.</p>"
            else:
                db().execute("UPDATE benutzer SET po_key=? WHERE id=?", (key or None, g.user["id"]))
                db().commit()
                meldung = "<p class='ok'>Gespeichert.</p>"
    u = db().execute("SELECT * FROM benutzer WHERE id=?", (g.user["id"],)).fetchone()
    tip = u["schluessel_tip"]
    inhalt = f"""<p><a class="back" href="/">‹ Zurück</a></p><h1>Mein Konto ({esc(u['name'])})</h1>{meldung}
<form method="post" class="box"><b>Passwort ändern</b><input type="hidden" name="art" value="pw">
<label>Altes Passwort</label><input type="password" name="alt" autocomplete="current-password" required>
<label>Neues Passwort (mind. 8 Zeichen)</label><input type="password" name="pw" autocomplete="new-password" required>
<label>Noch einmal</label><input type="password" name="pw2" autocomplete="new-password" required>
<p><button>Ändern</button></p></form>
<div class="box"><b>Schlüssel für Kurzbefehle</b>
{"<p class='ok'>Neuer Schlüssel – jetzt kopieren, er wird nur einmal angezeigt:</p><p><code id='sl'>" + esc(neuer) + "</code></p><p><button type='button' class='grau' data-kopie='sl'>Schlüssel kopieren</button></p>" if neuer else
 ("<p class='muted'>Aktiver Schlüssel endet auf …" + esc(tip) + ". Ein neuer Schlüssel macht den alten ungültig.</p>" if tip else "<p class='muted'>Noch kein Schlüssel.</p>")}
<div class="zeile"><form method="post"><input type="hidden" name="art" value="schluessel"><button>{'Neuen Schlüssel erzeugen' if tip or neuer else 'Schlüssel erzeugen'}</button></form>
{"<form method='post' onsubmit=\"return confirm('Schlüssel löschen? Deine Kurzbefehle gehen dann nicht mehr.')\"><input type='hidden' name='art' value='schluessel_weg'><button class='rot'>Löschen</button></form>" if tip else ""}</div></div>
{push_kasten(u)}
{kurzbefehl_hilfe(neuer)}"""
    return seite("Mein Konto", inhalt)

def push_eingabe_wert(uid, gespeichert):
    """Nach „Test senden“ bleibt das, was gerade eingetippt wurde, im Feld stehen (sonst wäre es nach dem Test weg)."""
    pe = g.get("push_eingabe")
    return pe[1] if pe and pe[0] == uid else (gespeichert or "")

def push_test_meldung(key, gespeichert_key=""):
    """Testnachricht an einen User Key schicken (auch wenn er noch nicht gespeichert ist). Gibt die Meldung (HTML) zurück."""
    token, key = meta_get("po_token").strip(), po_sauber(key)
    if not token:
        return "<p class='fehler'>Pushover ist noch nicht eingerichtet – der Admin trägt unter Einstellungen den App-Token ein.</p>"
    if not key:
        return "<p class='fehler'>Bitte zuerst den Pushover User Key eintragen.</p>"
    if not re.fullmatch(r"[A-Za-z0-9]{20,40}", key):
        return "<p class='fehler'>Der Pushover-User-Key besteht aus Buchstaben und Zahlen (30 Zeichen) – bitte genau so aus der Pushover-App kopieren.</p>"
    ok, msg = push_senden(token, key, "Torsteuerung", "✅ Test – Pushover funktioniert.", app_adresse()[0])
    if not ok:
        return f"<p class='fehler'>Pushover meldet: {esc(msg)}</p>"
    hinweis = " Der Key ist noch nicht gespeichert – dafür „Speichern“ drücken." if key != (gespeichert_key or "").strip() else ""
    return f"<p class='ok'>Test gesendet – ist die Nachricht auf dem Handy angekommen?{hinweis}</p>"

def push_darf(u):
    """Wer Push-Meldungen bekommen darf: Admins immer, sonst nur wer vom Admin etwas zugeteilt bekam."""
    return bool(u["admin"]) or bool(db().execute("SELECT 1 FROM melden WHERE empf=?", (u["id"],)).fetchone())

def push_quellen_text(uid):
    namen = {f"u:{r['id']}": r["name"] for r in db().execute("SELECT id,name FROM benutzer")}
    namen.update({"normal": "alle normalen Benutzer", "admins": "alle Admins"})
    liste = [("Gäste" if q == "gaeste" else namen.get(q)) for (q,) in db().execute("SELECT quelle FROM melden WHERE empf=?", (uid,))]
    return ", ".join(sorted(x for x in liste if x)) or "nichts"

def push_kasten(u):
    """Mein Konto: nur der eigene Pushover-Key. Was gemeldet wird, legt der Admin unter „Benutzer“ fest."""
    if not push_darf(u):
        return ""
    kein_token = "" if meta_get("po_token").strip() else "<p class='fehler'>Pushover ist noch nicht eingerichtet (der Admin trägt unter Einstellungen den App-Token ein).</p>"
    return f"""<form method="post" class="box"><b>Push-Meldungen aufs Handy (Pushover)</b><input type="hidden" name="art" value="push">{kein_token}
<label>Mein Pushover User Key <span class="muted">(aus der Pushover-App)</span></label><input name="po_key" value="{esc(push_eingabe_wert(u['id'], u['po_key']))}" autocapitalize="off" autocorrect="off" spellcheck="false">
<p class="muted">Du bekommst Meldungen, wenn das Tor bedient wird von: <b>{esc(push_quellen_text(u['id']))}</b>. {'Das stellst du unter „Benutzer“ ein.' if u['admin'] else 'Das legt der Admin für dich fest.'} Eigene Bewegungen werden dir nicht gemeldet.</p>
<div class="zeile"><button name="aktion" value="speichern">Speichern</button><button class="grau" name="aktion" value="test">Test senden</button></div></form>"""

def push_box_admin(u, alle):
    """Benutzer-Seite (Admin): für jeden Benutzer einstellen, wessen Torbewegungen ihm aufs Handy gemeldet werden."""
    beob = {r[0] for r in db().execute("SELECT quelle FROM melden WHERE empf=?", (u["id"],))}
    def haken(q, text):
        return (f'<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="quelle" value="{esc(q)}" '
                f'style="width:auto" {"checked" if q in beob else ""}> {esc(text)}</label>')
    einzeln = "".join(haken(f"u:{x['id']}", x["name"] + (" (Admin)" if x["admin"] else "")) for x in alle if x["id"] != u["id"])
    return f"""<form method="post" style="margin-top:8px;border-top:1px solid #333;padding-top:8px"><input type="hidden" name="art" value="push_user"><input type="hidden" name="uid" value="{u['id']}">
<b>Push-Meldungen aufs Handy von {esc(u['name'])}</b>
<p class="muted" style="margin:4px 0 6px">{esc(u['name'])} bekommt eine Nachricht, wenn das Tor bedient wird von (mehrere möglich):</p>
<label style="display:flex;gap:8px;align-items:center;font-weight:600"><input type="checkbox" style="width:auto" onchange="var f=this.form,c=this.checked;f.querySelectorAll('input[name=quelle]').forEach(function(x){{x.checked=c}})"> alle auswählen</label>
{haken('gaeste', 'Gästen')}{haken('normal', 'allen normalen Benutzern')}{haken('admins', 'allen Admins')}
{'<p class="muted" style="margin:8px 0 4px">oder nur von bestimmten Benutzern:</p>' + einzeln if einzeln else ''}
<label>Pushover User Key von {esc(u['name'])} <span class="muted">(kann er auch selbst unter „Mein Konto“ eintragen)</span></label>
<input name="po_key" value="{esc(push_eingabe_wert(u['id'], u['po_key']))}" autocapitalize="off" autocorrect="off" spellcheck="false">
<div class="zeile" style="margin-top:8px"><button class="grau" name="aktion" value="speichern">Push speichern</button><button class="grau" name="aktion" value="test">Test senden</button></div></form>"""

# ---------- Benutzer und Einstellungen (nur Admin, auf dem Server geprüft) – wie in der Maschinen-App ----------
@app.route("/verwaltung")
def verwaltung():
    return redirect("/einstellungen")

@app.route("/benutzer", methods=["GET", "POST"])
def benutzer():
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
                db().execute("INSERT INTO benutzer(name,pw_hash,admin,ablaeufe,gaeste) VALUES(?,?,?,?,?)",
                             (name, pw_hash(f["pw"]), 1 if f.get("admin") else 0, 1 if f.get("ablaeufe") else 0, 1 if f.get("gaeste") else 0))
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
        elif art == "push_user":
            ziel = db().execute("SELECT * FROM benutzer WHERE id=?", (uid,)).fetchone()
            key = po_sauber(f.get("po_key", ""))
            if not ziel:
                pass
            elif f.get("aktion") == "test":
                g.push_eingabe = (ziel["id"], key)
                meldung = push_test_meldung(key, ziel["po_key"])
            elif key and not re.fullmatch(r"[A-Za-z0-9]{20,40}", key):
                g.push_eingabe = (ziel["id"], key)
                meldung = "<p class='fehler'>Der Pushover-User-Key besteht aus Buchstaben und Zahlen (30 Zeichen).</p>"
            else:
                gueltig = {"gaeste", "normal", "admins"} | {f"u:{r[0]}" for r in db().execute("SELECT id FROM benutzer WHERE id!=?", (ziel["id"],))}
                gewaehlt = [q for q in dict.fromkeys(f.getlist("quelle")) if q in gueltig]
                db().execute("UPDATE benutzer SET po_key=? WHERE id=?", (key or None, ziel["id"]))
                db().execute("DELETE FROM melden WHERE empf=?", (ziel["id"],))
                db().executemany("INSERT INTO melden(empf,quelle) VALUES(?,?)", [(ziel["id"], q) for q in gewaehlt])
                meldung = f"<p class='ok'>Push-Einstellung für {esc(ziel['name'])} gespeichert.</p>"
        elif art == "loeschen" and uid != str(g.user["id"]):
            db().execute("DELETE FROM benutzer WHERE id=?", (uid,))
            db().execute("DELETE FROM melden WHERE empf=? OR quelle=?", (uid, f"u:{uid}"))
        db().commit()
        protokoll(g.user["name"], f"Benutzer: {art}")
    nutzer = db().execute("SELECT * FROM benutzer ORDER BY name").fetchall()
    zeilen = ""
    for u in nutzer:
        ich = u["id"] == g.user["id"]
        zeilen += f"""<details class="box" {'open' if request.form.get('uid') == str(u['id']) else ''}><summary><b>{esc(u['name'])}</b> <span class="muted">{'Admin · ' if u['admin'] else ''}{'PKW/Automatik · ' if u['ablaeufe'] or u['admin'] else ''}{'Gäste · ' if u['gaeste'] or u['admin'] else ''}{'Kurzbefehl-Schlüssel …' + esc(u['schluessel_tip']) if u['schluessel_tip'] else 'kein Schlüssel'}</span></summary>
<div class="zeile" style="margin-top:8px">
<form method="post"><input type="hidden" name="art" value="ablaeufe"><input type="hidden" name="uid" value="{u['id']}"><button class="grau">{'PKW/Automatik sperren' if u['ablaeufe'] else 'PKW/Automatik freigeben'}</button></form>
<form method="post"><input type="hidden" name="art" value="gaeste"><input type="hidden" name="uid" value="{u['id']}"><button class="grau">{'Gäste-Recht entziehen' if u['gaeste'] else 'Darf Gäste einladen'}</button></form>
{'' if ich else f'<form method="post"><input type="hidden" name="art" value="admin"><input type="hidden" name="uid" value="{u["id"]}"><button class="grau">{"Admin entziehen" if u["admin"] else "Zum Admin machen"}</button></form>'}
{f'<form method="post"><input type="hidden" name="art" value="schluessel_weg"><input type="hidden" name="uid" value="{u["id"]}"><button class="grau">Schlüssel löschen</button></form>' if u['schluessel_tip'] else ''}
</div>
{push_box_admin(u, nutzer)}
<form method="post" class="zeile" style="margin-top:8px"><input type="hidden" name="art" value="pw"><input type="hidden" name="uid" value="{u['id']}">
<input type="password" name="pw" placeholder="Neues Passwort (mind. 8)" autocomplete="new-password" style="flex:1;min-width:160px"><button class="grau">Setzen</button></form>
{'' if ich else f'<form method="post" style="margin-top:8px" data-frage="{esc(u["name"])} löschen?" onsubmit="return confirm(this.dataset.frage)"><input type="hidden" name="art" value="loeschen"><input type="hidden" name="uid" value="{u["id"]}"><button class="rot">Benutzer löschen</button></form>'}
</details>"""
    inhalt = f"""<p><a class="back" href="/">‹ Zurück</a></p><h1>Benutzer</h1>{meldung}
<form method="post" class="box"><b>Neuer Benutzer</b><input type="hidden" name="art" value="neu">
<label>Name</label><input name="name" autocapitalize="off" required>
<label>Passwort (mind. 8 Zeichen)</label><input name="pw" type="password" autocomplete="new-password" required>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="admin" value="1" style="width:auto"> Admin (darf alles, auch Benutzer und Einstellungen verwalten)</label>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="ablaeufe" value="1" style="width:auto"> PKW und Tor-1-Automatik erlaubt</label>
<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" name="gaeste" value="1" style="width:auto"> darf Gastzugänge vergeben</label>
<p><button>Anlegen</button></p></form>
{zeilen}
"""
    return seite("Benutzer", inhalt)

@app.route("/einstellungen", methods=["GET", "POST"])
def einstellungen():
    if not g.user["admin"]:
        abort(403)
    meldung = ""
    if request.method == "POST":
        f, art = request.form, request.form.get("art")
        if art == "einstellungen":
            try:
                dr, pa = int(f.get("druecken_ms", DRUECKEN_MS)), int(f.get("pause_ms", PAUSE_MS))
                if not (100 <= dr <= 2000 and 0 <= pa <= 2000):
                    raise ValueError
                meta_set("druecken_ms", dr)
                meta_set("pause_ms", pa)
                rmod = "dienst" if f.get("relais_modus") == "dienst" else "direkt"
                rip, rschl = f.get("relais_ip", "").strip(), f.get("relais_schluessel", "").strip()
                if rmod == "dienst" and not re.fullmatch(r"(\d{1,3}\.){3}\d{1,3}", rip):
                    raise ValueError
                if rmod == "dienst" and not (rschl or meta_get("relais_schluessel").strip()):
                    raise ValueError
                meta_set("relais_modus", rmod)
                meta_set("relais_ip", rip)
                if rschl:                                  # leer = bisheriger Schlüssel bleibt
                    meta_set("relais_schluessel", rschl)
                pins_neu = {k: int(f.get(k, "0")) for k in ("gpio_tor1", "gpio_tor2", "gpio_auf", "gpio_stop", "gpio_zu")}
                if any(not (2 <= v <= 27) for v in pins_neu.values()) or len(set(pins_neu.values())) != 5:
                    raise ValueError                       # fünf verschiedene GPIO-Nummern von 2 bis 27
                pins_alt = alle_gpios()
                for k, v in pins_neu.items():
                    meta_set(k, v)
                if alle_gpios() != pins_alt:               # neue Pins: Relais-Verbindung neu aufbauen
                    s_alt = steuerung()
                    s_alt.relais.schliessen()
                    s_alt.relais = Relais()
                meta_set("schild", re.sub(r"[^\w ÄÖÜäöüß.-]", "", f.get("schild", "TOR"))[:16] or "TOR")
                adr = f.get("adresse", "").strip().rstrip("/")
                if adr and not re.fullmatch(r"https://[a-z0-9.-]+(:\d+)?", adr.lower()):
                    raise ValueError
                meta_set("adresse", adr)
                meldung = "<p class='ok'>Gespeichert.</p>"
            except ValueError:
                meldung = "<p class='fehler'>Bitte gültige Werte eingeben (Relais-IP im Format 192.168.x.x mit Schlüssel, Tastendruck 100–2000 ms, Pause 0–2000 ms, Adresse mit https://).</p>"
        elif art == "pos_neu":
            name = re.sub(r"\s+", " ", f.get("name", "")).strip()
            try:
                sek = int(f.get("sekunden", "").strip())
                zu = minuten(f["zu_min"]) if f.get("zu_min", "").strip() else None
                if not 1 <= sek <= 120 or (zu is not None and not 0.5 <= zu <= 240):
                    raise ValueError
            except ValueError:
                sek = None
            if not name or len(name) > 30 or not re.fullmatch(r"[\wäöüÄÖÜß .\-]+", name):
                meldung = "<p class='fehler'>Bitte einen Namen eingeben (höchstens 30 Zeichen, Buchstaben, Zahlen, Leerzeichen).</p>"
            elif name.lower() in POS_RESERVIERT:
                meldung = "<p class='fehler'>Dieser Name ist reserviert.</p>"
            elif sek is None:
                meldung = "<p class='fehler'>Hochfahren: 1–120 Sekunden. Schließen nach: 0,5–240 Minuten (z. B. 1,5) oder leer lassen.</p>"
            else:
                db().execute("INSERT INTO positionen(name,sekunden,zu_min) VALUES(?,?,?) ON CONFLICT(name) DO UPDATE SET sekunden=excluded.sekunden, zu_min=excluded.zu_min", (name, sek, zu))
                db().commit()
                protokoll(g.user["name"], f"Position „{name}“: {sek} s" + (f", zu nach {fmt_min(zu)} min" if zu else ""))
                meldung = f"<p class='ok'>Position „{esc(name)}“ gespeichert.</p>"
        elif art == "pos_weg":
            db().execute("DELETE FROM positionen WHERE id=?", (f.get("pid", ""),))
            db().commit()
            protokoll(g.user["name"], "Position gelöscht")
            meldung = "<p class='ok'>Position gelöscht.</p>"
        elif art == "push":
            tok, gespeichert = po_sauber(f.get("po_token", "")), meta_get("po_token").strip()
            g.push_token = tok if (f.get("aktion") == "test" or (tok and not re.fullmatch(r"[A-Za-z0-9]{20,40}", tok))) else ""
            key = (db().execute("SELECT po_key FROM benutzer WHERE id=?", (g.user["id"],)).fetchone()[0] or "").strip()
            if tok and not re.fullmatch(r"[A-Za-z0-9]{20,40}", tok):
                meldung = f"<p class='fehler'>Das ist kein gültiger App-Token (angekommen: {len(tok)} Zeichen, erwartet: 30 Buchstaben und Zahlen). Bitte nur den „API Token/Key“ von pushover.net kopieren.</p>"
            elif f.get("aktion") == "test":
                if not (tok or gespeichert):
                    meldung = "<p class='fehler'>Zuerst den App-Token eintragen.</p>"
                elif not key:
                    meldung = "<p class='fehler'>Zuerst unter „Mein Konto“ deinen Pushover User Key eintragen.</p>"
                else:
                    ok, msg = push_senden(tok or gespeichert, key, "Torsteuerung", "✅ Test – Pushover funktioniert.", app_adresse()[0])
                    hinweis = " Der Token ist noch nicht gespeichert – dafür „Speichern“ drücken." if ok and tok and tok != gespeichert else ""
                    meldung = (f"<p class='ok'>Test gesendet – ist die Nachricht auf dem Handy angekommen?{hinweis}</p>" if ok
                               else f"<p class='fehler'>Pushover meldet: {esc(msg)}</p>")
            elif tok:
                meta_set("po_token", tok)
                meldung = "<p class='ok'>Token gespeichert.</p>"
            else:
                meldung = "<p class='ok'>Token unverändert.</p>" if gespeichert else "<p class='fehler'>Bitte den App-Token eintragen.</p>"
        db().commit()
        if art == "einstellungen":
            protokoll(g.user["name"], "Einstellungen geändert")
    pkw, auto = zeiten()
    ahoch = auto_hoch_s()
    rm = relais_modus()
    rm_direkt = " selected" if rm == "direkt" else ""
    rm_dienst = " selected" if rm == "dienst" else ""
    rschl_tip = "(gespeichert)" if meta_get("relais_schluessel").strip() else "(noch nicht eingetragen)"
    g_tor1, g_tor2, g_auf, g_stop, g_zu = gpio_tor(1), gpio_tor(2), gpio_taste("auf"), gpio_taste("stop"), gpio_taste("zu")
    dr, pa = druckzeiten()
    inhalt = f"""<p><a class="back" href="/">‹ Zurück</a></p><h1>Einstellungen</h1>{meldung}
<form method="post" class="box"><input type="hidden" name="art" value="einstellungen">
<style>.reiter-btn{{width:auto;padding:8px 12px;margin:0 6px 10px 0;background:#555}}.reiter-btn.an{{background:#2a7d46}}</style>
<div><button type="button" class="reiter-btn an" data-reiter="r-taste">Tastendruck</button><button type="button" class="reiter-btn" data-reiter="r-relais">Relais</button></div>
<div id="r-taste" class="reiter-inhalt"><b>Tastendruck</b>
<label>Tastendruck am Handsender: so lange wird eine Taste gedrückt (Millisekunden, 400 = 0,4 s)</label><input name="druecken_ms" inputmode="numeric" value="{dr}">
<label>Pause zwischen Tor-Taste und Hoch/Stopp/Runter (Millisekunden)</label><input name="pause_ms" inputmode="numeric" value="{pa}">
</div>
<div id="r-relais" class="reiter-inhalt" hidden><b>Relais</b>
<label>Wo hängen die Relais?</label>
<select name="relais_modus" style="padding:8px"><option value="direkt"{rm_direkt}>direkt an diesem Gerät (Standard, Pi mit Relais)</option><option value="dienst"{rm_dienst}>über Relais-Dienst auf einem anderen Pi im Heimnetz</option></select>
<label>IP-Adresse des Pi mit den Relais (nur bei „über Relais-Dienst“)</label><input name="relais_ip" inputmode="numeric" placeholder="192.168.178.xx" value="{esc(meta_get('relais_ip'))}">
<label>Schlüssel des Relais-Dienstes {rschl_tip} – leer lassen = unverändert</label><input type="password" name="relais_schluessel" autocomplete="off" autocapitalize="off" spellcheck="false" data-1p-ignore data-lpignore="true" placeholder="Schlüssel aus der .env auf dem Relais-Pi">
<b>GPIO-Pins</b> <span class="muted">(nur bei „direkt an diesem Gerät“, Standard in Klammern)</span>
<label>Tor 1 (4)</label><input name="gpio_tor1" inputmode="numeric" value="{g_tor1}">
<label>Tor 2 (17)</label><input name="gpio_tor2" inputmode="numeric" value="{g_tor2}">
<label>Hoch (18)</label><input name="gpio_auf" inputmode="numeric" value="{g_auf}">
<label>Stopp (27)</label><input name="gpio_stop" inputmode="numeric" value="{g_stop}">
<label>Runter (22)</label><input name="gpio_zu" inputmode="numeric" value="{g_zu}">
</div>
<b>Allgemein</b>
<label>Schriftzug unten am Handsender</label><input name="schild" value="{esc(meta_get('schild', 'TOR'))}" maxlength="16">
<label>Adresse von unterwegs (für Gast-Links und den Kurzbefehl-Link in „Mein Konto“; leer = automatisch)</label><input name="adresse" placeholder="https://torsteuerung.xxxx.myfritz.net" value="{esc(meta_get('adresse'))}">
<p><button>Speichern</button></p></form>
<script>{{document.querySelectorAll('.reiter-btn').forEach(function(b){{b.onclick=function(){{document.querySelectorAll('.reiter-btn').forEach(function(x){{x.classList.toggle('an',x===b)}});document.querySelectorAll('.reiter-inhalt').forEach(function(d){{d.hidden=(d.id!==b.dataset.reiter)}});}};}});}}</script>
{positionen_box(request.form.get("art") == "pos_neu")}
<form method="post" class="box"><input type="hidden" name="art" value="push"><b>Push-Meldungen (Pushover)</b>
<label>App-Token {'<span class="ok">(gespeichert)</span>' if meta_get("po_token").strip() else '<span class="muted">(noch nicht eingetragen)</span>'} <span class="muted">– derselbe wie in der Maschinen-App geht auch; leer lassen = unverändert</span></label>
<input type="password" name="po_token" value="{esc(g.get('push_token', ''))}" autocomplete="off" autocapitalize="off" spellcheck="false" data-1p-ignore data-lpignore="true" placeholder="App-Token von pushover.net">
<p class="muted">„Test senden“ schickt eine Nachricht an deinen Pushover User Key (siehe „Mein Konto“) – mit dem Token oben, auch wenn er noch nicht gespeichert ist. Wer welche Meldungen bekommt, stellst du unter „Benutzer“ ein.</p>
<div class="zeile"><button name="aktion" value="speichern">Speichern</button><button class="grau" name="aktion" value="test">Test senden</button></div></form>
{update_kasten()}
<p class="muted">Version {VERSION}{' · Simulationsmodus (keine Relais)' if steuerung().relais.sim else ''}</p>
{f'<p class="fehler">Relais-Fehler: {esc(steuerung().relais.fehler)}</p>' if steuerung().relais.fehler else ''}"""
    return seite("Einstellungen", inhalt)

def positionen_box(offen=False):
    """Einstellungen: Positionen (Höhen) fürs Tor, beliebig viele – PKW und Automatik sind ganz normale Einträge. Im Kurzbefehl über das Feld position."""
    auto = zeiten()[1]
    klick = ("var d=document.getElementById('pos-neu'),f=d.querySelector('form'),b=this;d.open=true;f.name.value=b.dataset.n;f.sekunden.value=b.dataset.s;"
             "f.zu_min.value=b.dataset.z;d.scrollIntoView({behavior:'smooth',block:'center'});f.sekunden.focus()")
    def zeile(pid, name, sek, zu):
        daten = f'data-n="{esc(name)}" data-s="{sek}" data-z="{fmt_min(zu) if zu else ""}"'
        text = f"{sek} s hoch" + (f" · zu nach {fmt_min(zu)} min" if zu else "")
        return (f'''<form method="post" class="zeile" style="margin:6px 0;justify-content:space-between"><input type="hidden" name="art" value="pos_weg"><input type="hidden" name="pid" value="{pid}">
<span {daten} style="cursor:pointer;flex:1" onclick="{klick}"><b>{esc(name)}</b> <span class="muted">· {text}</span></span>
<span class="zeile"><button type="button" class="grau" style="padding:6px 12px;min-height:36px" {daten} onclick="{klick}">Ändern</button><button class="rot" style="padding:6px 12px;min-height:36px">Löschen</button></span></form>''')
    eigene = "".join(zeile(*r) for r in db().execute("SELECT id, name, sekunden, zu_min FROM positionen ORDER BY sekunden, name"))
    return f"""<div class="box"><b>Positionen</b>
<p class="muted">Eine Position ist eine Höhe: das Tor fährt so viele Sekunden hoch und bleibt dann stehen. Nur wenn du im Kurzbefehl zusätzlich „Automatik“ wählst, schließt es nach der angegebenen Zeit von selbst wieder. Im Kurzbefehl gibst du nur den Namen der Position an. Die Tasten <b>PKW</b> und <b>Automatik</b> auf der Startseite nehmen die Positionen mit diesen Namen.</p>
{eigene or '<p class="muted">Noch keine Positionen.</p>'}
<details id="pos-neu" style="margin-top:8px;border-top:1px solid #333;padding-top:8px"{' open' if offen else ''}><summary><b>＋ Neue Position hinzufügen</b> <span class="muted">(zum Ändern die Position oben antippen)</span></summary>
<form method="post"><input type="hidden" name="art" value="pos_neu">
<label>Name (z. B. Traktor)</label><input name="name" maxlength="30" autocapitalize="words" required>
<label>Hochfahren: … Sekunden</label><input name="sekunden" inputmode="numeric" required>
<label>Bei Automatik schließt das Tor nach … Minuten <span class="muted">(leer = Standard, {fmt_min(auto)} min; auch 1,5 möglich)</span></label><input name="zu_min" inputmode="decimal">
<p><button>Position speichern</button></p></form></details></div>"""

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
    """Prüfen und Einspielen – das Ergebnis erscheint direkt im Kasten „Updates“ in den Einstellungen."""
    if not g.user["admin"]:
        abort(403)
    art = request.form.get("art")
    zurueck = redirect("/einstellungen#updates")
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

@app.route("/verlauf")
@app.route("/protokoll")
def protokoll_seite():
    """Wer hat wann welches Tor bedient – nach Tagen sortiert, wahlweise nur Torbewegungen oder alles."""
    if not g.user["admin"]:
        abort(403)
    alles = request.args.get("alles") == "1"
    rows = db().execute("SELECT * FROM protokoll ORDER BY id DESC LIMIT 1000").fetchall()
    if not alles:
        rows = [r for r in rows if r["was"].startswith(("Tor ", "Ablauf"))]
    teile, tag = [], None
    for r in rows[:400]:
        d, _, uhr = (r["zeit"] or "").partition(" ")
        if d != tag:
            if tag is not None:
                teile.append("</table></div>")
            tag = d
            teile.append(f'<div class="box"><b>{esc(d)}</b><table>')
        teile.append(f"<tr><td style='white-space:nowrap;width:1%'>{esc(uhr[:5])}</td><td><b>{esc(r['wer'])}</b><br>"
                     f"{esc(r['was'])}{'' if r['ok'] else ' <span class=fehler>(Fehler)</span>'}</td></tr>")
    if tag is not None:
        teile.append("</table></div>")
    knopf = lambda an, text: (f'<a class="btn" href="/verlauf{"?alles=1" if an else ""}" style="padding:8px 14px;min-height:36px">{text}</a>' if an == alles
                              else f'<a class="btn grau" href="/verlauf{"?alles=1" if an else ""}" style="padding:8px 14px;min-height:36px">{text}</a>')
    return seite("Verlauf", f"""<p><a class="back" href="/">‹ Zurück</a></p><h1>Verlauf</h1>
<div class="zeile">{knopf(False, "Torbewegungen")}{knopf(True, "Alles")}</div>
<p class="muted">Wer wann welches Tor bedient hat – auch Gäste (mit Gastname) und Kurzbefehle.</p>
{"".join(teile) or '<div class="box muted">Noch nichts.</div>'}""")

# ---------- Symbol & Web-App ----------
ICON = base64.b64decode(
    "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"
    "unnrxo07d26fPHnq7Llzi0tLBlMaeitNJOs9/NOkkREWy7JUFUduUk7urt2+dvXK3bvrJ06cfO8Xf8nZc2ezLJtMyrIqzYMIQCeT"
    "8drd9cuXL7/04ou3bt667777Tpw6NT09Y7bsdvanPD3QlAqXsjsOXNNNB0wtSNCkRFZVTeQQwHtnsdjOO6vBNNFSCNAgaD3qAf4Y"
    "LwFQs8JFIo7RnNtEXaq2iYwIPRlPWk/YVvnB3FoDHbAiiWxRKt5THqgqR3bebW9vXX75pcuXX7n//P1vf/s7Z2bn9vf37qzdrUMt"
    "Ka/XVgx2Ot1HH33s/vPnX3zxxavXrg729x586KFjx08QOVFxzbygsUw5GJ6KJMBUVZ1zg8H+9evXXnrxUqfT/Zo//9/cd9/59Y3N"
    "azduDAZDjhZEYMotyrybmZ17/Rue2tnefvHFS88//9xkMjl///1TM7MpPS/NBJqwTdWmyzeWnqQNyHpgF5fU0lpXJRKKgve+nJQ2"
    "OWGWFFoOYNP0Jm3maAP8MVqlW9+ZTLpFI3MG4L0PISCRCiO6siw5+aUJ0D1lTxJ9GzdGEIHZ8g/pHsc0BUB0ePfu2suXLt69u/an"
    "//Sfec2Tr7l6/dqzz31GVImInGtnXKLKzGVV6b5kmb9w4aHFpaVPf+qTn/7Up5j5xMnTmfeq90bDYOvfpg0NQVWJ3GA4uHrl8qVL"
    "ly5cuPCV73v/7t7eH3z0o5a3ZxwIQrAcAmEe1/VwODIe6Gte85rrN25cfuXlGOoLDz8yNTMbYyRCMzo3HabBpCnduIF0G1Zzes/E"
    "4xAJVW3J5EQ0qUvnqDGWFGNSOeeEWQ7pFODwbgBtbF/TQB/Uhqbm2EOEoEqO6rq0HHnLOLFaxyZlDcNHkiMIoWhjf9tCQAib63cv"
    "Pv/s5sbGX/j6b1heWXn6mWfqUDvvbdbVqmztY7mpLcqqLsuy3++/7vVveObpTzz37LNF0Vk9dlxbEW7bcdrIucHyiWhSTq5dvXzp"
    "0qXXv+7173vfV37qU5+6dee29978epGQOXmGAgCSo8ZDdzwaOedPnzpV5NkLL7zgvH/woYe7vX4TBg7N/YaIqGhJyS1R9N7BtljN"
    "VgcOHDudDoBaIKRxDc3/0XI9vPOHdAJwiOcAkIJJ1BsAn04sFznGGG0MLArkXFVOYgigyRur1YEb31OT109KhTAfB6Jkn+/IjYeD"
    "y5dfvnP79vvf/4Gp6emnn36aRUx6fwDaW7SYWWSm8iy1nkZGevTRxybl5NKli8PBIAUYtxBTA8MoqIC5NujdtdsvvfjS/efv/zNf"
    "9mUf/dhH7q7fLYrCFllVVxsbG3t7u4ho4cE7u9t7e3stbM8SB4PB/MLi+fP3v3Ll8q2bNwyhSoVe2qvAybb3wHAP20G3tpNgijFw"
    "jImKgcTMRM4uHpBksUHJIvewPv6QvnSzbM58RuRsaBUjdzqWX1sbKdQR1XUdYsgyr9JKflPVnXo+xRYBMQwyCicwnvnO7VvXrlx5"
    "29vevri49MlPfarT6TKzjWRjiGVZ3esDp6qAmvvcZz5aSJJqXVbe+QceuHDx4gvXr1+78NDD5Hxy7zGlGbVehYCE21tb165eKYri"
    "i7/4S555+umtnR3vfQwREHd2dpaWl7/yA1/9pje/5djqSpblk8nk0qUXf+U//NKHf+93Hbler1tOxkRuOBwuLi3u7Oy88vLLs/Pz"
    "S8ur2sKdZkcH2PSsB5CX/c2+LSLqvA8hpPgCgMiBmdN5r00omHeAGIWR8JDugkPcBJuqy/uUDCDCIdTWFaCYPybGKtahLopCgVvc"
    "vWnY0FysUoQ8UiuaAQDn/d7O9vXr1+bm5h599LHnn38OCUMISIDkhoPBzOzs6bNnDSQFRZsag8rG5sadO2vdTkfMOlekYu73+0tL"
    "S6+88tLx4ycWFpcksYZaRyw1n866ru/cvrO5sfneL3nv+vr6rdt3ev1eDBER9wf7X/plX/aX/+q33r27/rsf+p2b16/HEBcWFl77"
    "+jd879/+/kuXXvjh/+UHXn7pxfvvf+DO7dsiPKmq4ydOvPD8c7dv3ZybX3TOmYs1NADxPZOyNPVTbcJhmoupqqtkpkQNo46oSdSE"
    "1twl1AHQH/UAf8yjMBBW58g1weuhrnvdniMnLKmKQRSVuq7t1jZZSdMLoKqgghHf00LQhiMJKMxbW5u7Ozuf//nvXt/YmJRlXhQC"
    "0ZEfDQbvfe+XfOMHv2lnZ6eOFpinAOCd84QLi4v/9t/+m3/+z/5ZUeTGvRfRug5LS8tbW5tra7cXFheh0R+0GWZWXo+Gg9u3bq2u"
    "rq6urj5/8aLPfB2CI7e3v/fBv/jf/nd/6S99/w/8wL/5P38xhICAMUTn6Gd/5qcfeviRv/G93/cjP/oPf/PXf/3M2bPf813fiQgc"
    "YpZli4tLd27fue/8A7Oz8wIt86j9cpPxg+VEJSVa244A1FVlUgnnHLOI8D2x5eoaniqLKh3eJvhwcjhUVIHJIlMt/hHJfLqhqTCs"
    "Lqmq0jknHLWVe6cFh81yB2ltURoWTKiqu2tr09PTS0vLN27dJKIYo/fZZDS+//z93/4df+37vu9vffjDf4AEoTYqHjjvVeX8+fP/"
    "4Ed/9JPPfPKjH/mDfr9XV9GSQ4s8n5qaXrtz5/4HLmRZjvfEMTYVFOzv7e0P9h977K0bm5tm9khEu4Pdd3/he775r/yV7/rO7/y1"
    "X/vVmemZPMunZ2amp2du3rwhkV968dK3/ZVv/omf/Kk//7Vf9/xzz+VFMRmPLNZubn5+a2tzZ3t7bn4RhA+I2fdqaO6RBzR8JDDf"
    "gKqs7ODPMi8pCQlFJcaIoADkvSdKxvKHdCHRoaUC2U/O3D+hZfeGEEwrk8heAHVVNeFw1Bo/aAM9HrilIyA0tuBEo9F4e2vz2Opq"
    "VZcxRAuVGAwHt2/f/vNf9/X/6dd/41d+5VezPLPglizLsswTQpZlH//4x37+5//V137DN2xtb+1s76gRE0QBYG52dnd3dzgYAKJ8"
    "dn49Ioa63tvby7yf6k9tbW8bdlnVtfPZX/6Wb/2Z//1nfu1Xf3VxYfH8+fuLovP+r/rAP/3pnzl77r5jJ453Ot3Xv+GNvf703v7+"
    "uXPn5hcWQoigyix5UXSKztbWpprdXfP1ygFLAu3vrTK4yY9BBbXUBbsv6qrGg+symQ0bcgqAjS/vUQn0x8iGAP4sKWAdAwD0+v2q"
    "rkHU2jIkqqoqpWAIg6JiysuAZPlgJsnUmD+bcFgGg/2yLGfmZkfDkYg4wroOjz7++AMPPnj/gw/+99/x7UgwHAwsPjvZTRMigHf+"
    "5//lv/inX/zT3/ld3/3KSy9/7CMflshkvsrdXoxxfzCYX1yyw1jv0cqEEPb39vv9PiDUdW0A5XCw//bP+/ys0/mZn/npbrfX6/W/"
    "92//7U6n2+tNMev/8vf/1yIvfuFf/Yt/+k/+8QsvPHfmzJnHn3jynjwoIcBur7e/vx9isNhMbGnZyZ8uWRKlnjixXJNLV12X3nll"
    "dt7XdZ1G6QraxpYlw7pD/PhD/NrRSGyYTKERI8fxaCTMiaQeAhFV5URFMSVCwL3mlQm/NgF6IsMnP/JyMjE32clk0hiqw7d+x197"
    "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"
    "yU9Ojtu2ravqB+++89f/2n87XVtTLhhnmY2z7uj48D/9z//yG5/7XNd3CppX97r3/enJ8ac+/ZmqbuaLQwJKKOoULcSCZnt7Z3Nz"
    "8+joqJlMTL5rnp2dnhwfvffDH/zSV77yb/+7v/53/vbfEpb3f/Sjd95+e7a+Hrzf3tr+K3/1N77+9T/7l/6j/2DvyePpdKZjKTR0"
    "cnyCiDeev9l3XZJel0tAogRKSqajpG7FxFLD4HtNbDHOpJofkIiWy6WK85TOhkjxMrdB8ebLr17WE4AIJRLIcrno+957H32Yrq/d"
    "evGl4+OTqqrOTk8R4fT0+DOf/dzLn3i179qSI5K7nzCeC5SxlIgoGOsPv/2t5WJ+/foNIgOIlXNXrl1zrjo/Pzs/nytuPqeXDB+l"
    "ruutra3I8dGDh957VZIdHR0eHR/92r/159fXN+eLuc2x1Umfly7f8OP33//uP/3OlStX1tc3yJgY4rXr11999VP/1x/+wX/yn/3l"
    "f+cv/vvvvPP9f/D3/97dO3eY4+bm5s984Yu/8vVfPTo8+M3f+K/efef762trPoTU40K8c/vD68+/8K9+9V87Pzlxzmmll2dhJQix"
    "WKIp94qkqqr3fvDu3qOHG1vbk6Y2xh7sH2xsbe4/3Vsul0RkrbXWIhELTGZr8dJugkt8AjCzM7ap3Prm5uHBwfnZ2Wy2gQg+BA3H"
    "RUJJ0QZdipkdHGGj/LNRK1APAO11NJPpJ1999Tv/5B+fn5+tr28QGu/9nQ8/BBDnautMyF30JLVP5QV2XXt4sA8Axhgk0LnE4eHh"
    "K598dWtr5+TkxDqb0OyQSdSpSYQ3nr957+6do8PDyWRaGbLW7D99+uTRo7qq//pf+83f/dv/61/49X/vL/z6X9ze2iSitu3u3Ln9"
    "P/z3/93f/9/+bgx+NlvzwRcGwOHBPou89tnP9l3HSrAA1DheydnRWuSUGOqRSgiThopjSh4A6NoWiWazWdf3zWS6s7tzfnoahOJl"
    "PgIu8xwAAIjqyaSp6yM80sHkbDYrrF9DGFjL2U5wiPeEUnsM0fiKyI5QGAIgMfKNmy++eOvx/Xv36rquqhoRq8rlKKE4lpZJDmHT"
    "tklVVSwCwojEMe7vPZ1Mp5/7/Bfn8/OCiMGy63IwFjPbqnr9jc/+oz/89unpye7uFb3Yu6oKHDc21t9/74e/+Rv/5ebW1u7uFevc"
    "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"
    "RU5ErkJggg==")

@app.route("/icon.png")
@app.route("/apple-touch-icon.png")
def icon():
    return Response(ICON, mimetype="image/png", headers={"Cache-Control": "public, max-age=604800"})

@app.route("/manifest.webmanifest")
def manifest():
    return jsonify(name="Torsteuerung", short_name="Tor", start_url="/", display="standalone",
                   background_color="#121516", theme_color="#16191b",
                   icons=[{"src": "/icon.png", "sizes": "256x256", "type": "image/png"}])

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
        pw = getpass.getpass("Neues Passwort (mind. 8 Zeichen): ")
        if len(pw) < 8 or pw != getpass.getpass("Noch einmal: "):
            sys.exit("Zu kurz oder nicht gleich – nichts geändert.")
        c.execute("UPDATE benutzer SET pw_hash=?, sitzung=COALESCE(sitzung,0)+1 WHERE name=?", (pw_hash(pw), name))
        c.execute("DELETE FROM login_fehler")
        c.commit()
        sys.exit("Passwort gesetzt.")
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", "8080")))
