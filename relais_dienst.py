"""Relais-Dienst für den Tor-Pi (Vorbereitung, noch nicht im Betrieb).

Der Pi macht nur noch das Relais. Die Torsteuerung läuft später auf dem NUC und schickt
Befehle übers Heimnetz. Dieser Dienst nimmt nur Befehle von der NUC-IP an und nur mit Schlüssel.

Start (später, als eigener Dienst):  RELAIS_SCHLUESSEL=... RELAIS_ERLAUBT=192.168.178.102 python3 relais_dienst.py
Aufruf vom NUC:  POST /druecken  (JSON: {"pin": 4, "ms": 400})   Header: X-Relais-Schluessel
"""
import hmac, json, os, threading, time
from http.server import BaseHTTPRequestHandler, HTTPServer

from gpiozero import OutputDevice

SCHLUESSEL = os.environ.get("RELAIS_SCHLUESSEL", "")
ERLAUBT = set(os.environ.get("RELAIS_ERLAUBT", "").split(","))
PORT = int(os.environ.get("RELAIS_PORT", "8765"))
ERLAUBTE_PINS = {int(x) for x in os.environ.get("RELAIS_PINS", "4,17,18,22,27").split(",")}   # wie die GPIO-Pins in der Tor-App
MAX_MS = 2000

pins = {p: OutputDevice(p, active_high=False, initial_value=False) for p in ERLAUBTE_PINS}
sperre = threading.Lock()

class Handler(BaseHTTPRequestHandler):
    def _antwort(self, code, daten):
        body = json.dumps(daten).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        if self.client_address[0] not in ERLAUBT:
            return self._antwort(403, {"ok": False, "fehler": "Nicht erlaubt"})
        if not SCHLUESSEL or not hmac.compare_digest(self.headers.get("X-Relais-Schluessel", ""), SCHLUESSEL):
            return self._antwort(403, {"ok": False, "fehler": "Schlüssel falsch"})
        if self.path != "/druecken":
            return self._antwort(404, {"ok": False, "fehler": "Unbekannt"})
        try:
            d = json.loads(self.rfile.read(int(self.headers.get("Content-Length", "0"))) or b"{}")
            pin, ms = int(d["pin"]), int(d.get("ms", 400))
        except (ValueError, KeyError, TypeError):
            return self._antwort(400, {"ok": False, "fehler": "Ungültige Eingabe"})
        if pin not in ERLAUBTE_PINS or not (100 <= ms <= MAX_MS):
            return self._antwort(400, {"ok": False, "fehler": "Pin oder Dauer nicht erlaubt"})
        with sperre:                        # eine Taste nach der anderen
            pins[pin].on()
            try:
                time.sleep(ms / 1000)
            finally:
                pins[pin].off()
        self._antwort(200, {"ok": True})

    def log_message(self, *a):
        pass

if __name__ == "__main__":
    HTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
