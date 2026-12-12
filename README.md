# Torsteuerung

Web-App für Hoftore: Ein Raspberry Pi drückt über Relais die Tasten eines vorhandenen Funk-Handsenders. Bedient wird im Browser oder als App auf dem Handy-Homescreen, die Oberfläche sieht aus wie der Handsender.

- Tor 1 / Tor 2 wählen, dann Hoch, Stopp, Runter, mit LED-Rückmeldung
- Abläufe „PKW“ (Tor 1 öffnen, nach x Sekunden Stopp) und „Tor 1 Automatik“ (öffnen, Stopp, nach x Minuten schließen), pro Benutzer freigebbar
- Gastzugänge für Lieferanten: Link für bestimmte Tore, 1–24 Stunden gültig, jederzeit zurückziehbar
- iPhone-Kurzbefehle mit persönlichem Schlüssel
- Protokoll: wer hat wann was gedrückt
- Updates aus GitHub direkt in der App (Verwaltung → Nach Update suchen)
- Sicherheit: Anmeldung (Argon2/scrypt), Login-Sperre, Anfragebremse, nur https von außen, Schutz vor fremden Seiten, Sicherheits-Header

## Verdrahtung

| Taste am Handsender | GPIO (BCM) |
| --- | --- |
| 1 (Tor 1) | 4 |
| 2 (Tor 2) | 17 |
| Hoch | 18 |
| Stopp | 27 |
| Runter | 22 |

Relaismodul aktiv-low (LOW = Taste gedrückt), jede Taste 1 Sekunde. Andere Pins: oben in `tor.py` bei `TORE` und `TASTEN` ändern.

## Installation

Raspberry Pi OS Lite (Pi 2: 32-bit) mit dem Raspberry Pi Imager aufspielen, SSH einschalten. Dann per SSH auf dem Pi, als normaler Benutzer:

```
curl -fsSL https://raw.githubusercontent.com/Fendt211/torsteuerung/main/install-tor.sh | bash
```

Das Skript fragt nach der MyFRITZ!-Adresse des Pi (für das https-Zertifikat) und nach der IP einer weiteren App, deren Zertifikatsprüfung über Port 80 weitergereicht werden soll (Enter = Standard, `-` = keine).

FRITZ!Box: Portfreigaben TCP **80** (Zertifikat) und TCP **443** (App) auf den Pi. Danach `sudo reboot` und im eigenen WLAN die Adresse öffnen, ersten Admin anlegen.

## Nützliche Befehle

| Wofür | Befehl |
| --- | --- |
| Läuft die App? | `systemctl status tor` |
| Neu starten | `sudo systemctl restart tor` |
| Fehlermeldungen | `journalctl -u tor -n 30` |
| Passwort im Notfall neu setzen | `cd ~/tor && python3 tor.py --passwort NAME` |
| Vorherige Version zurück | `cp ~/tor/tor.py.vorher ~/tor/tor.py && sudo systemctl restart tor` |
