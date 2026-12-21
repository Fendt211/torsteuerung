#!/bin/bash
# Installiert den Relais-Dienst auf einem frischen Raspberry Pi OS Lite (Vorbereitung, noch nicht getestet).
# Aufruf auf dem Pi:  bash relais_install.sh NUC_IP
set -e
NUC_IP="${1:?Bitte die IP des NUC angeben, z. B. 192.168.178.102}"
ZIEL="/home/$(whoami)/relais"

sudo apt-get update -q
sudo apt-get install -y -q python3-gpiozero
mkdir -p "$ZIEL"
curl -fsSL https://raw.githubusercontent.com/Fendt211/torsteuerung/relais-dienst-vorbereitung/relais_dienst.py -o "$ZIEL/relais_dienst.py"

SCHLUESSEL="$(openssl rand -hex 32)"
umask 077
printf 'RELAIS_SCHLUESSEL=%s\nRELAIS_ERLAUBT=%s\nRELAIS_PORT=8765\n' "$SCHLUESSEL" "$NUC_IP" > "$ZIEL/.env"
umask 022

sudo tee /etc/systemd/system/tor-relais.service >/dev/null <<UNIT
[Unit]
Description=Torsteuerung Relais-Dienst
After=network-online.target
Wants=network-online.target

[Service]
WorkingDirectory=$ZIEL
EnvironmentFile=$ZIEL/.env
ExecStart=/usr/bin/python3 -I $ZIEL/relais_dienst.py
Restart=always
User=$(whoami)

[Install]
WantedBy=multi-user.target
UNIT
sudo systemctl daemon-reload
sudo systemctl enable --now tor-relais.service

echo "=== Relais-Dienst läuft. Schlüssel steht in $ZIEL/.env (bitte für die Tor-App auf dem NUC notieren). ==="
