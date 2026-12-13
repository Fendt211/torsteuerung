#!/bin/bash
# =====================================================================
#  Torsteuerung – Installation auf einem frischen Raspberry Pi OS Lite
#
#  Direkt von GitHub (auf dem Tor-Pi, als normaler Benutzer, nicht als root):
#     curl -fsSL https://raw.githubusercontent.com/Fendt211/torsteuerung/main/install-tor.sh | bash
#  Oder: install-tor.sh und tor.py in denselben Ordner kopieren, dann:  bash install-tor.sh
#
#  Danach:  im eigenen WLAN  http://<IP-des-Pi>:8080  (vor dem Zertifikat)
#           bzw.             https://<MyFRITZ-Adresse-des-Pi>  (mit Zertifikat)
#  -> ersten Admin anlegen
# =====================================================================
set -e

BENUTZER="${SUDO_USER:-$(whoami)}"
HEIM="$(getent passwd "$BENUTZER" | cut -d: -f6)"
ZIEL="$HEIM/tor"
QUELLE="${QUELLE:-https://raw.githubusercontent.com/Fendt211/torsteuerung/main}"
HIER="$(cd "$(dirname "$0")" 2>/dev/null && pwd || pwd)"

if [ "$BENUTZER" = "root" ]; then
  echo "Bitte als normaler Benutzer starten (nicht als root)."; exit 1
fi

echo
echo "=== Torsteuerung wird eingerichtet ==="
echo "Benutzer: $BENUTZER   Ordner: $ZIEL"
echo

echo "[1/6] Programme installieren (dauert ein paar Minuten) ..."
sudo apt-get update -qq
sudo apt-get install -y -qq python3-flask gunicorn python3-gpiozero python3-lgpio sqlite3 curl openssl \
     nginx-light certbot >/dev/null 2>&1 || sudo apt-get install -y -qq python3-flask gunicorn python3-gpiozero python3-lgpio sqlite3 curl openssl nginx certbot >/dev/null
sudo apt-get install -y -qq python3-argon2 unattended-upgrades >/dev/null || true
printf 'APT::Periodic::Update-Package-Lists "1";\nAPT::Periodic::Unattended-Upgrade "1";\n' | sudo tee /etc/apt/apt.conf.d/20auto-upgrades >/dev/null
sudo usermod -aG gpio "$BENUTZER"

echo "[2/6] App kopieren ..."
mkdir -p "$ZIEL"
if [ -f "$HIER/tor.py" ] && [ "$HIER" != "$ZIEL" ]; then
  cp "$HIER/tor.py" "$ZIEL/tor.py"
else
  curl -fsSL "$QUELLE/tor.py" -o "$ZIEL/tor.py"
fi
python3 -c "import ast,sys; ast.parse(open('$ZIEL/tor.py').read())" || { echo "FEHLER: tor.py ist kaputt."; exit 1; }
if [ ! -f "$ZIEL/.env" ]; then
  umask 077
  echo "TOR_SECRET_KEY=$(openssl rand -hex 32)" > "$ZIEL/.env"
  umask 022
fi
chown -R "$BENUTZER":"$BENUTZER" "$ZIEL"
chmod 700 "$ZIEL"; chmod 600 "$ZIEL/.env"

echo "[3/6] Relais beim Einschalten sicher aus ..."
CFG=/boot/firmware/config.txt; [ -f "$CFG" ] || CFG=/boot/config.txt
if ! grep -q "^gpio=4,17,18,22,27=op,dh" "$CFG"; then
  echo "gpio=4,17,18,22,27=op,dh" | sudo tee -a "$CFG" >/dev/null     # Pins gleich beim Booten HIGH = Relais aus
fi

echo "[4/6] Dienst einrichten ..."
sudo tee /etc/systemd/system/tor.service >/dev/null <<EOF
[Unit]
Description=Torsteuerung
After=network-online.target
Wants=network-online.target

[Service]
User=$BENUTZER
SupplementaryGroups=gpio
WorkingDirectory=$ZIEL
EnvironmentFile=-$ZIEL/.env
AmbientCapabilities=CAP_NET_BIND_SERVICE
UMask=0077
NoNewPrivileges=yes
PrivateTmp=yes
ProtectSystem=full
ProtectKernelTunables=yes
ProtectControlGroups=yes
ExecStart=/bin/sh -c 'if [ -f cert.pem ] && [ -f key.pem ]; then exec gunicorn -w 1 --threads 8 --timeout 60 --certfile cert.pem --keyfile key.pem -b [::]:443 tor:app; else exec gunicorn -w 1 --threads 8 --timeout 60 -b 0.0.0.0:8080 tor:app; fi'
Restart=always
RestartSec=3

[Install]
WantedBy=multi-user.target
EOF

echo "[5/6] Port 80: nur Zertifikate (Tor + Weiterleitung an die Maschinen-App) ..."
read -r -p "MyFRITZ-Adresse des Tor-Pi (z. B. torsteuerung.xxxx.myfritz.net, leer = später): " TORHOST < /dev/tty || TORHOST=""
TORHOST="$(echo "$TORHOST" | sed -e 's#^https\?://##' -e 's#[:/].*##' | tr 'A-Z' 'a-z')"
read -r -p "IP der Maschinen-App für deren Zertifikat [192.168.178.101, '-' = keine]: " NUC < /dev/tty || NUC=""
NUC="${NUC:-192.168.178.101}"
sudo mkdir -p /var/www/acme
if [ "$NUC" != "-" ]; then
  ANDERE="location /.well-known/acme-challenge/ { proxy_pass http://$NUC; proxy_set_header Host \$host; }"
else
  ANDERE="location /.well-known/acme-challenge/ { return 404; }"
fi
sudo tee /etc/nginx/sites-available/tor >/dev/null <<EOF
# Port 80 macht nur noch zwei Dinge: Zertifikats-Prüfung und Umleitung auf https.
server {
    listen 80 default_server;
    listen [::]:80 default_server;
    # alle anderen Namen (z. B. maschinen.xxx.myfritz.net): Prüfung an die Maschinen-App weiterreichen
    $ANDERE
    location / { return 444; }
}
server {
    listen 80;
    listen [::]:80;
    server_name ${TORHOST:-tor.invalid};
    location /.well-known/acme-challenge/ { root /var/www/acme; }
    location / { return 301 https://\$host\$request_uri; }
}
EOF
sudo rm -f /etc/nginx/sites-enabled/default
sudo ln -sf /etc/nginx/sites-available/tor /etc/nginx/sites-enabled/tor
# lange MyFRITZ-Namen brauchen mehr Platz, sonst startet nginx nicht
sudo sed -i 's/^\(\s*\)#\s*server_names_hash_bucket_size\s\+64;/\1server_names_hash_bucket_size 64;/' /etc/nginx/nginx.conf
if ! sudo grep -rqsE '^\s*server_names_hash_bucket_size' /etc/nginx/nginx.conf /etc/nginx/conf.d/; then
  echo "server_names_hash_bucket_size 128;" | sudo tee /etc/nginx/conf.d/tor-namen.conf >/dev/null
fi
if sudo nginx -t 2>/tmp/nginx-test.txt; then
  sudo systemctl enable --now nginx >/dev/null && sudo systemctl reload nginx
else
  echo "FEHLER: nginx-Einstellung fehlerhaft:"; cat /tmp/nginx-test.txt
fi

sudo systemctl daemon-reload
sudo systemctl enable --now tor.service >/dev/null
sudo systemctl restart tor.service

echo "[6/6] Zertifikat (Let's Encrypt) ..."
if [ -n "$TORHOST" ]; then
  sudo mkdir -p /etc/letsencrypt/renewal-hooks/deploy
  sudo tee /etc/letsencrypt/renewal-hooks/deploy/tor.sh >/dev/null <<EOF
#!/bin/sh
cp /etc/letsencrypt/live/$TORHOST/fullchain.pem $ZIEL/cert.pem
cp /etc/letsencrypt/live/$TORHOST/privkey.pem $ZIEL/key.pem
chown $BENUTZER: $ZIEL/cert.pem $ZIEL/key.pem
chmod 600 $ZIEL/key.pem
systemctl restart tor
EOF
  sudo chmod +x /etc/letsencrypt/renewal-hooks/deploy/tor.sh
  if sudo certbot certonly --webroot -w /var/www/acme --cert-name "$TORHOST" -d "$TORHOST" < /dev/tty; then
    sudo /etc/letsencrypt/renewal-hooks/deploy/tor.sh
    sleep 3
    sudo -u "$BENUTZER" sqlite3 "$ZIEL/tor.db" "INSERT OR REPLACE INTO meta(k,v) VALUES('adresse','https://$TORHOST');" || true
  else
    echo "   Zertifikat hat nicht geklappt. Prüfen: Portfreigabe 80 in der FRITZ!Box auf diesen Pi?"
    echo "   Später noch einmal:  bash install-tor.sh"
  fi
else
  echo "   Übersprungen – später install-tor.sh noch einmal ausführen und die Adresse angeben."
fi

IP="$(hostname -I | awk '{print $1}')"
echo
if systemctl is-active --quiet tor; then echo "=== FERTIG – die Torsteuerung läuft ==="; else
  echo "=== ACHTUNG: nicht gestartet. Fehler ansehen: journalctl -u tor -n 30 ==="; fi
echo
if [ -f "$ZIEL/cert.pem" ]; then
  echo "Öffnen:  https://$TORHOST   (FRITZ!Box: Portfreigabe TCP 443 und 80 auf diesen Pi)"
else
  echo "Öffnen im WLAN:  http://$IP:8080"
fi
echo "Beim ersten Aufruf (nur im eigenen WLAN) legst du den Admin an."
echo "Bitte einmal neu starten, damit die Relais-Einstellung greift:  sudo reboot"
echo
