"""
College Election Voting App (Streamlit)
=======================================
Flow for a student:
  Page 1  Scan to vote      the first screen is a QR code; scanning it with a phone, or uploading a picture
                            of it on the same page, opens Page 2
  Page 2  PIN verification  roll number + the PIN issued by the election officer;
                            after that the app moves on to Page 3
  Page 3  Choose your candidate (party symbols shown)
  Page 4  Review and confirm
  Page 5  Private, PIN-encrypted receipt (+ results chart after polls close)

Flow for the election officer (sidebar login):
  Import voters (CSV), hand out PINs, print the election QR code, add candidates,
  open/close polling, watch turnout, unlock voters, release results.

Run:
  pip install -r requirements.txt
  export VOTING_APP_SECRET="a-long-random-string"
  export VOTING_ADMIN_PASSWORD="a-strong-officer-password"
  streamlit run college_voting_app.py

Settings (environment variables, or the same names in .streamlit/secrets.toml).
All are optional for a local demo and MUST be changed for real use:
  VOTING_DB               path of the SQLite file          (default college_voting.db)
  VOTING_APP_SECRET       extra secret mixed into receipt encryption keys
  VOTING_ADMIN_PASSWORD   officer password
  VOTING_SMTP_USER        sender email account for one-time codes (e.g. a Gmail address)
  VOTING_SMTP_PASSWORD    its app password (not the normal login password)
  VOTING_SMTP_HOST        default smtp.gmail.com
  VOTING_SMTP_PORT        default 587
  VOTING_SMTP_FROM        optional "From" address (default: the SMTP user)
  VOTING_BREVO_API_KEY    send codes through Brevo's web API instead of SMTP (use when SMTP is blocked)
  VOTING_EMAIL_FROM       the verified sender address in Brevo
  VOTING_SMS_API_KEY      Fast2SMS authorization key (SMS codes to mobile numbers)
  VOTING_SMS_SENDER_ID    your DLT-approved sender ID (6 letters)
  VOTING_SMS_TEMPLATE_ID  the Message ID of your approved OTP template, from Fast2SMS DLT Manager (not the 19-digit DLT Template ID)
"""
import base64
import hashlib
import hmac
import html
import io
import json
import os
import secrets
import smtplib
import sqlite3
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from contextlib import contextmanager
from datetime import datetime, timezone
from email.message import EmailMessage

import pandas as pd
import streamlit as st
from cryptography.fernet import Fernet, InvalidToken

# --------------------------------------------------------------------------- #
# Configuration
# --------------------------------------------------------------------------- #
def cfg(name, default=""):
    """Read a setting from an environment variable, or from .streamlit/secrets.toml."""
    value = os.environ.get(name)
    if value:
        return value
    try:
        return str(st.secrets[name])
    except Exception:
        return default


DB_PATH = cfg("VOTING_DB", "college_voting.db")
APP_SECRET = cfg("VOTING_APP_SECRET", "change-me-in-production")
ADMIN_PASSWORD = cfg("VOTING_ADMIN_PASSWORD", "admin123")

MAX_PIN_ATTEMPTS = 5           # then the voter is locked until the officer resets
PBKDF2_ROUNDS = 200_000
RECEIPT_SHOWS_CHOICE = True    # set False for a receipt that cannot prove how you voted

st.set_page_config(page_title="College Election", page_icon="🗳️", layout="centered")

# --------------------------------------------------------------------------- #
# Database
# --------------------------------------------------------------------------- #
SCHEMA = """
CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT);

CREATE TABLE IF NOT EXISTS voters(
    voter_id        TEXT PRIMARY KEY,              -- roll number
    voter_name      TEXT NOT NULL,
    department      TEXT NOT NULL,
    year            TEXT,
    eligible        INTEGER NOT NULL DEFAULT 1,
    has_voted       INTEGER NOT NULL DEFAULT 0,
    qr_active       INTEGER NOT NULL DEFAULT 1,    -- ballot still unused (set to 0 after voting)
    pin_salt        TEXT NOT NULL,
    pin_hash        TEXT NOT NULL,
    failed_attempts INTEGER NOT NULL DEFAULT 0,
    email           TEXT,
    phone           TEXT
);

CREATE TABLE IF NOT EXISTS candidates(
    candidate_id  TEXT PRIMARY KEY,
    candidate_name TEXT NOT NULL,
    party_name    TEXT NOT NULL,
    symbol        TEXT NOT NULL,                   -- text or emoji fallback
    symbol_image  BLOB,                            -- optional uploaded symbol
    department    TEXT NOT NULL DEFAULT 'ALL'      -- ALL or one department
);

-- Random primary key + WITHOUT ROWID: row order does not reveal voting order.
CREATE TABLE IF NOT EXISTS anonymous_votes(
    vote_id      TEXT PRIMARY KEY,
    candidate_id TEXT NOT NULL,
    election_id  TEXT NOT NULL,
    cast_at      TEXT NOT NULL                     -- hour bucket only
) WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS private_receipts(
    voter_id         TEXT PRIMARY KEY,
    encrypted_record BLOB NOT NULL,
    created_at       TEXT NOT NULL                 -- hour bucket only
);

CREATE TABLE IF NOT EXISTS audit_log(
    id     INTEGER PRIMARY KEY AUTOINCREMENT,
    ts     TEXT NOT NULL,
    event  TEXT NOT NULL,
    actor  TEXT,
    detail TEXT
);
"""

DEFAULT_SETTINGS = {
    "election_name": "Student Council Election 2026",
    "post": "General Secretary",
    "status": "Draft",       # Draft -> Active -> Closed
    "election_id": "",
    "pin_popup": "on",       # demo mode: show a one-time PIN in a pop-up on Page 2
    "app_url": cfg("VOTING_APP_URL", "http://localhost:8501"),
}


@contextmanager
def db():
    con = sqlite3.connect(DB_PATH, timeout=30, isolation_level=None)  # manual transactions
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA journal_mode=WAL")
    try:
        yield con
    finally:
        con.close()


def init_db():
    with db() as con:
        con.executescript(SCHEMA)
        cols = [r["name"] for r in con.execute("PRAGMA table_info(voters)")]
        if "email" not in cols:                       # older database: add the column
            con.execute("ALTER TABLE voters ADD COLUMN email TEXT")
        if "phone" not in cols:
            con.execute("ALTER TABLE voters ADD COLUMN phone TEXT")
        for k, v in DEFAULT_SETTINGS.items():
            con.execute("INSERT OR IGNORE INTO settings(key,value) VALUES(?,?)", (k, v))


# --------------------------------------------------------------------------- #
# Small helpers
# --------------------------------------------------------------------------- #
def now_iso():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def hour_bucket(ts):
    """2026-10-24T14:32:08+00:00 -> 2026-10-24T14:00:00+00:00 (blocks time-based vote linking)."""
    return ts[:13] + ":00:00+00:00"


def get_setting(key, default=""):
    with db() as con:
        row = con.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return row["value"] if row else default


def set_setting(key, value):
    with db() as con:
        con.execute("INSERT OR REPLACE INTO settings(key,value) VALUES(?,?)", (key, value))


def get_app_url():
    """The address put into the QR code. VOTING_APP_URL (env or secrets) wins over the saved setting."""
    return (cfg("VOTING_APP_URL") or get_setting("app_url")).strip().rstrip("/")


def pin_delivery():
    """How voters get their PIN on Page 2: popup (demo), email, sms, or officer (PIN sheet)."""
    v = get_setting("pin_delivery")
    if v in ("popup", "email", "sms", "officer"):
        return v
    return "popup" if get_setting("pin_popup") == "on" else "officer"


def audit(event, actor="", detail=""):
    with db() as con:
        con.execute("INSERT INTO audit_log(ts,event,actor,detail) VALUES(?,?,?,?)",
                    (now_iso(), event, actor, detail))


def hash_pin(pin, salt_hex):
    return hashlib.pbkdf2_hmac("sha256", pin.encode(), bytes.fromhex(salt_hex), PBKDF2_ROUNDS).hex()


def new_pin_record():
    pin = f"{secrets.randbelow(10**8):08d}"          # 8 digits
    salt = secrets.token_hex(16)
    return pin, salt, hash_pin(pin, salt)


def derive_record_key(pin, voter_id):
    raw = hashlib.pbkdf2_hmac("sha256", pin.encode(), f"{APP_SECRET}:{voter_id}".encode(),
                              PBKDF2_ROUNDS, dklen=32)
    return base64.urlsafe_b64encode(raw)


def voter_by_id(voter_id):
    with db() as con:
        return con.execute("SELECT * FROM voters WHERE voter_id=?", (voter_id,)).fetchone()


def candidate_by_id(candidate_id):
    with db() as con:
        return con.execute("SELECT * FROM candidates WHERE candidate_id=?", (candidate_id,)).fetchone()


def check_pin(voter, pin):
    ok = hmac.compare_digest(hash_pin(pin, voter["pin_salt"]), voter["pin_hash"])
    with db() as con:
        if ok:
            con.execute("UPDATE voters SET failed_attempts=0 WHERE voter_id=?", (voter["voter_id"],))
        else:
            con.execute("UPDATE voters SET failed_attempts=failed_attempts+1 WHERE voter_id=?",
                        (voter["voter_id"],))
    if not ok:
        audit("PIN_FAILED", voter["voter_id"])
    return ok


def show_symbol(c, width=72):
    if c["symbol_image"]:
        st.image(bytes(c["symbol_image"]), width=width)
    else:
        st.markdown(
            f"<div style='font-size:{width // 2}px;text-align:center'>{html.escape(c['symbol'])}</div>",
            unsafe_allow_html=True)


# --------------------------------------------------------------------------- #
# Voting transaction
# --------------------------------------------------------------------------- #
def cast_vote(voter_id, pin, candidate_id):
    if get_setting("status") != "Active":
        return False, "Voting has closed."
    cast_time = now_iso()
    bucket = hour_bucket(cast_time)
    election_id = get_setting("election_id")

    with db() as con:
        def fail(msg):
            try:
                con.execute("ROLLBACK")
            except sqlite3.Error:
                pass
            return False, msg

        try:
            con.execute("BEGIN IMMEDIATE")
            v = con.execute("SELECT * FROM voters WHERE voter_id=?", (voter_id,)).fetchone()
            if not v or not v["eligible"] or v["has_voted"] or not v["qr_active"]:
                return fail("This voter is not eligible, or the ballot has already been used.")
            cand = con.execute(
                "SELECT * FROM candidates WHERE candidate_id=? AND (department='ALL' OR department=?)",
                (candidate_id, v["department"])).fetchone()
            if not cand:
                return fail("That candidate is not on your ballot.")

            # Mark the voter as voted, close their ballot and make their PIN unusable, all in one step.
            upd = con.execute(
                "UPDATE voters SET has_voted=1, qr_active=0, pin_hash='' WHERE voter_id=? AND has_voted=0 AND qr_active=1",
                (voter_id,))
            if upd.rowcount != 1:
                return fail("Vote not recorded: the ballot has already been used.")

            # Anonymous tally: no voter id, hour-level time only, random key.
            con.execute("INSERT INTO anonymous_votes(vote_id,candidate_id,election_id,cast_at) VALUES(?,?,?,?)",
                        (uuid.uuid4().hex, candidate_id, election_id, bucket))

            receipt = {
                "receipt_id": "R-" + secrets.token_hex(6).upper(),
                "election": get_setting("election_name"),
                "post": get_setting("post"),
                "department": v["department"],
                "voter_id": voter_id,
                "voter_name": v["voter_name"],
                "submitted_at": cast_time,          # exact time lives only inside the encrypted receipt
                "status": "Vote successfully recorded",
            }
            if RECEIPT_SHOWS_CHOICE:
                receipt.update({
                    "candidate_id": cand["candidate_id"],
                    "candidate_name": cand["candidate_name"],
                    "party_name": cand["party_name"],
                    "symbol": cand["symbol"],
                })
            encrypted = Fernet(derive_record_key(pin, voter_id)).encrypt(json.dumps(receipt).encode())
            con.execute("INSERT OR REPLACE INTO private_receipts(voter_id,encrypted_record,created_at) VALUES(?,?,?)",
                        (voter_id, encrypted, bucket))
            con.execute("COMMIT")
        except Exception:
            return fail("A vote could not be recorded. Please contact the election officer.")

    audit("VOTE_CAST", voter_id, "Vote submitted")   # no candidate information is logged
    return True, ""


# --------------------------------------------------------------------------- #
# Results
# --------------------------------------------------------------------------- #
def render_results_chart():
    with db() as con:
        rows = con.execute(
            """SELECT c.candidate_id, c.candidate_name, c.party_name, c.symbol, c.symbol_image,
                      COUNT(v.vote_id) AS votes
               FROM candidates c
               LEFT JOIN anonymous_votes v
                      ON v.candidate_id = c.candidate_id AND v.election_id = ?
               GROUP BY c.candidate_id
               ORDER BY votes DESC, c.candidate_name""", (get_setting("election_id"),)).fetchall()
    if not rows:
        st.info("No candidates yet.")
        return
    df = pd.DataFrame({"Candidate": [r["candidate_name"] for r in rows],
                       "Votes": [r["votes"] for r in rows]}).set_index("Candidate")
    st.bar_chart(df)
    for r in rows:
        c1, c2, c3 = st.columns([1, 4, 1])
        with c1:
            show_symbol(r, 48)
        c2.write(f"**{r['candidate_name']}** · {r['party_name']}")
        c3.metric("Votes", r["votes"])


# --------------------------------------------------------------------------- #
# Voter pages
# --------------------------------------------------------------------------- #
def decode_qr(image_bytes):
    """Read a QR code from an image. Returns (text or None, error message)."""
    try:
        import cv2
        import numpy as np
    except ImportError:
        return None, "Install the scanner package: pip install opencv-python-headless"
    img = cv2.imdecode(np.frombuffer(image_bytes, np.uint8), cv2.IMREAD_COLOR)
    if img is None:
        return None, "The photo could not be read. Try again."
    text, _, _ = cv2.QRCodeDetector().detectAndDecode(img)
    return (text.strip() or None), ""


def check_scanned_qr(image_bytes, expected_url, source):
    """Decode an uploaded QR image and open Page 2 if it is this election's QR."""
    text, err = decode_qr(image_bytes)
    if err:
        st.error(err)
    elif not text:
        st.warning("No QR code found. Use a clear picture where the whole QR code is visible, and try again.")
    elif text.rstrip("/") == expected_url.rstrip("/"):
        audit("QR_SCANNED", "device", source)
        st.session_state.stage = "verify"
        st.rerun()
    else:
        st.error("That QR code isn't for this election.")


def page_scan():
    """Page 1: a QR code. Scanning it with a phone opens Page 2 (PIN verification)."""
    st.markdown("### Page 1 · Scan to vote")
    st.caption(f"{get_setting('post')} · Open your phone camera and scan the QR code below.")
    url = get_app_url() + "/?page=verify"
    try:
        png = build_election_qr(url)
        _, mid, _ = st.columns([1, 2, 1])
        mid.image(png, use_container_width=True)
        mid.download_button("Download QR code (PNG)", png, file_name="election_qr.png",
                            mime="image/png", use_container_width=True)
    except ImportError:
        st.error("Install the qrcode package: pip install qrcode[pil]")
    st.caption(f"Or open: {url}")

    st.markdown("**Or upload a QR code image**")
    uploaded = st.file_uploader("Upload a picture or screenshot of the election QR code",
                                type=["png", "jpg", "jpeg"], key="qr_upload")
    if uploaded is not None:
        check_scanned_qr(uploaded.getvalue(), url, "upload")

    st.markdown("**What happens next**")
    st.write("1. Page 2 opens on your phone: enter your roll number and your PIN.")
    st.write("2. Choose your candidate and confirm your vote.")
    st.write("3. Get your private receipt.")
    if st.button("Continue on this device"):
        st.session_state.stage = "verify"
        st.rerun()
    st.stop()


def pin_unavailable_reason(v):
    """Why this voter cannot log in right now (None if they can)."""
    if v["has_voted"]:
        return "This voter has already voted. The PIN was used up when the vote was cast."
    if v["failed_attempts"] >= MAX_PIN_ATTEMPTS:
        return "Too many wrong PIN attempts. Ask the election officer to unlock your account."
    if get_setting("status") != "Active":
        return "Voting is not open."
    if not v["eligible"] or not v["qr_active"]:
        return "This voter is not eligible to vote."
    return None


def issue_popup_pin(voter_id):
    """Create a fresh 6-digit one-time PIN for the pop-up. It replaces any earlier PIN for this voter."""
    pin = f"{secrets.randbelow(10**6):06d}"
    salt = secrets.token_hex(16)
    with db() as con:
        con.execute("UPDATE voters SET pin_salt=?, pin_hash=?, failed_attempts=0 WHERE voter_id=? AND has_voted=0",
                    (salt, hash_pin(pin, salt), voter_id))
    audit("PIN_POPUP_ISSUED", voter_id)
    return pin


OTP_VALID_SECONDS = 600        # an emailed code works for 10 minutes
OTP_COOLDOWN_SECONDS = 60      # one new code per minute per voter


def smtp_configured():
    if cfg("VOTING_BREVO_API_KEY") and (cfg("VOTING_EMAIL_FROM") or cfg("VOTING_SMTP_FROM") or cfg("VOTING_SMTP_USER")):
        return True
    return bool(cfg("VOTING_SMTP_USER") and cfg("VOTING_SMTP_PASSWORD"))


def normalize_phone(raw):
    """Keep the last 10 digits of an Indian mobile number (drops +91, spaces, dashes). '' if too short."""
    digits = "".join(ch for ch in str(raw or "") if ch.isdigit())
    return digits[-10:] if len(digits) >= 10 else ""


def mask_phone(num):
    return "******" + num[-4:] if num and len(num) >= 4 else "your mobile number"


def sms_configured():
    return bool(cfg("VOTING_SMS_API_KEY") and cfg("VOTING_SMS_SENDER_ID") and cfg("VOTING_SMS_TEMPLATE_ID"))


def send_code_sms(phone, code):
    """Send the code by SMS through Fast2SMS's DLT route (needs an approved sender ID and OTP template)."""
    number = normalize_phone(phone)
    if not number:
        raise ValueError("invalid mobile number")
    payload = json.dumps({
        "route": "dlt",
        "sender_id": cfg("VOTING_SMS_SENDER_ID").strip(),
        "message": cfg("VOTING_SMS_TEMPLATE_ID").strip(),     # the Message ID shown in Fast2SMS DLT Manager
        "variables_values": code,
        "numbers": number,
    }).encode()
    req = urllib.request.Request("https://www.fast2sms.com/dev/bulkV2", data=payload, method="POST",
                                 headers={"authorization": cfg("VOTING_SMS_API_KEY").strip(),
                                          "Content-Type": "application/json",
                                          "User-Agent": "college-voting-app"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode(errors="replace") or "{}")
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"SMS provider rejected the request ({e.code}): {e.read().decode(errors='replace')[:150]}")
    if not data.get("return"):
        raise RuntimeError(f"SMS provider said: {str(data.get('message'))[:150]}")


def mask_email(addr):
    name, _, domain = (addr or "").partition("@")
    return f"{name[:1]}***@{domain}" if domain else "your email"


def _send_via_brevo(api_key, to_addr, subject, body):
    """Send through Brevo's HTTPS API. Works on hosts that block SMTP ports."""
    sender = (cfg("VOTING_EMAIL_FROM") or cfg("VOTING_SMTP_FROM") or cfg("VOTING_SMTP_USER")).strip()
    payload = json.dumps({"sender": {"name": "College Election", "email": sender},
                          "to": [{"email": to_addr}], "subject": subject, "textContent": body}).encode()
    req = urllib.request.Request("https://api.brevo.com/v3/smtp/email", data=payload, method="POST",
                                 headers={"api-key": api_key, "content-type": "application/json",
                                          "accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            resp.read()
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"Brevo rejected the request ({e.code}): {e.read().decode(errors='replace')[:150]}")


def send_code_email(to_addr, code):
    subject = "Your voting code"
    body = (f"Your one-time voting code for {get_setting('election_name')} is: {code}\n\n"
            "It works for one vote and expires in 10 minutes. If you did not ask for it, ignore this email.")
    api_key = cfg("VOTING_BREVO_API_KEY").strip()
    if api_key:
        _send_via_brevo(api_key, to_addr, subject, body)
        return

    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"] = cfg("VOTING_SMTP_FROM") or cfg("VOTING_SMTP_USER")
    msg["To"] = to_addr
    msg.set_content(body)
    host = cfg("VOTING_SMTP_HOST", "smtp.gmail.com").strip()
    port = int(cfg("VOTING_SMTP_PORT", "587"))
    user = cfg("VOTING_SMTP_USER").strip()
    password = cfg("VOTING_SMTP_PASSWORD").replace(" ", "").strip()

    def send_starttls(p):                               # port 587: plain connection upgraded to TLS
        with smtplib.SMTP(host, p, timeout=20) as server:
            server.ehlo()
            server.starttls()
            server.ehlo()
            server.login(user, password)
            server.send_message(msg)

    def send_ssl(p):                                    # port 465: encrypted from the start
        with smtplib.SMTP_SSL(host, p, timeout=20) as server:
            server.login(user, password)
            server.send_message(msg)

    if port == 465:
        send_ssl(465)
        return
    try:
        send_starttls(port)
    except (smtplib.SMTPServerDisconnected, ConnectionError, TimeoutError, OSError):
        send_ssl(465)                                   # some networks only let the 465 route through


def issue_otp(v, channel):
    """Send a fresh 6-digit code by 'email' or 'sms' to the contact on the voter list. Returns (ok, message)."""
    vid = v["voter_id"]
    sms = channel == "sms"
    if not (sms_configured() if sms else smtp_configured()):
        return False, ("SMS" if sms else "Email") + " sending is not set up. Ask the election officer."
    dest = normalize_phone(v["phone"]) if sms else v["email"]
    if not dest:
        return False, ("No mobile number" if sms else "No email address") + \
            " is on file for this roll number. Ask the election officer."
    last = get_setting(f"otp_sent:{vid}")
    if last and time.time() - float(last) < OTP_COOLDOWN_SECONDS:
        return False, "A code was sent a moment ago. Check your " + ("messages" if sms else "email") + \
            ", or wait a minute and ask again."
    code = f"{secrets.randbelow(10**6):06d}"
    salt = secrets.token_hex(16)
    try:
        (send_code_sms if sms else send_code_email)(dest, code)   # send first, so a failure keeps the old code valid
    except Exception as e:
        audit("OTP_SMS_FAILED" if sms else "OTP_EMAIL_FAILED", vid, f"{type(e).__name__}: {str(e)[:150]}")
        return False, ("The SMS" if sms else "The email") + " could not be sent. Try again, or ask the election officer."
    with db() as con:
        con.execute("UPDATE voters SET pin_salt=?, pin_hash=? WHERE voter_id=? AND has_voted=0",
                    (salt, hash_pin(code, salt), vid))
    set_setting(f"otp_sent:{vid}", str(time.time()))
    set_setting(f"otp_exp:{vid}", str(time.time() + OTP_VALID_SECONDS))
    audit("OTP_SMS_SENT" if sms else "OTP_EMAILED", vid)
    return True, f"Code sent to {mask_phone(dest) if sms else mask_email(dest)}. It is valid for 10 minutes."


def otp_valid(voter_id):
    exp = get_setting(f"otp_exp:{voter_id}")
    return bool(exp) and time.time() < float(exp)


def _pin_popup_body(roll, pin):
    st.write(f"PIN for **{roll}**")
    st.markdown(
        f"<div style='font-size:48px;font-weight:700;letter-spacing:12px;text-align:center;padding:12px 0'>"
        f"{html.escape(pin)}</div>", unsafe_allow_html=True)
    st.caption("Type this PIN into the Voter PIN box. It works for one vote only. "
               "Pressing Get PIN again replaces it with a new one.")
    if st.button("Close", type="primary"):
        st.rerun()


_dialog = getattr(st, "dialog", None) or getattr(st, "experimental_dialog", None)
if _dialog:
    show_pin_dialog = _dialog("Your PIN")(_pin_popup_body)
else:                                   # very old Streamlit: show it inline instead of as a pop-up
    def show_pin_dialog(roll, pin):
        st.success(f"Your PIN for {roll}: {pin}")


def login_attempt(roll, pin):
    v = voter_by_id(roll.strip())
    if not v:
        hash_pin(pin, "00" * 16)           # keeps timing similar for unknown roll numbers
        st.error("Roll number or PIN is incorrect.")
    elif pin_unavailable_reason(v):
        st.error(pin_unavailable_reason(v))
    elif pin_delivery() in ("email", "sms") and not otp_valid(v["voter_id"]):
        st.error("Request a code first: click the button above to get a code. Codes expire after 10 minutes.")
    elif not check_pin(v, pin):
        st.error("Roll number or PIN is incorrect.")
    else:
        audit("PIN_OK", v["voter_id"])
        st.session_state.update(voter_id=v["voter_id"], verified_pin=pin, stage="choose",
                                selected_candidate=None)
        st.toast("Verified. Moving to Page 3.")
        st.rerun()


def page_verify():
    mode = pin_delivery()
    popup_mode = mode in ("popup", "email", "sms")   # these show a roll number box with a button under it
    st.markdown("### Page 2 · PIN verification")
    if mode == "email":
        st.caption("Enter your roll number and click Email me a code. A one-time code is sent to the email "
                   "address on the college list. Type it below to continue. Each code works for one vote only.")
    elif mode == "sms":
        st.caption("Enter your roll number and click Send SMS code. A one-time code is sent by SMS to the mobile "
                   "number on the college list. Type it below to continue. Each code works for one vote only.")
    elif mode == "popup":
        st.caption("Enter your roll number and click Get PIN. Your one-time PIN appears in a pop-up. "
                   "Type it below to continue. Each PIN works for one vote only.")
    else:
        st.caption("Enter your roll number and the PIN given to you by the election officer. "
                   "Each PIN works for one vote only.")

    # A PIN the election officer has just reset is filled in here, in this browser only.
    pf = st.session_state.prefill
    n = st.session_state.verify_n
    pf_roll, pf_pin = (pf["roll"], pf["pin"]) if pf else ("", "")

    if popup_mode:
        roll = st.text_input("Roll number", value=pf_roll, placeholder="CSE23-041", key=f"verify_roll_{n}")
        if st.button({"email": "Email me a code", "sms": "Send SMS code"}.get(mode, "Get PIN")):
            v = voter_by_id(roll.strip())
            if not v:
                st.error("Roll number not found.")
            elif pin_unavailable_reason(v):
                st.error(pin_unavailable_reason(v))
            elif mode in ("email", "sms"):
                ok, msg = issue_otp(v, mode)
                (st.success if ok else st.error)(msg)
            else:
                show_pin_dialog(v["voter_id"], issue_popup_pin(v["voter_id"]))
        pin = st.text_input("Voter PIN", value=pf_pin, type="password", key=f"verify_pin_{n}")
        go = st.button("Verify and continue", type="primary")
    else:
        with st.form("pin_form"):
            roll = st.text_input("Roll number", value=pf_roll, placeholder="CSE23-041", key=f"verify_roll_{n}")
            pin = st.text_input("Voter PIN", value=pf_pin, type="password", key=f"verify_pin_{n}")
            go = st.form_submit_button("Verify and continue", type="primary")
    if pf:
        st.caption("The new PIN set by the election officer is filled in. Press Verify and continue.")

    if go and pf and time.time() > pf["expires"] and roll.strip() == pf["roll"] and pin == pf["pin"]:
        st.session_state.prefill = None          # the filled-in PIN is only valid for two minutes
        st.session_state.verify_n += 1
        audit("PIN_PREFILL_EXPIRED", pf["roll"])
        st.error("This reset PIN was filled in too long ago. Ask the election officer to reset it again.")
        st.stop()
    if go:
        if pf:                                    # single use: clear it after one attempt
            st.session_state.prefill = None
            st.session_state.verify_n += 1
        login_attempt(roll, pin)
    st.stop()


def require_voter():
    vid = st.session_state.voter_id
    v = voter_by_id(vid) if vid else None
    if not v:
        st.session_state.stage = "verify"
        st.rerun()
    return v


def page_choose():
    v = require_voter()
    if get_setting("status") != "Active":
        st.error("Voting has closed.")
        st.stop()
    st.markdown("### Page 3 · Choose your candidate")
    st.caption(f"{get_setting('election_name')} · Department: {v['department']} · Post: {get_setting('post')}")

    with db() as con:
        cands = con.execute("SELECT * FROM candidates WHERE department='ALL' OR department=? ORDER BY candidate_name",
                            (v["department"],)).fetchall()
    if not cands:
        st.error("No candidates are available on your ballot. Contact the election officer.")
        st.stop()

    for c in cands:
        with st.container(border=True):
            a, b, d = st.columns([1, 4, 2])
            with a:
                show_symbol(c)
            with b:
                st.markdown(f"**{c['candidate_name']}**")
                st.caption(f"{c['party_name']} · Symbol: {c['symbol']}")
            with d:
                if st.button("Select", key=f"sel_{c['candidate_id']}", use_container_width=True):
                    st.session_state.selected_candidate = c["candidate_id"]
                    st.session_state.stage = "confirm"
                    st.rerun()
    st.stop()


def page_confirm():
    v = require_voter()
    cand = candidate_by_id(st.session_state.selected_candidate) if st.session_state.selected_candidate else None
    if not cand:
        st.session_state.stage = "choose"
        st.rerun()

    st.markdown("### Page 4 · Review and confirm")
    st.caption("Check your choice carefully. A vote cannot be changed after submission.")
    with st.container(border=True):
        a, b = st.columns([1, 4])
        with a:
            show_symbol(cand, 80)
        with b:
            st.caption("You selected")
            st.markdown(f"## {cand['candidate_name']}")
            st.write(f"{cand['party_name']} · Symbol: {cand['symbol']}")
    st.warning("Once submitted, your ballot is closed and you cannot vote again.")

    back, submit, _ = st.columns([1, 1.4, 3])
    if back.button("Go back"):
        st.session_state.stage = "choose"
        st.rerun()
    if submit.button("Submit vote", type="primary"):
        ok, msg = cast_vote(v["voter_id"], st.session_state.verified_pin, cand["candidate_id"])
        if ok:
            st.session_state.stage = "record"
            st.session_state.selected_candidate = None
            st.rerun()
        else:
            st.error(msg)
    st.stop()


def page_record():
    v = require_voter()
    st.markdown("### Page 5 · Your private voting record")
    if not st.session_state.verified_pin:
        st.info("Your PIN stopped working when your vote was cast, so this receipt can no longer be opened. "
                "Download it on this page right after voting.")
        if st.button("Back to start"):
            st.session_state.update(voter_id=None, stage="scan")
            st.rerun()
        st.stop()
    with db() as con:
        row = con.execute("SELECT encrypted_record FROM private_receipts WHERE voter_id=?",
                          (v["voter_id"],)).fetchone()
    if not row:
        st.error("No submitted voting record was found for this account.")
        st.stop()
    try:
        raw = Fernet(derive_record_key(st.session_state.verified_pin, v["voter_id"])).decrypt(row["encrypted_record"])
        receipt = json.loads(raw.decode())
    except (InvalidToken, ValueError, TypeError):
        st.error("The record could not be unlocked. Verify your PIN.")
        st.stop()

    st.success("Your vote has been recorded.")
    st.caption("This private receipt is available only after verification with your student credentials.")
    a, b = st.columns(2)
    a.metric("Receipt number", receipt["receipt_id"])
    b.metric("Status", "Recorded")
    st.markdown("---")
    st.write(f"**Student:** {receipt['voter_name']} (`{receipt['voter_id']}`)")
    st.write(f"**Election:** {receipt['election']}")
    st.write(f"**Department:** {receipt['department']}")
    if "candidate_name" in receipt:
        st.write(f"**Candidate selected:** {receipt['candidate_name']}")
        st.write(f"**Party/group:** {receipt['party_name']}")
        cand = candidate_by_id(receipt["candidate_id"])
        s1, s2 = st.columns([1, 6])
        s1.write("**Symbol:**")
        with s2:
            if cand:
                show_symbol(cand, 40)
            else:
                st.write(receipt["symbol"])
    st.write(f"**Submitted at:** {receipt['submitted_at']}")
    st.info("Your PIN has been used for this vote and no longer works. Download your receipt now: it cannot be reopened later.")

    st.markdown("### Final vote-count bar chart")
    if get_setting("status") == "Closed":
        render_results_chart()
    else:
        st.caption("Results are hidden during polling. They appear here after the election officer closes voting.")

    st.download_button("Download private receipt (JSON)", data=json.dumps(receipt, indent=2),
                       file_name=f"private_receipt_{v['voter_id']}.json", mime="application/json")
    if st.button("Lock record and sign out"):
        for k in ("voter_id", "verified_pin", "selected_candidate"):
            st.session_state[k] = None
        st.session_state.stage = "scan"
        st.rerun()
    st.stop()


# --------------------------------------------------------------------------- #
# Officer panel
# --------------------------------------------------------------------------- #
def import_voters(df):
    required = {"voter_id", "voter_name", "department", "year"}
    if not required.issubset(df.columns):
        return None, "CSV must have the columns: voter_id, voter_name, department, year"
    creds = []
    with db() as con:
        con.execute("BEGIN")
        for r in df.itertuples(index=False):
            vid, name = str(r.voter_id).strip(), str(r.voter_name).strip()
            if not vid or not name:
                continue
            if con.execute("SELECT 1 FROM voters WHERE voter_id=?", (vid,)).fetchone():
                continue
            pin, salt, ph = new_pin_record()
            email = str(getattr(r, "email", "") or "").strip()
            phone = normalize_phone(getattr(r, "phone", ""))
            con.execute("INSERT INTO voters(voter_id,voter_name,department,year,pin_salt,pin_hash,email,phone) VALUES(?,?,?,?,?,?,?,?)",
                        (vid, name, str(r.department).strip(), str(r.year).strip(), salt, ph, email, phone))
            creds.append({"voter_id": vid, "voter_name": name, "pin": pin})
        con.execute("COMMIT")
    return pd.DataFrame(creds), ""


def build_election_qr(url):
    """One QR code for the whole election. Scanning it opens Page 2 (PIN verification)."""
    import qrcode
    img = qrcode.make(url)
    buf = io.BytesIO()
    img.save(buf, format="PNG")
    return buf.getvalue()


def admin_panel():
    st.title("Election officer panel")
    status = get_setting("status")
    with db() as con:
        total_votes = con.execute("SELECT COUNT(*) n FROM anonymous_votes").fetchone()["n"]
    # Candidates and voters can be edited in Draft, or while polling is Active but no vote has been cast yet.
    can_edit = status == "Draft" or (status == "Active" and total_votes == 0)
    t_elec, t_vot, t_cand, t_mon, t_audit, t_res = st.tabs(
        ["Election", "Voters", "Candidates", "Turnout", "Audit log", "Results"])

    # ---- Election ---------------------------------------------------------
    with t_elec:
        st.write(f"**Status:** {status}")
        delivery_options = {"popup": "Pop-up (demo)",
                            "email": "Email code",
                            "sms": "SMS code",
                            "officer": "Officer PIN sheet"}
        delivery_now = pin_delivery()
        st.markdown("**How voters get their PIN on Page 2**")
        for col, (key, label) in zip(st.columns(len(delivery_options)), delivery_options.items()):
            if col.button(label, key=f"delivery_{key}", use_container_width=True,
                          type="primary" if key == delivery_now else "secondary",
                          disabled=(key == delivery_now)):
                set_setting("pin_delivery", key)
                audit("PIN_DELIVERY_MODE", "officer", key)
                st.rerun()
        st.caption(f"Current mode: {delivery_options[delivery_now]}")
        delivery_new = delivery_now
        if delivery_new == "popup":
            st.warning("Demo mode: anyone who types a student's roll number gets that student's PIN and can vote "
                       "as them. Use Email a code for a real check.")
        if delivery_new == "email":
            if smtp_configured():
                st.caption("Codes are emailed to the address in each voter's record. "
                           "Add emails in the voter CSV (column: email) or under Voters > Help a voter.")
                test_to = st.text_input("Send a test email to (checks your email setup)", key="smtp_test_to")
                if st.button("Send test email", disabled=not test_to.strip()):
                    try:
                        send_code_email(test_to.strip(), "TEST (ignore this email)")
                        st.success("Test email sent. Check the inbox and the spam folder.")
                    except Exception as e:
                        st.error(f"Sending failed: {type(e).__name__}: {e}")
            else:
                st.error("Email is not set up. Add VOTING_BREVO_API_KEY and VOTING_EMAIL_FROM (or the SMTP settings) in your secrets.")
        if delivery_new == "sms":
            if sms_configured():
                st.caption("Codes are sent by SMS to the mobile number in each voter's record. "
                           "Add numbers in the voter CSV (column: phone) or under Voters > Help a voter.")
                test_phone = st.text_input("Send a test SMS to (checks your SMS setup)", key="sms_test_to")
                if st.button("Send test SMS", disabled=not test_phone.strip()):
                    try:
                        send_code_sms(test_phone.strip(), "123456")
                        st.success("Test SMS sent. It can take up to a minute to arrive.")
                    except Exception as e:
                        st.error(f"Sending failed: {type(e).__name__}: {e}")
            else:
                st.error("SMS is not set up. Add VOTING_SMS_API_KEY, VOTING_SMS_SENDER_ID and "
                         "VOTING_SMS_TEMPLATE_ID in your secrets.")
        with st.form("election_form"):
            name = st.text_input("Election name", get_setting("election_name"))
            post = st.text_input("Post", get_setting("post"))
            if st.form_submit_button("Save") and status == "Draft":
                set_setting("election_name", name)
                set_setting("post", post)
                audit("ELECTION_EDITED", "officer")
                st.success("Saved.")
        if status == "Draft":
            if st.button("Open polling", type="primary"):
                with db() as con:
                    n_c = con.execute("SELECT COUNT(*) n FROM candidates").fetchone()["n"]
                    n_v = con.execute("SELECT COUNT(*) n FROM voters WHERE eligible=1").fetchone()["n"]
                if n_c < 1 or n_v < 1:
                    st.error("Add at least one candidate and one voter first.")
                else:
                    set_setting("election_id", uuid.uuid4().hex)
                    set_setting("status", "Active")
                    audit("POLLING_OPENED", "officer")
                    st.rerun()
        elif status == "Active":
            if st.button("Close polling", type="primary"):
                set_setting("status", "Closed")
                audit("POLLING_CLOSED", "officer")
                st.rerun()
            with db() as con:
                n_votes = con.execute("SELECT COUNT(*) n FROM anonymous_votes").fetchone()["n"]
            if n_votes == 0:
                st.caption("No votes have been cast yet, so you can still edit candidates and voters.")
                if st.button("Back to draft"):
                    set_setting("status", "Draft")
                    audit("POLLING_RETURNED_TO_DRAFT", "officer")
                    st.rerun()
        else:
            st.info("Polling is closed. Results are visible in the Results tab and to voters on their record page.")

            st.markdown("##### Reopen polling")
            st.caption("Reopening keeps every vote already cast. Students who have voted stay locked out of the "
                       "ballot, and the rest can vote. The action is written to the audit log.")
            ok = st.checkbox("I understand the results may already have been seen", key="reopen_ok")
            if st.button("Reopen polling", type="primary", disabled=not ok):
                set_setting("status", "Active")
                audit("POLLING_REOPENED", "officer")
                st.rerun()

            with st.expander("Start over for testing (deletes all votes)"):
                st.warning("This deletes every vote and private receipt and returns the election to draft. "
                           "Voters, PINs and candidates are kept, and every student can vote again.")
                confirm = st.text_input("Type RESET to confirm", key="reset_confirm")
                if st.button("Reset election", disabled=confirm.strip() != "RESET"):
                    with db() as con:
                        con.execute("BEGIN IMMEDIATE")
                        con.execute("DELETE FROM anonymous_votes")
                        con.execute("DELETE FROM private_receipts")
                        con.execute("UPDATE voters SET has_voted=0, qr_active=1, failed_attempts=0")
                        con.execute("COMMIT")
                    set_setting("status", "Draft")
                    set_setting("election_id", "")
                    audit("ELECTION_RESET", "officer")
                    st.rerun()

    # ---- Voters -----------------------------------------------------------
    with t_vot:
        if not can_edit:
            st.warning("The voter list is locked because votes have been cast or polling is closed.")
        else:
            st.markdown("##### Import voter list (CSV)")
            st.caption("Columns: voter_id, voter_name, department, year, email (for email codes), phone (for SMS codes)")
            up = st.file_uploader("Voter CSV", type="csv")
            if up and st.button("Import voters"):
                creds, err = import_voters(pd.read_csv(up, dtype=str).fillna(""))
                if err:
                    st.error(err)
                else:
                    audit("VOTERS_IMPORTED", "officer", f"{len(creds)} new")
                    st.session_state.new_creds = creds
                    st.success(f"Imported {len(creds)} new voters.")
            creds = st.session_state.get("new_creds")
            if creds is not None and len(creds):
                st.warning("PINs are shown once and stored only as hashes. Download and distribute them privately.")
                st.download_button("Download PIN sheet (CSV)", creds.to_csv(index=False),
                                   file_name="voter_pins.csv", mime="text/csv")

        st.markdown("##### Election QR code")
        st.caption("This QR code is the first screen voters see. Scanning it opens Page 2 (PIN verification) on the student's phone.")
        if cfg("VOTING_APP_URL"):
            st.info("The address is set by the VOTING_APP_URL setting, which overrides the box below. "
                    "Change that setting to change the QR code.")
        app_url = st.text_input("App address students will open", get_app_url(),
                                help="Use an address phones can reach, such as http://192.168.1.20:8501 on the "
                                     "college Wi-Fi, or your deployed URL. 'localhost' only works on this computer.")
        if st.button("Save address") and app_url.strip():
            set_setting("app_url", app_url.strip())
            audit("APP_URL_SAVED", "officer", app_url.strip())
            st.success("Saved. The start screen now shows the updated QR code.")
        if "localhost" in app_url or "127.0.0.1" in app_url:
            st.error("This address only works on this computer. Phones will show a connection error. "
                     "Enter your deployed URL (for example https://your-app.streamlit.app).")
        if app_url.strip():
            try:
                png = build_election_qr(app_url.strip().rstrip("/") + "/?page=verify")
                st.image(png, width=260, caption="Opens Page 2")
                st.download_button("Download QR code (PNG)", png, file_name="election_qr.png", mime="image/png")
            except ImportError:
                st.error("Install the qrcode package: pip install qrcode[pil]")

        st.markdown("##### Help a voter")
        with db() as con:
            ids = [r["voter_id"] for r in con.execute("SELECT voter_id FROM voters ORDER BY voter_id")]
        if ids:
            sel = st.selectbox("Voter", ids)
            cur = voter_by_id(sel)
            new_email = st.text_input("Email for this voter", value=(cur["email"] or ""), key=f"email_{sel}")
            if st.button("Save email"):
                with db() as con:
                    con.execute("UPDATE voters SET email=? WHERE voter_id=?", (new_email.strip(), sel))
                audit("VOTER_EMAIL_SET", "officer", sel)
                st.success("Email saved.")
            new_phone = st.text_input("Mobile number for this voter (10 digits)", value=(cur["phone"] or ""),
                                      key=f"phone_{sel}")
            if st.button("Save mobile number"):
                cleaned = normalize_phone(new_phone)
                if new_phone.strip() and not cleaned:
                    st.error("Enter a valid 10-digit mobile number.")
                else:
                    with db() as con:
                        con.execute("UPDATE voters SET phone=? WHERE voter_id=?", (cleaned, sel))
                    audit("VOTER_PHONE_SET", "officer", sel)
                    st.success("Mobile number saved.")
            if st.session_state.reset_notice:
                st.success(st.session_state.reset_notice + "  ·  It has been filled in on Page 2 in this browser "
                           "(valid for 2 minutes). Tell the student their new PIN so they can open their receipt later.")
            c1, c2 = st.columns(2)
            if c1.button("Unlock PIN attempts"):
                with db() as con:
                    con.execute("UPDATE voters SET failed_attempts=0 WHERE voter_id=?", (sel,))
                audit("PIN_UNLOCKED", "officer", sel)
                st.success("Unlocked.")
            if c2.button("Reset PIN"):
                v = voter_by_id(sel)
                if v["has_voted"]:
                    st.error("This voter has already voted, so their PIN is used up and cannot be reset.")
                else:
                    pin, salt, ph = new_pin_record()
                    with db() as con:
                        con.execute("UPDATE voters SET pin_salt=?, pin_hash=?, failed_attempts=0 WHERE voter_id=?",
                                    (salt, ph, sel))
                    audit("PIN_RESET", "officer", sel)
                    set_setting(f"otp_exp:{sel}", str(time.time() + OTP_VALID_SECONDS))
                    st.session_state.prefill = {"roll": sel, "pin": pin, "expires": time.time() + 120}
                    st.session_state.verify_n += 1
                    st.session_state.reset_notice = f"New PIN for {sel}: {pin}"
                    st.session_state.go_voter_view = True
                    st.session_state.stage = "verify"
                    st.rerun()

    # ---- Candidates -------------------------------------------------------
    with t_cand:
        if can_edit:
            n = st.session_state.cand_n      # bumping this empties the form, but only after a successful add
            with st.form("cand_form"):
                cid = st.text_input("Candidate ID", placeholder="C01", key=f"cand_id_{n}")
                cname = st.text_input("Candidate name", key=f"cand_name_{n}")
                party = st.text_input("Party or group", key=f"cand_party_{n}")
                symbol = st.text_input("Symbol name", placeholder="Tree", key=f"cand_symbol_{n}")
                dept = st.text_input("Department (ALL for every department)", "ALL", key=f"cand_dept_{n}")
                img = st.file_uploader("Symbol image (optional)", type=["png", "jpg", "jpeg"], key=f"cand_img_{n}")
                if st.form_submit_button("Add candidate"):
                    if not (cid and cname and party and symbol):
                        st.error("Fill in the ID, name, party and symbol.")
                    else:
                        try:
                            with db() as con:
                                con.execute("INSERT INTO candidates VALUES(?,?,?,?,?,?)",
                                            (cid.strip(), cname.strip(), party.strip(), symbol.strip(),
                                             img.getvalue() if img else None, dept.strip() or "ALL"))
                            audit("CANDIDATE_ADDED", "officer", cid)
                            st.session_state.cand_n += 1
                            st.toast("Candidate added.")
                            st.rerun()
                        except sqlite3.IntegrityError:
                            st.error("That candidate ID already exists.")
        else:
            st.warning("Candidates are locked because votes have been cast or polling is closed.")
            st.markdown("##### Unlock candidates (testing only)")
            st.caption("This deletes every vote and private receipt and returns the election to Draft. "
                       "Voters, PINs and candidates are kept, and every student can vote again.")
            cand_confirm = st.text_input("Type RESET to confirm", key="cand_reset_confirm")
            if st.button("Reset election and unlock candidates", disabled=cand_confirm.strip() != "RESET"):
                with db() as con:
                    con.execute("BEGIN IMMEDIATE")
                    con.execute("DELETE FROM anonymous_votes")
                    con.execute("DELETE FROM private_receipts")
                    con.execute("UPDATE voters SET has_voted=0, qr_active=1, failed_attempts=0")
                    con.execute("COMMIT")
                set_setting("status", "Draft")
                set_setting("election_id", "")
                audit("ELECTION_RESET", "officer", "from Candidates tab")
                st.rerun()
        with db() as con:
            rows = con.execute("SELECT * FROM candidates ORDER BY candidate_id").fetchall()
        for c in rows:
            a, b, d = st.columns([1, 5, 1])
            with a:
                show_symbol(c, 48)
            b.write(f"**{c['candidate_name']}** · {c['party_name']} · {c['symbol']} · {c['department']}")
            if can_edit and d.button("Delete", key=f"del_{c['candidate_id']}"):
                with db() as con:
                    con.execute("DELETE FROM candidates WHERE candidate_id=?", (c["candidate_id"],))
                audit("CANDIDATE_DELETED", "officer", c["candidate_id"])
                st.rerun()

    # ---- Turnout ----------------------------------------------------------
    with t_mon:
        with db() as con:
            df = pd.read_sql_query(
                "SELECT department, COUNT(*) AS eligible, SUM(has_voted) AS voted "
                "FROM voters WHERE eligible=1 GROUP BY department", con)
        if len(df):
            total, voted = int(df["eligible"].sum()), int(df["voted"].sum())
            m1, m2, m3 = st.columns(3)
            m1.metric("Eligible", total)
            m2.metric("Voted", voted)
            m3.metric("Turnout", f"{round(100 * voted / total) if total else 0}%")
            df["turnout %"] = (100 * df["voted"] / df["eligible"]).round(0)
            st.dataframe(df, hide_index=True, use_container_width=True)
        else:
            st.info("No voters yet.")
        st.caption("Turnout only. Individual choices are never shown here.")

    # ---- Audit ------------------------------------------------------------
    with t_audit:
        with db() as con:
            log = pd.read_sql_query("SELECT ts, event, actor, detail FROM audit_log ORDER BY id DESC LIMIT 300", con)
        st.dataframe(log, hide_index=True, use_container_width=True)

    # ---- Results ----------------------------------------------------------
    with t_res:
        if status == "Closed":
            render_results_chart()
        else:
            st.info("Results are released only after polling is closed.")


# --------------------------------------------------------------------------- #
# App entry
# --------------------------------------------------------------------------- #
def init_state():
    defaults = {"stage": "scan", "voter_id": None, "verified_pin": None, "selected_candidate": None,
                "cand_n": 0, "prefill": None, "verify_n": 0, "reset_notice": None, "is_admin": False, "new_creds": None}
    for k, v in defaults.items():
        st.session_state.setdefault(k, v)


def sidebar_officer_login():
    with st.sidebar:
        st.markdown("#### Election officer")
        if ADMIN_PASSWORD == "admin123":
            st.warning("Default officer password in use. Set VOTING_ADMIN_PASSWORD.")
        if st.session_state.is_admin:
            if st.session_state.get("go_voter_view"):          # set by "Reset PIN": jump to Page 2
                st.session_state["view_mode"] = "Voter view"
                st.session_state["go_voter_view"] = False
            mode = st.radio("View", ["Voter view", "Officer panel"], label_visibility="collapsed",
                            key="view_mode")
            if st.button("Sign out officer"):
                st.session_state.is_admin = False
                st.session_state.prefill = None
                st.session_state.reset_notice = None
                st.rerun()
            return mode
        with st.form("officer_login"):
            pw = st.text_input("Officer password", type="password")
            go = st.form_submit_button("Sign in")
        if go:
            if hmac.compare_digest(hashlib.sha256(pw.encode()).digest(),
                                   hashlib.sha256(ADMIN_PASSWORD.encode()).digest()):
                st.session_state.is_admin = True
                audit("OFFICER_LOGIN", "officer")
                st.rerun()
            else:
                st.error("Wrong password.")
        return "Voter view"


def main():
    init_db()
    init_state()
    mode = sidebar_officer_login()
    if st.session_state.is_admin and mode == "Officer panel":
        admin_panel()
        st.stop()

    if st.query_params.get("page") == "verify" and st.session_state.stage == "scan":
        st.session_state.stage = "verify"      # a phone that scanned the QR lands on Page 2

    st.title(get_setting("election_name"))
    {"scan": page_scan, "verify": page_verify, "choose": page_choose,
     "confirm": page_confirm, "record": page_record}.get(st.session_state.stage, page_verify)()


main()
