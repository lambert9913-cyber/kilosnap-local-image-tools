"""
KiloSnap Backend Server (FastAPI + Uvicorn + SQLite WAL)
- 100% Privacy-First: Never accepts or stores user images.
- SSR SEO Matrix: Dynamically renders Home + 12+ high-converting landing pages from seo_config.json.
- Dual-Insurance License System: Local SQLite Key Pool (max 2 devices/key) + Optional Gumroad API v2 Fallback.
- Stealth Admin Dashboard: Custom secret URL path, noindex headers, 1-click Gumroad key generator & exporter.
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import secrets
import sqlite3
import time
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional
from urllib.parse import quote

import httpx
from dotenv import load_dotenv
from fastapi import FastAPI, HTTPException, Query, Request, Response
from fastapi.responses import HTMLResponse, JSONResponse, PlainTextResponse, RedirectResponse
from fastapi.staticfiles import StaticFiles
from jinja2 import Environment, FileSystemLoader, select_autoescape
from pydantic import BaseModel, Field

# -------------------------------------------------------------------------
# Environment & Paths
# -------------------------------------------------------------------------
BASE_DIR = Path(__file__).resolve().parent
load_dotenv(BASE_DIR / ".env")

SITE_URL = os.getenv("KILOSNAP_SITE_URL", "https://kilosnap.com").rstrip("/")
DB_PATH = Path(os.getenv("KILOSNAP_DB_PATH", str(BASE_DIR / "kilosnap.db")))
SEO_CONFIG_PATH = Path(os.getenv("KILOSNAP_SEO_CONFIG", str(BASE_DIR / "seo_config.json")))

_raw_admin_path = os.getenv("KILOSNAP_ADMIN_PATH", "/admin-change-me").strip()
if not _raw_admin_path.startswith("/"):
    _raw_admin_path = "/" + _raw_admin_path
ADMIN_PATH = _raw_admin_path.rstrip("/") or "/admin-change-me"

ADMIN_PASSWORD = os.getenv("KILOSNAP_ADMIN_PASSWORD", "change-me")
DEFAULT_MAX_DEVICES = max(1, int(os.getenv("KILOSNAP_MAX_DEVICES", "2")))
FREE_BATCH_LIMIT = max(1, int(os.getenv("KILOSNAP_FREE_LIMIT", "10")))
GUMROAD_PRODUCT_ID = os.getenv("GUMROAD_PRODUCT_ID", "").strip()
GUMROAD_BUY_URL = os.getenv("GUMROAD_BUY_URL", "https://howler37034.gumroad.com/l/kilosnap-pro").strip()
HOST = os.getenv("KILOSNAP_HOST", "127.0.0.1").strip()
PORT = int(os.getenv("KILOSNAP_PORT", "8090"))

# Persistent secret key so Pro tokens survive server restarts
def _load_or_create_secret() -> str:
    env_secret = os.getenv("KILOSNAP_SECRET_KEY", "").strip()
    if env_secret:
        return env_secret
    secret_file = BASE_DIR / ".kilosnap_secret"
    if secret_file.exists():
        stored = secret_file.read_text(encoding="utf-8").strip()
        if len(stored) >= 32:
            return stored
    generated = secrets.token_hex(32)
    try:
        secret_file.write_text(generated, encoding="utf-8")
        os.chmod(secret_file, 0o600)
    except OSError:
        pass
    return generated

SECRET_KEY = _load_or_create_secret()
PRO_COOKIE_NAME = "ks_pro_token"
ADMIN_COOKIE_NAME = "ks_admin_session"
KEY_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"  # Excludes 0/O/1/I

# -------------------------------------------------------------------------
# SEO Configuration Loader
# -------------------------------------------------------------------------
def load_seo_config() -> Dict[str, Any]:
    with SEO_CONFIG_PATH.open("r", encoding="utf-8") as f:
        data = json.load(f)
    pages_by_slug = {p["slug"]: p for p in data.get("pages", [])}
    data["_pages_by_slug"] = pages_by_slug
    return data

SEO_DATA = load_seo_config()

# Jinja2 searches ./templates first, then ./ (convenient for flat testing)
TEMPLATE_DIRS = [str(BASE_DIR / "templates"), str(BASE_DIR)]
jinja_env = Environment(
    loader=FileSystemLoader(TEMPLATE_DIRS),
    autoescape=select_autoescape(["html", "xml"]),
)

# -------------------------------------------------------------------------
# SQLite Database (WAL Mode)
# -------------------------------------------------------------------------
def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def utc_today_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")

@contextmanager
def get_db():
    conn = sqlite3.connect(str(DB_PATH), timeout=15.0, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute("PRAGMA synchronous=NORMAL;")
    conn.execute("PRAGMA foreign_keys=ON;")
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()

def init_db() -> None:
    with get_db() as conn:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS daily_page_stats (
                stat_date TEXT NOT NULL,
                page_path TEXT NOT NULL,
                pv INTEGER NOT NULL DEFAULT 0,
                uv INTEGER NOT NULL DEFAULT 0,
                images_processed INTEGER NOT NULL DEFAULT 0,
                batches_processed INTEGER NOT NULL DEFAULT 0,
                exact_kb_batches INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY (stat_date, page_path)
            );

            CREATE TABLE IF NOT EXISTS daily_uv_hashes (
                stat_date TEXT NOT NULL,
                page_path TEXT NOT NULL,
                visitor_hash TEXT NOT NULL,
                PRIMARY KEY (stat_date, page_path, visitor_hash)
            );

            CREATE TABLE IF NOT EXISTS license_keys (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                license_key TEXT UNIQUE NOT NULL,
                source TEXT NOT NULL DEFAULT 'local',
                batch_note TEXT NOT NULL DEFAULT '',
                exported INTEGER NOT NULL DEFAULT 0,
                exported_at TEXT,
                max_devices INTEGER NOT NULL DEFAULT 2,
                status TEXT NOT NULL DEFAULT 'active',
                buyer_email TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL,
                first_activated_at TEXT
            );

            CREATE TABLE IF NOT EXISTS license_devices (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                license_key TEXT NOT NULL,
                device_id TEXT NOT NULL,
                user_agent_short TEXT NOT NULL DEFAULT '',
                activated_at TEXT NOT NULL,
                last_seen_at TEXT NOT NULL,
                UNIQUE (license_key, device_id),
                FOREIGN KEY (license_key) REFERENCES license_keys(license_key) ON DELETE CASCADE
            );

            CREATE INDEX IF NOT EXISTS idx_daily_stats_date ON daily_page_stats(stat_date);
            CREATE INDEX IF NOT EXISTS idx_uv_hashes_date ON daily_uv_hashes(stat_date);
            CREATE INDEX IF NOT EXISTS idx_keys_status_exported ON license_keys(status, exported);
            CREATE INDEX IF NOT EXISTS idx_keys_first_act ON license_keys(first_activated_at);
            CREATE INDEX IF NOT EXISTS idx_devices_key ON license_devices(license_key);
            """
        )

# -------------------------------------------------------------------------
# Security: Rate Limiter & HMAC Token Signing
# -------------------------------------------------------------------------
class SlidingWindowRateLimiter:
    """In-memory IP rate limiter with cooldown for brute-force protection."""

    def __init__(self, max_attempts: int = 5, window_sec: int = 60, cooldown_sec: int = 900, max_failures: int = 10):
        self.max_attempts = max_attempts
        self.window_sec = window_sec
        self.cooldown_sec = cooldown_sec
        self.max_failures = max_failures
        self._attempts: Dict[str, deque] = defaultdict(deque)
        self._failures: Dict[str, deque] = defaultdict(deque)
        self._blocked_until: Dict[str, float] = {}
        self._last_prune = time.time()

    def _prune(self, now: float) -> None:
        if now - self._last_prune < 300:
            return
        self._last_prune = now
        for store, horizon in ((self._attempts, self.window_sec), (self._failures, self.cooldown_sec)):
            stale_keys = []
            for k, dq in store.items():
                while dq and now - dq[0] > horizon:
                    dq.popleft()
                if not dq:
                    stale_keys.append(k)
            for k in stale_keys:
                del store[k]
        expired = [k for k, ts in self._blocked_until.items() if ts <= now]
        for k in expired:
            del self._blocked_until[k]

    def check_allowed(self, key: str) -> Optional[int]:
        """Returns retry-after seconds if blocked, else None."""
        now = time.time()
        self._prune(now)
        blocked_until = self._blocked_until.get(key, 0.0)
        if blocked_until > now:
            return int(blocked_until - now) + 1
        dq = self._attempts[key]
        while dq and now - dq[0] > self.window_sec:
            dq.popleft()
        if len(dq) >= self.max_attempts:
            return max(1, int(self.window_sec - (now - dq[0])) + 1)
        dq.append(now)
        return None

    def record_failure(self, key: str) -> None:
        now = time.time()
        dq = self._failures[key]
        while dq and now - dq[0] > self.cooldown_sec:
            dq.popleft()
        dq.append(now)
        if len(dq) >= self.max_failures:
            self._blocked_until[key] = now + self.cooldown_sec
            dq.clear()

    def clear_failures(self, key: str) -> None:
        self._failures.pop(key, None)
        self._blocked_until.pop(key, None)

license_limiter = SlidingWindowRateLimiter(max_attempts=6, window_sec=60, cooldown_sec=900, max_failures=10)
admin_limiter = SlidingWindowRateLimiter(max_attempts=5, window_sec=60, cooldown_sec=900, max_failures=8)

def _sign_payload(payload: Dict[str, Any], purpose: str) -> str:
    raw = json.dumps(payload, separators=(",", ":"), sort_keys=True).encode("utf-8")
    b64 = base64.urlsafe_b64encode(raw).decode("ascii").rstrip("=")
    sig = hmac.new(f"{SECRET_KEY}:{purpose}".encode("utf-8"), b64.encode("ascii"), hashlib.sha256).hexdigest()
    return f"{b64}.{sig}"

def _verify_payload(token: str, purpose: str) -> Optional[Dict[str, Any]]:
    if not token or "." not in token:
        return None
    try:
        b64, sig = token.rsplit(".", 1)
        expected = hmac.new(f"{SECRET_KEY}:{purpose}".encode("utf-8"), b64.encode("ascii"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, expected):
            return None
        pad = "=" * (-len(b64) % 4)
        data = json.loads(base64.urlsafe_b64decode(b64 + pad).decode("utf-8"))
        return data if isinstance(data, dict) else None
    except Exception:
        return None

def get_client_ip(request: Request) -> str:
    real_ip = request.headers.get("x-real-ip")
    if real_ip:
        return real_ip.strip()
    forwarded = request.headers.get("x-forwarded-for")
    if forwarded:
        return forwarded.split(",")[0].strip()
    return request.client.host if request.client else "127.0.0.1"

def is_https_request(request: Request) -> bool:
    proto = request.headers.get("x-forwarded-proto", request.url.scheme)
    return proto.lower() == "https"

def generate_license_key() -> str:
    parts = ["".join(secrets.choice(KEY_ALPHABET) for _ in range(4)) for _ in range(3)]
    return f"KS-{parts[0]}-{parts[1]}-{parts[2]}"

def _short_ua(ua: str) -> str:
    clean = (ua or "").strip()
    return clean[:120]

# -------------------------------------------------------------------------
# Privacy-First Analytics Helpers (GDPR-Friendly, Zero Raw IPs Stored)
# -------------------------------------------------------------------------
_last_uv_cleanup_date: str = ""

def record_page_view(request: Request, page_path: str) -> None:
    """Records anonymous PV and salted-hash daily UV without storing raw IPs."""
    global _last_uv_cleanup_date
    ua = request.headers.get("user-agent", "")
    # Skip obvious crawlers/bots from inflating human PV/UV metrics
    ua_lower = ua.lower()
    if any(bot in ua_lower for bot in ("bot", "crawler", "spider", "slurp", "headless", "curl/", "wget/")):
        return

    today = utc_today_str()
    ip = get_client_ip(request)
    visitor_hash = hashlib.sha256(f"{SECRET_KEY}|{today}|{ip}|{ua[:160]}".encode("utf-8")).hexdigest()[:32]

    try:
        with get_db() as conn:
            # 1. Per-page UV check
            cur = conn.execute(
                "INSERT OR IGNORE INTO daily_uv_hashes (stat_date, page_path, visitor_hash) VALUES (?, ?, ?)",
                (today, page_path, visitor_hash),
            )
            page_is_new_uv = 1 if cur.rowcount == 1 else 0

            conn.execute(
                """
                INSERT INTO daily_page_stats (stat_date, page_path, pv, uv)
                VALUES (?, ?, 1, ?)
                ON CONFLICT(stat_date, page_path) DO UPDATE SET
                    pv = pv + 1,
                    uv = uv + excluded.uv
                """,
                (today, page_path, page_is_new_uv),
            )

            # 2. Site-wide deduplicated UV check (__SITE__)
            cur_site = conn.execute(
                "INSERT OR IGNORE INTO daily_uv_hashes (stat_date, page_path, visitor_hash) VALUES (?, '__SITE__', ?)",
                (today, visitor_hash),
            )
            site_is_new_uv = 1 if cur_site.rowcount == 1 else 0

            conn.execute(
                """
                INSERT INTO daily_page_stats (stat_date, page_path, pv, uv)
                VALUES (?, '__SITE__', 1, ?)
                ON CONFLICT(stat_date, page_path) DO UPDATE SET
                    pv = pv + 1,
                    uv = uv + excluded.uv
                """,
                (today, site_is_new_uv),
            )

            # 3. Lazy daily cleanup of old UV hashes (>2 days old) to keep DB featherweight
            if _last_uv_cleanup_date != today:
                cutoff = (datetime.now(timezone.utc) - timedelta(days=2)).strftime("%Y-%m-%d")
                conn.execute("DELETE FROM daily_uv_hashes WHERE stat_date < ?", (cutoff,))
                _last_uv_cleanup_date = today
    except Exception:
        # Telemetry must never break page rendering
        pass

def check_pro_token_active(token: Optional[str], expected_device_id: Optional[str] = None) -> Dict[str, Any]:
    """Verifies signed Pro token against SQLite status and device binding."""
    payload = _verify_payload(token or "", "pro")
    if not payload:
        return {"active": False}
    license_key = str(payload.get("k", "")).strip().upper()
    device_id = str(payload.get("d", "")).strip()
    if not license_key or not device_id:
        return {"active": False}
    if expected_device_id and expected_device_id != device_id:
        return {"active": False}

    with get_db() as conn:
        row = conn.execute(
            """
            SELECT lk.status, lk.max_devices, ld.device_id
            FROM license_keys lk
            JOIN license_devices ld ON lk.license_key = ld.license_key
            WHERE lk.license_key = ? AND ld.device_id = ?
            """,
            (license_key, device_id),
        ).fetchone()
        if not row or row["status"] != "active":
            return {"active": False}
        conn.execute(
            "UPDATE license_devices SET last_seen_at = ? WHERE license_key = ? AND device_id = ?",
            (utc_now_iso(), license_key, device_id),
        )
        masked = license_key[:7] + "••••" + license_key[-4:] if len(license_key) >= 12 else "••••"
        return {
            "active": True,
            "license_masked": masked,
            "max_devices": row["max_devices"],
        }

# -------------------------------------------------------------------------
# FastAPI App Initialization
# -------------------------------------------------------------------------
app = FastAPI(title="KiloSnap", docs_url=None, redoc_url=None, openapi_url=None)

static_dir = BASE_DIR / "static"
if static_dir.exists() and static_dir.is_dir():
    app.mount("/static", StaticFiles(directory=str(static_dir)), name="static")

@app.on_event("startup")
def on_startup() -> None:
    init_db()
    if ADMIN_PASSWORD == "change-me":
        print("[KiloSnap WARNING] KILOSNAP_ADMIN_PASSWORD is using the default value! Set it in .env before going live.")
    print(f"[KiloSnap] Ready on port {PORT} | SEO Pages: {len(SEO_DATA.get('pages', []))} | Gumroad Fallback: {'ON' if GUMROAD_PRODUCT_ID else 'OFF'}")

@app.middleware("http")
async def normalize_and_headers_middleware(request: Request, call_next):
    path = request.url.path
    # 301 redirect trailing slash on SEO pages (except root "/" and static/api)
    if len(path) > 1 and path.endswith("/") and not path.startswith("/api/") and not path.startswith("/static/"):
        target = path.rstrip("/")
        if request.url.query:
            target = f"{target}?{request.url.query}"
        return RedirectResponse(url=target, status_code=301)

    response = await call_next(request)

    # Hard noindex headers for stealth admin path
    if path == ADMIN_PATH or path.startswith(f"{ADMIN_PATH}/"):
        response.headers["X-Robots-Tag"] = "noindex, nofollow, noarchive"
        response.headers["Cache-Control"] = "no-store, max-age=0"

    return response

# -------------------------------------------------------------------------
# Pydantic Schemas
# -------------------------------------------------------------------------
class LicenseActivateReq(BaseModel):
    license_key: str = Field(..., min_length=6, max_length=120)
    device_id: str = Field(..., min_length=8, max_length=128)

class AdminLoginReq(BaseModel):
    password: str = Field(..., min_length=1, max_length=200)

class KeyGenerateReq(BaseModel):
    count: int = Field(default=50, ge=1, le=1000)
    batch_note: str = Field(default="", max_length=120)
    max_devices: int = Field(default=DEFAULT_MAX_DEVICES, ge=1, le=20)

# -------------------------------------------------------------------------
# Public API: License Dual-Insurance Verification & Status
# -------------------------------------------------------------------------
async def _verify_gumroad_fallback(license_key: str) -> Optional[Dict[str, Any]]:
    """Calls Gumroad official /v2/licenses/verify if GUMROAD_PRODUCT_ID is configured."""
    if not GUMROAD_PRODUCT_ID:
        return None
    try:
        async with httpx.AsyncClient(timeout=8.0) as client:
            resp = await client.post(
                "https://api.gumroad.com/v2/licenses/verify",
                data={
                    "product_id": GUMROAD_PRODUCT_ID,
                    "license_key": license_key,
                    "increment_uses_count": "true",
                },
            )
        if resp.status_code != 200:
            return None
        data = resp.json()
        if not data.get("success"):
            return None
        purchase = data.get("purchase") or {}
        # Reject refunded / chargebacked / disputed purchases
        if purchase.get("refunded") or purchase.get("chargebacked") or purchase.get("disputed"):
            return None
        return {
            "valid": True,
            "email": str(purchase.get("email") or "").strip()[:160],
        }
    except Exception:
        return None

@app.post("/api/license/activate")
@app.post("/api/activate")
async def api_license_activate(body: LicenseActivateReq, request: Request):
    ip = get_client_ip(request)
    retry_after = license_limiter.check_allowed(ip)
    if retry_after:
        return JSONResponse(
            status_code=429,
            content={"ok": False, "error": f"Too many attempts. Please wait {retry_after} seconds and try again."},
        )

    key = body.license_key.strip().upper()
    device_id = body.device_id.strip()
    ua_short = _short_ua(request.headers.get("user-agent", ""))
    now = utc_now_iso()

    with get_db() as conn:
        key_row = conn.execute(
            "SELECT * FROM license_keys WHERE license_key = ?",
            (key,),
        ).fetchone()

    # Step 2: Dual-Insurance Gumroad API Fallback if not found in local pool
    if not key_row and GUMROAD_PRODUCT_ID:
        gr_result = await _verify_gumroad_fallback(key)
        if gr_result and gr_result.get("valid"):
            with get_db() as conn:
                conn.execute(
                    """
                    INSERT OR IGNORE INTO license_keys
                    (license_key, source, batch_note, exported, exported_at, max_devices, status, buyer_email, created_at)
                    VALUES (?, 'gumroad_api', 'Gumroad API Auto-Sync', 1, ?, ?, 'active', ?, ?)
                    """,
                    (key, now, DEFAULT_MAX_DEVICES, gr_result.get("email", ""), now),
                )
                key_row = conn.execute("SELECT * FROM license_keys WHERE license_key = ?", (key,)).fetchone()

    if not key_row:
        license_limiter.record_failure(ip)
        return JSONResponse(
            status_code=400,
            content={"ok": False, "error": "Invalid license key. Please double-check your Gumroad receipt."},
        )

    if key_row["status"] != "active":
        license_limiter.record_failure(ip)
        return JSONResponse(
            status_code=403,
            content={"ok": False, "error": "This license key has been revoked. Please contact support."},
        )

    max_devices = int(key_row["max_devices"])
    with get_db() as conn:
        existing_device = conn.execute(
            "SELECT id FROM license_devices WHERE license_key = ? AND device_id = ?",
            (key, device_id),
        ).fetchone()

        if existing_device:
            conn.execute(
                "UPDATE license_devices SET last_seen_at = ?, user_agent_short = ? WHERE id = ?",
                (now, ua_short, existing_device["id"]),
            )
            used_devices = conn.execute(
                "SELECT COUNT(*) AS cnt FROM license_devices WHERE license_key = ?", (key,)
            ).fetchone()["cnt"]
        else:
            used_devices = conn.execute(
                "SELECT COUNT(*) AS cnt FROM license_devices WHERE license_key = ?", (key,)
            ).fetchone()["cnt"]
            if used_devices >= max_devices:
                return JSONResponse(
                    status_code=403,
                    content={
                        "ok": False,
                        "error": f"Device limit reached ({used_devices}/{max_devices} devices active). Email {SEO_DATA['site']['support_email']} to reset your devices.",
                    },
                )
            conn.execute(
                """
                INSERT INTO license_devices (license_key, device_id, user_agent_short, activated_at, last_seen_at)
                VALUES (?, ?, ?, ?, ?)
                """,
                (key, device_id, ua_short, now, now),
            )
            if not key_row["first_activated_at"]:
                conn.execute(
                    "UPDATE license_keys SET first_activated_at = ? WHERE license_key = ?",
                    (now, key),
                )
            used_devices += 1

    license_limiter.clear_failures(ip)
    token = _sign_payload({"k": key, "d": device_id, "iat": int(time.time())}, "pro")
    masked = key[:7] + "••••" + key[-4:] if len(key) >= 12 else "••••"

    resp = JSONResponse(
        content={
            "ok": True,
            "pro": True,
            "token": token,
            "license_masked": masked,
            "devices_used": used_devices,
            "max_devices": max_devices,
            "message": "KiloSnap Pro unlocked! Unlimited bulk batches are now active on this device.",
        }
    )
    resp.set_cookie(
        key=PRO_COOKIE_NAME,
        value=token,
        max_age=60 * 60 * 24 * 365 * 5,  # 5 years
        httponly=True,
        samesite="lax",
        secure=is_https_request(request),
        path="/",
    )
    return resp

@app.get("/api/license/status")
async def api_license_status(request: Request, device_id: Optional[str] = Query(default=None)):
    token = request.cookies.get(PRO_COOKIE_NAME) or request.headers.get("x-kilosnap-token")
    info = check_pro_token_active(token, expected_device_id=device_id)
    return JSONResponse(
        content={
            "pro": info["active"],
            "free_limit": FREE_BATCH_LIMIT,
            "license_masked": info.get("license_masked", ""),
            "max_devices": info.get("max_devices", DEFAULT_MAX_DEVICES),
        }
    )

# -------------------------------------------------------------------------
# Public API: Privacy-First Anonymous Image Counter Beacon
# -------------------------------------------------------------------------
@app.post("/api/stats/track")
async def api_stats_track(request: Request):
    """Receives tiny anonymous count-only beacon after local batch completes."""
    try:
        raw_body = await request.body()
        if not raw_body or len(raw_body) > 1024:
            return Response(status_code=204)
        data = json.loads(raw_body.decode("utf-8"))
        count = int(data.get("count", 0))
        if count <= 0 or count > 5000:
            return Response(status_code=204)
        exact_kb = 1 if data.get("exact_kb") else 0
        raw_path = str(data.get("page_path") or "/").strip().split("?")[0]
        if raw_path != "/":
            raw_path = raw_path.rstrip("/")
        # Validate against known routes to keep analytics clean
        valid_paths = {"/"} | {p["path"] for p in SEO_DATA.get("pages", [])}
        page_path = raw_path if raw_path in valid_paths else "/"
        today = utc_today_str()

        with get_db() as conn:
            for target_path in (page_path, "__SITE__"):
                conn.execute(
                    """
                    INSERT INTO daily_page_stats (stat_date, page_path, images_processed, batches_processed, exact_kb_batches)
                    VALUES (?, ?, ?, 1, ?)
                    ON CONFLICT(stat_date, page_path) DO UPDATE SET
                        images_processed = images_processed + excluded.images_processed,
                        batches_processed = batches_processed + 1,
                        exact_kb_batches = exact_kb_batches + excluded.exact_kb_batches
                    """,
                    (today, target_path, count, exact_kb),
                )
    except Exception:
        pass
    return Response(status_code=204)

# -------------------------------------------------------------------------
# Health, Robots.txt & Sitemap.xml
# -------------------------------------------------------------------------
@app.get("/health")
async def health_check():
    return {"status": "ok", "service": "kilosnap", "seo_pages": len(SEO_DATA.get("pages", []))}

@app.get("/robots.txt", response_class=PlainTextResponse)
async def robots_txt():
    # Stealth admin path is intentionally omitted from robots.txt
    content = (
        "User-agent: *\n"
        "Allow: /\n"
        "Disallow: /api/\n\n"
        f"Sitemap: {SITE_URL}/sitemap.xml\n"
    )
    return PlainTextResponse(content=content, media_type="text/plain; charset=utf-8")

@app.get("/sitemap.xml")
async def sitemap_xml():
    today = utc_today_str()
    entries = [
        (f"{SITE_URL}/", SEO_DATA["home"].get("priority", "1.0")),
    ]
    for p in SEO_DATA.get("pages", []):
        entries.append((f"{SITE_URL}{p['path']}", p.get("priority", "0.8")))

    xml_items = []
    for loc, prio in entries:
        xml_items.append(
            f"  <url>\n"
            f"    <loc>{loc}</loc>\n"
            f"    <lastmod>{today}</lastmod>\n"
            f"    <changefreq>weekly</changefreq>\n"
            f"    <priority>{prio}</priority>\n"
            f"  </url>"
        )
    xml_body = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(xml_items)
        + "\n</urlset>\n"
    )
    return Response(content=xml_body, media_type="application/xml; charset=utf-8")

# -------------------------------------------------------------------------
# Stealth Admin Auth Helpers & Endpoints
# -------------------------------------------------------------------------
def _is_admin_authed(request: Request) -> bool:
    cookie = request.cookies.get(ADMIN_COOKIE_NAME)
    payload = _verify_payload(cookie or "", "admin")
    if not payload:
        return False
    exp = int(payload.get("exp", 0))
    return exp > int(time.time())

def _require_admin(request: Request) -> None:
    if not _is_admin_authed(request):
        raise HTTPException(status_code=401, detail="Unauthorized")

@app.get(ADMIN_PATH, response_class=HTMLResponse)
async def stealth_admin_page(request: Request):
    tmpl = jinja_env.get_template("admin.html")
    html = tmpl.render(
        admin_path=ADMIN_PATH,
        is_authed=_is_admin_authed(request),
        site_url=SITE_URL,
        default_max_devices=DEFAULT_MAX_DEVICES,
        gumroad_fallback_enabled=bool(GUMROAD_PRODUCT_ID),
    )
    return HTMLResponse(content=html)

@app.post(f"{ADMIN_PATH}/api/login")
async def admin_login(body: AdminLoginReq, request: Request):
    ip = get_client_ip(request)
    retry_after = admin_limiter.check_allowed(ip)
    if retry_after:
        return JSONResponse(status_code=429, content={"ok": False, "error": f"Locked out for {retry_after}s."})

    if not hmac.compare_digest(body.password, ADMIN_PASSWORD):
        admin_limiter.record_failure(ip)
        return JSONResponse(status_code=401, content={"ok": False, "error": "Invalid admin password."})

    admin_limiter.clear_failures(ip)
    token = _sign_payload({"role": "admin", "exp": int(time.time()) + 60 * 60 * 24 * 7}, "admin")
    resp = JSONResponse(content={"ok": True})
    resp.set_cookie(
        key=ADMIN_COOKIE_NAME,
        value=token,
        max_age=60 * 60 * 24 * 7,
        httponly=True,
        samesite="lax",
        secure=is_https_request(request),
        path=ADMIN_PATH,
    )
    return resp

@app.post(f"{ADMIN_PATH}/api/logout")
async def admin_logout():
    resp = JSONResponse(content={"ok": True})
    resp.delete_cookie(key=ADMIN_COOKIE_NAME, path=ADMIN_PATH)
    return resp

@app.get(f"{ADMIN_PATH}/api/overview")
async def admin_overview(request: Request):
    _require_admin(request)
    today = utc_today_str()
    days_14 = [(datetime.now(timezone.utc) - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(13, -1, -1)]
    start_14 = days_14[0]

    with get_db() as conn:
        # Site-wide totals & today
        totals = conn.execute(
            """
            SELECT
                COALESCE(SUM(pv), 0) AS total_pv,
                COALESCE(SUM(uv), 0) AS total_uv,
                COALESCE(SUM(images_processed), 0) AS total_images,
                COALESCE(SUM(batches_processed), 0) AS total_batches,
                COALESCE(SUM(exact_kb_batches), 0) AS total_exact_kb
            FROM daily_page_stats
            WHERE page_path = '__SITE__'
            """
        ).fetchone()

        today_row = conn.execute(
            """
            SELECT
                COALESCE(pv, 0) AS pv,
                COALESCE(uv, 0) AS uv,
                COALESCE(images_processed, 0) AS images,
                COALESCE(batches_processed, 0) AS batches
            FROM daily_page_stats
            WHERE page_path = '__SITE__' AND stat_date = ?
            """,
            (today,),
        ).fetchone()

        # License stats
        key_summary = conn.execute(
            """
            SELECT
                COUNT(*) AS total_keys,
                SUM(CASE WHEN exported = 0 AND status = 'active' AND source = 'local' AND first_activated_at IS NULL AND NOT EXISTS (SELECT 1 FROM license_devices ld WHERE ld.license_key = license_keys.license_key) THEN 1 ELSE 0 END) AS unexported_keys,
                SUM(CASE WHEN first_activated_at IS NOT NULL THEN 1 ELSE 0 END) AS activated_keys,
                SUM(CASE WHEN first_activated_at IS NOT NULL AND substr(first_activated_at, 1, 10) = ? THEN 1 ELSE 0 END) AS today_activated_keys,
                SUM(CASE WHEN source = 'gumroad_api' THEN 1 ELSE 0 END) AS gumroad_api_keys
            FROM license_keys
            """,
            (today,),
        ).fetchone()

        total_devices = conn.execute("SELECT COUNT(*) AS cnt FROM license_devices").fetchone()["cnt"]
        today_devices = conn.execute(
            "SELECT COUNT(*) AS cnt FROM license_devices WHERE substr(activated_at, 1, 10) = ?", (today,)
        ).fetchone()["cnt"]

        # 14-day trend
        trend_rows = conn.execute(
            """
            SELECT stat_date, pv, uv, images_processed, batches_processed
            FROM daily_page_stats
            WHERE page_path = '__SITE__' AND stat_date >= ?
            """,
            (start_14,),
        ).fetchall()
        trend_map = {r["stat_date"]: dict(r) for r in trend_rows}

        act_trend_rows = conn.execute(
            """
            SELECT substr(first_activated_at, 1, 10) AS act_date, COUNT(*) AS cnt
            FROM license_keys
            WHERE first_activated_at IS NOT NULL AND substr(first_activated_at, 1, 10) >= ?
            GROUP BY act_date
            """,
            (start_14,),
        ).fetchall()
        act_trend_map = {r["act_date"]: r["cnt"] for r in act_trend_rows}

        trend_14d = []
        for d in days_14:
            item = trend_map.get(d, {})
            trend_14d.append(
                {
                    "date": d,
                    "label": d[5:],  # MM-DD
                    "pv": item.get("pv", 0),
                    "uv": item.get("uv", 0),
                    "images": item.get("images_processed", 0),
                    "batches": item.get("batches_processed", 0),
                    "activations": act_trend_map.get(d, 0),
                }
            )

        # Per-SEO-page leaderboard
        page_rows = conn.execute(
            """
            SELECT
                page_path,
                COALESCE(SUM(pv), 0) AS total_pv,
                COALESCE(SUM(uv), 0) AS total_uv,
                COALESCE(SUM(images_processed), 0) AS total_images,
                COALESCE(SUM(batches_processed), 0) AS total_batches,
                COALESCE(SUM(CASE WHEN stat_date = ? THEN pv ELSE 0 END), 0) AS today_pv,
                COALESCE(SUM(CASE WHEN stat_date = ? THEN images_processed ELSE 0 END), 0) AS today_images
            FROM daily_page_stats
            WHERE page_path != '__SITE__'
            GROUP BY page_path
            ORDER BY total_pv DESC, total_images DESC
            """,
            (today, today),
        ).fetchall()

        # Ensure all configured SEO routes appear even with 0 traffic
        page_stats_map = {r["page_path"]: dict(r) for r in page_rows}
        configured_paths = ["/"] + [p["path"] for p in SEO_DATA.get("pages", [])]
        page_ranking = []
        for path in configured_paths:
            r = page_stats_map.get(
                path,
                {
                    "page_path": path,
                    "total_pv": 0,
                    "total_uv": 0,
                    "total_images": 0,
                    "total_batches": 0,
                    "today_pv": 0,
                    "today_images": 0,
                },
            )
            page_ranking.append(r)
        page_ranking.sort(key=lambda x: (x["total_pv"], x["total_images"]), reverse=True)

    total_uv = int(totals["total_uv"] or 0)
    activated_keys = int(key_summary["activated_keys"] or 0)
    conv_rate = round((activated_keys / total_uv) * 100, 2) if total_uv > 0 else 0.0

    return {
        "today_date": today,
        "gumroad_fallback_enabled": bool(GUMROAD_PRODUCT_ID),
        "kpis": {
            "total_pv": int(totals["total_pv"] or 0),
            "today_pv": int(today_row["pv"]) if today_row else 0,
            "total_uv": total_uv,
            "today_uv": int(today_row["uv"]) if today_row else 0,
            "total_images": int(totals["total_images"] or 0),
            "today_images": int(today_row["images"]) if today_row else 0,
            "total_batches": int(totals["total_batches"] or 0),
            "today_batches": int(today_row["batches"]) if today_row else 0,
            "activated_keys": activated_keys,
            "today_activated_keys": int(key_summary["today_activated_keys"] or 0),
            "total_devices": int(total_devices),
            "today_devices": int(today_devices),
            "total_keys": int(key_summary["total_keys"] or 0),
            "unexported_keys": int(key_summary["unexported_keys"] or 0),
            "gumroad_api_keys": int(key_summary["gumroad_api_keys"] or 0),
            "conversion_rate": conv_rate,
        },
        "trend_14d": trend_14d,
        "page_ranking": page_ranking,
    }

@app.get(f"{ADMIN_PATH}/api/keys")
async def admin_list_keys(
    request: Request,
    q: str = Query(default=""),
    filter_mode: str = Query(default="all", alias="filter"),
    limit: int = Query(default=100, ge=1, le=500),
):
    _require_admin(request)
    where_clauses = []
    params: List[Any] = []

    q_clean = q.strip()
    if q_clean:
        like = f"%{q_clean}%"
        where_clauses.append("(lk.license_key LIKE ? OR lk.batch_note LIKE ? OR lk.buyer_email LIKE ?)")
        params.extend([like, like, like])

    if filter_mode == "unexported":
        where_clauses.append(
            "lk.source = 'local' AND lk.exported = 0 AND lk.status = 'active' "
            "AND lk.first_activated_at IS NULL "
            "AND NOT EXISTS (SELECT 1 FROM license_devices ld WHERE ld.license_key = lk.license_key)"
        )
    elif filter_mode == "activated":
        where_clauses.append("lk.first_activated_at IS NOT NULL")
    elif filter_mode == "revoked":
        where_clauses.append("lk.status = 'revoked'")
    elif filter_mode == "gumroad":
        where_clauses.append("lk.source = 'gumroad_api'")

    where_sql = ("WHERE " + " AND ".join(where_clauses)) if where_clauses else ""

    with get_db() as conn:
        rows = conn.execute(
            f"""
            SELECT
                lk.*,
                COUNT(ld.id) AS devices_used,
                MAX(ld.last_seen_at) AS last_seen_at
            FROM license_keys lk
            LEFT JOIN license_devices ld ON lk.license_key = ld.license_key
            {where_sql}
            GROUP BY lk.id
            ORDER BY lk.id DESC
            LIMIT ?
            """,
            params + [limit],
        ).fetchall()

    return {"items": [dict(r) for r in rows]}

@app.post(f"{ADMIN_PATH}/api/keys/generate")
async def admin_generate_keys(body: KeyGenerateReq, request: Request):
    _require_admin(request)
    now = utc_now_iso()
    note = body.batch_note.strip() or f"Batch {utc_today_str()}"
    generated: List[str] = []

    with get_db() as conn:
        attempts = 0
        while len(generated) < body.count and attempts < body.count * 5:
            attempts += 1
            candidate = generate_license_key()
            try:
                conn.execute(
                    """
                    INSERT INTO license_keys
                    (license_key, source, batch_note, exported, max_devices, status, created_at)
                    VALUES (?, 'local', ?, 0, ?, 'active', ?)
                    """,
                    (candidate, note, body.max_devices, now),
                )
                generated.append(candidate)
            except sqlite3.IntegrityError:
                continue

    return {
        "ok": True,
        "count": len(generated),
        "batch_note": note,
        "max_devices": body.max_devices,
        "keys": generated,
    }

@app.get(f"{ADMIN_PATH}/api/keys/export")
async def admin_export_keys(
    request: Request,
    scope: str = Query(default="unexported"),
    mark_exported: bool = Query(default=True),
):
    """Exports plain-text 1-key-per-line list ready to paste directly into Gumroad."""
    _require_admin(request)
    now = utc_now_iso()

    with get_db() as conn:
        if scope == "all_unused":
            rows = conn.execute(
                """
                SELECT lk.license_key FROM license_keys lk
                WHERE lk.source = 'local'
                  AND lk.status = 'active'
                  AND lk.first_activated_at IS NULL
                  AND NOT EXISTS (
                      SELECT 1 FROM license_devices ld WHERE ld.license_key = lk.license_key
                  )
                ORDER BY lk.id ASC
                """
            ).fetchall()
        else:
            rows = conn.execute(
                """
                SELECT lk.license_key FROM license_keys lk
                WHERE lk.source = 'local'
                  AND lk.status = 'active'
                  AND lk.exported = 0
                  AND lk.first_activated_at IS NULL
                  AND NOT EXISTS (
                      SELECT 1 FROM license_devices ld WHERE ld.license_key = lk.license_key
                  )
                ORDER BY lk.id ASC
                """
            ).fetchall()

        keys = [r["license_key"] for r in rows]
        if keys and mark_exported and scope == "unexported":
            conn.executemany(
                "UPDATE license_keys SET exported = 1, exported_at = ? WHERE license_key = ?",
                [(now, k) for k in keys],
            )

    text_body = "\n".join(keys) + ("\n" if keys else "")
    filename = f"kilosnap-gumroad-keys-{utc_today_str()}-{len(keys)}.txt"
    return PlainTextResponse(
        content=text_body,
        headers={
            "Content-Disposition": f'attachment; filename="{filename}"',
            "X-Exported-Count": str(len(keys)),
        },
    )

@app.post(f"{ADMIN_PATH}/api/keys/{{license_key}}/reset-devices")
async def admin_reset_devices(license_key: str, request: Request):
    _require_admin(request)
    key = license_key.strip().upper()
    with get_db() as conn:
        exists = conn.execute("SELECT id FROM license_keys WHERE license_key = ?", (key,)).fetchone()
        if not exists:
            raise HTTPException(status_code=404, detail="License key not found")
        cur = conn.execute("DELETE FROM license_devices WHERE license_key = ?", (key,))
    return {"ok": True, "license_key": key, "removed_devices": cur.rowcount}

@app.post(f"{ADMIN_PATH}/api/keys/{{license_key}}/toggle-status")
async def admin_toggle_key_status(license_key: str, request: Request):
    _require_admin(request)
    key = license_key.strip().upper()
    with get_db() as conn:
        row = conn.execute("SELECT status FROM license_keys WHERE license_key = ?", (key,)).fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="License key not found")
        new_status = "revoked" if row["status"] == "active" else "active"
        conn.execute("UPDATE license_keys SET status = ? WHERE license_key = ?", (new_status, key))
    return {"ok": True, "license_key": key, "status": new_status}

# -------------------------------------------------------------------------
# Decoy Standard Admin Paths (Always 404)
# -------------------------------------------------------------------------
@app.get("/admin")
@app.get("/login")
@app.get("/dashboard")
@app.get("/wp-admin")
async def decoy_404():
    raise HTTPException(status_code=404, detail="Not Found")

# -------------------------------------------------------------------------
# SSR Landing Page Renderer (Home + 12 SEO Long-Tail Pages)
# -------------------------------------------------------------------------
def _build_json_ld(page_cfg: Dict[str, Any], canonical_url: str) -> str:
    app_schema = {
        "@context": "https://schema.org",
        "@type": "SoftwareApplication",
        "name": f"KiloSnap — {page_cfg['h1']}",
        "applicationCategory": "MultimediaApplication",
        "operatingSystem": "Web, macOS, Windows, iOS, Android",
        "url": canonical_url,
        "description": page_cfg["meta_description"],
        "offers": [
            {
                "@type": "Offer",
                "name": "Free Plan (Up to 10 images per batch)",
                "price": "0",
                "priceCurrency": "USD",
            },
            {
                "@type": "Offer",
                "name": "KiloSnap Pro Lifetime (Unlimited Bulk Batch)",
                "price": SEO_DATA["site"]["price_usd"],
                "priceCurrency": "USD",
            },
        ],
    }

    faq_entities = [
        {
            "@type": "Question",
            "name": item["q"],
            "acceptedAnswer": {"@type": "Answer", "text": item["a"]},
        }
        for item in page_cfg.get("faqs", [])
    ]

    graph: List[Dict[str, Any]] = [app_schema]
    if faq_entities:
        graph.append(
            {
                "@context": "https://schema.org",
                "@type": "FAQPage",
                "mainEntity": faq_entities,
            }
        )
    return json.dumps(graph, ensure_ascii=False)

def _render_seo_page(request: Request, page_cfg: Dict[str, Any]) -> HTMLResponse:
    page_path = page_cfg["path"]
    record_page_view(request, page_path)

    canonical_url = f"{SITE_URL}{page_path}" if page_path != "/" else f"{SITE_URL}/"
    pro_info = check_pro_token_active(request.cookies.get(PRO_COOKIE_NAME))

    # Group pages by category for footer internal-link SEO matrix
    footer_groups: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for p in SEO_DATA.get("pages", []):
        footer_groups[p.get("category", "Tools")].append(p)

    # Graceful placeholder if Step 2 index.html hasn't been added yet
    index_candidates = [BASE_DIR / "templates" / "index.html", BASE_DIR / "index.html"]
    if not any(p.exists() for p in index_candidates):
        preset_json = json.dumps(page_cfg["preset"], indent=2)
        links = "".join(
            f'<li style="margin:6px 0;"><a href="{p["path"]}" style="color:#0066cc;text-decoration:none;">{p["path"]}</a> — {p["nav_label"]}</li>'
            for p in SEO_DATA.get("pages", [])
        )
        return HTMLResponse(
            content=f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>{page_cfg['title']}</title>
  <meta name="description" content="{page_cfg['meta_description']}" />
  <link rel="canonical" href="{canonical_url}" />
  <script type="application/ld+json">{_build_json_ld(page_cfg, canonical_url)}</script>
</head>
<body style="font-family:-apple-system,BlinkMacSystemFont,'SF Pro Text',sans-serif;max-width:760px;margin:64px auto;padding:0 24px;color:#1d1d1f;line-height:1.6;">
  <div style="display:inline-block;padding:4px 12px;border-radius:999px;background:#f5f5f7;font-size:13px;font-weight:600;color:#6e6e73;">KiloSnap Step 1 Backend Active • Awaiting Step 2 index.html</div>
  <h1 style="font-size:34px;letter-spacing:-0.02em;margin:16px 0 8px;">{page_cfg['h1']}</h1>
  <p style="color:#6e6e73;font-size:17px;">{page_cfg['subtitle']}</p>
  <pre style="background:#f5f5f7;padding:16px;border-radius:12px;font-size:13px;overflow:auto;">Preset injected for {page_path}:
{preset_json}</pre>
  <h3 style="margin-top:28px;">12 Active SEO Routes</h3>
  <ul style="padding-left:20px;">{links}</ul>
  <p style="margin-top:24px;font-size:14px;color:#6e6e73;">Check <a href="/sitemap.xml">/sitemap.xml</a>, <a href="/robots.txt">/robots.txt</a>, and <a href="/health">/health</a>.</p>
</body>
</html>"""
        )

    tmpl = jinja_env.get_template("index.html")
    html = tmpl.render(
        site=SEO_DATA["site"],
        page=page_cfg,
        canonical_url=canonical_url,
        json_ld=_build_json_ld(page_cfg, canonical_url),
        preset_json=json.dumps(page_cfg["preset"]),
        all_pages=SEO_DATA.get("pages", []),
        footer_groups=dict(footer_groups),
        free_limit=FREE_BATCH_LIMIT,
        gumroad_buy_url=GUMROAD_BUY_URL,
        pro_active=pro_info["active"],
        license_masked=pro_info.get("license_masked", ""),
    )
    return HTMLResponse(content=html)

@app.get("/", response_class=HTMLResponse)
async def ssr_home(request: Request):
    return _render_seo_page(request, SEO_DATA["home"])

@app.get("/{slug}", response_class=HTMLResponse)
async def ssr_seo_landing(slug: str, request: Request):
    page_cfg = SEO_DATA["_pages_by_slug"].get(slug)
    if not page_cfg:
        raise HTTPException(status_code=404, detail="Page not found")
    return _render_seo_page(request, page_cfg)

# -------------------------------------------------------------------------
# Entry Point
# -------------------------------------------------------------------------
if __name__ == "__main__":
    import uvicorn

    uvicorn.run(
        "server:app",
        host=HOST,
        port=PORT,
        reload=False,
        proxy_headers=True,
        forwarded_allow_ips="*",
    )
