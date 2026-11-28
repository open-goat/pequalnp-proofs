#!/usr/bin/env python3
"""
nim_client.py — Crash-safe NVIDIA NIM chat-completion client.

Dual-model routing:
  * ARCHITECT_MODEL   (550B, from $ARCHITECT_MODEL) — DAG design, theorem splitting,
    statement repair, stalled-lemma bisection, axiom auditing.
  * WORKER_MODEL      (30B, nemotron-3-nano-omni-30b-a3b-reasoning) — discharging
    individual `sorry` stubs inside bounded leaf lemmas and writing empirical Python
    falsification scripts.

Resilience (Section 2 of the metaprompt):
  * Honors `Retry-After` headers when present.
  * Decorrelated jittered exponential backoff: 15s -> ... -> 900s (15 min) poll interval.
  * Total outage patience up to 21600s (6 hours) per call.
  * Heartbeat every 15 minutes to .agent_state/logs/outage.log during outages.
  * Outages / rate limits NEVER increment a lemma's mathematical failure counter and
    NEVER trigger a 550B split — they raise NIMOutageExhausted (transient) instead.

The API key is read exclusively from os.environ["NVIDIA_API_KEY"] and is never
hardcoded or logged.
"""

from __future__ import annotations

import json
import logging
import os
import random
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

import httpx

# --------------------------------------------------------------------------- #
# Configuration
# --------------------------------------------------------------------------- #
BASE_URL = os.environ.get("NVIDIA_BASE_URL", "https://integrate.api.nvidia.com/v1").rstrip("/")

def _require_api_key() -> str:
    key = os.environ.get("NVIDIA_API_KEY")
    if not key:
        raise RuntimeError("NVIDIA_API_KEY environment variable is not set")
    return key

API_KEY = _require_api_key()

ARCHITECT_MODEL = os.environ.get("ARCHITECT_MODEL")  # 550B — set by operator
WORKER_MODEL = "nvidia/nemotron-3-nano-omni-30b-a3b-reasoning"  # 30B leaf worker

AGENT_STATE = Path(".agent_state")
LOG_DIR = AGENT_STATE / "logs"
CHECKPOINT_DIR = AGENT_STATE / "checkpoints"
OUTAGE_LOG = LOG_DIR / "outage.log"

INITIAL_BACKOFF = 15.0       # seconds
MAX_BACKOFF = 900.0          # seconds (15-minute poll interval)
MAX_PATIENCE = 21_600.0      # seconds (6 hours) per call
HEARTBEAT_INTERVAL = 900.0   # seconds (15 minutes)

RETRYABLE_STATUS = {408, 429, 500, 502, 503, 504}

# --------------------------------------------------------------------------- #
# Logging (key is never emitted)
# --------------------------------------------------------------------------- #
logger = logging.getLogger("nim_client")
if not logger.handlers:
    _h = logging.StreamHandler()
    _h.setFormatter(logging.Formatter("[nim_client %(asctime)s %(levelname)s] %(message)s"))
    logger.addHandler(_h)
    logger.setLevel(logging.INFO)


def _heartbeat(status: Optional[int], retry_after: Optional[float], elapsed: float) -> None:
    """Append an outage heartbeat. Never logs the API key."""
    try:
        LOG_DIR.mkdir(parents=True, exist_ok=True)
        line = (
            f"{datetime_iso()} | outage | status={status} "
            f"retry_after={retry_after} elapsed={elapsed:.1f}s | "
            f"still backing off (patience {MAX_PATIENCE:.0f}s)\n"
        )
        with OUTAGE_LOG.open("a", encoding="utf-8") as f:
            f.write(line)
    except Exception:  # logging must never break the caller
        logger.debug("failed to write outage heartbeat", exc_info=True)


def datetime_iso() -> str:
    from datetime import datetime, timezone

    return datetime.now(timezone.utc).isoformat()


# --------------------------------------------------------------------------- #
# Exceptions
# --------------------------------------------------------------------------- #
class NIMError(Exception):
    """Base class for NIM client errors."""


class NIMFatal(NIMError):
    """Non-retryable API error (e.g. 400/401/403/404/422). Not an outage."""


class NIMRetryable(NIMError):
    """Retryable API or network error. Carries optional Retry-After seconds."""

    def __init__(self, message: str, status: Optional[int] = None,
                 retry_after: Optional[float] = None):
        super().__init__(message)
        self.status = status
        self.retry_after = retry_after


class NIMOutageExhausted(NIMError):
    """
    Patience (6h) exhausted while retrying a transient failure.

    IMPORTANT: this is a TRANSIENT infrastructure failure, never a mathematical
    failure. Callers must NOT increment failure counters or trigger a 550B split
    because of this exception.
    """


# --------------------------------------------------------------------------- #
# HTTP transport
# --------------------------------------------------------------------------- #
def _build_headers() -> dict[str, str]:
    return {
        "Authorization": f"Bearer {API_KEY}",
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "collatz-hunter-orchestrator/1.0",
    }


def _post_json(client: httpx.Client, path: str, payload: dict[str, Any],
               timeout: float) -> httpx.Response:
    url = f"{BASE_URL}{path}"
    return client.post(url, json=payload, timeout=timeout)


# --------------------------------------------------------------------------- #
# Core resilient call
# --------------------------------------------------------------------------- #
def chat_completion(
    model: str,
    messages: list[dict[str, str]],
    *,
    temperature: float = 0.2,
    max_tokens: int = 4096,
    timeout: float = 600.0,
    extra: Optional[dict[str, Any]] = None,
) -> str:
    """
    Request a chat completion with full outage resilience.

    Returns the assistant's text content. Raises NIMFatal on non-retryable
    errors, NIMOutageExhausted if the 6-hour patience window is exceeded.
    """
    if not model:
        raise ValueError("chat_completion requires a non-empty model")

    payload: dict[str, Any] = {
        "model": model,
        "messages": messages,
        "temperature": temperature,
        "max_tokens": max_tokens,
        "stream": False,
    }
    if extra:
        payload.update(extra)

    deadline = time.time() + MAX_PATIENCE
    backoff = INITIAL_BACKOFF
    previous_sleep = INITIAL_BACKOFF
    last_heartbeat = 0.0

    last_error: Optional[str] = None
    last_status: Optional[int] = None
    last_retry_after: Optional[float] = None

    # A single (sync) client for the duration of this call so connection state
    # is reused across retries.
    with httpx.Client(headers=_build_headers()) as client:
        while True:
            now = time.time()
            try:
                resp = _post_json(client, "/chat/completions", payload, timeout)
                if resp.status_code == 200:
                    data = resp.json()
                    try:
                        msg = data["choices"][0]["message"]
                    except (KeyError, IndexError, TypeError) as e:
                        raise NIMFatal(
                            "malformed NIM response (no choices[0].message): "
                            f"{data!r}"
                        ) from e
                    # Prefer the visible answer; some reasoning models place text in
                    # `reasoning_content` with `content` set to null.
                    content = msg.get("content")
                    if content is None:
                        content = msg.get("reasoning_content") or ""
                    if content is None:
                        content = ""
                    return content
                if resp.status_code in RETRYABLE_STATUS:
                    ra = _parse_retry_after(resp)
                    raise NIMRetryable(
                        f"NIM HTTP {resp.status_code}", status=resp.status_code, retry_after=ra
                    )
                # 400/401/403/404/422 etc.: fatal, do not retry.
                raise NIMFatal(f"NIM HTTP {resp.status_code}: {resp.text[:500]}")
            except NIMRetryable as e:
                last_error = str(e)
                last_status = e.status
                last_retry_after = e.retry_after
            except (httpx.TimeoutException, httpx.ConnectError,
                    httpx.NetworkError, OSError) as e:
                last_error = f"{type(e).__name__}: {e}"
                last_status = None
                last_retry_after = None
            except NIMFatal:
                raise

            # --- backoff bookkeeping after every retryable failure ---
            now = time.time()
            elapsed = now - (deadline - MAX_PATIENCE)
            if now - last_heartbeat >= HEARTBEAT_INTERVAL:
                _heartbeat(last_status, last_retry_after, elapsed)
                last_heartbeat = now

            if last_retry_after is not None:
                sleep_for = min(max(last_retry_after, 0.0), MAX_BACKOFF)
            else:
                # Decorrelated jittered exponential backoff: next sleep depends on the
                # previous sleep (not the attempt number), capped at MAX_BACKOFF.
                sleep_for = min(MAX_BACKOFF,
                                max(INITIAL_BACKOFF, random.random() * previous_sleep * 2.0))
                backoff = min(backoff * 2.0, MAX_BACKOFF)

            remaining = deadline - now
            if sleep_for > remaining:
                sleep_for = remaining

            if sleep_for <= 0.0:
                _heartbeat(last_status, last_retry_after, elapsed)
                raise NIMOutageExhausted(
                    "6-hour patience exhausted "
                    f"(last status={last_status}, retry_after={last_retry_after}, "
                    f"last_error={last_error})"
                )

            previous_sleep = sleep_for
            time.sleep(sleep_for)


def _parse_retry_after(resp: httpx.Response) -> Optional[float]:
    try:
        raw = resp.headers.get("Retry-After")
        if raw is None:
            return None
        return float(raw)
    except (ValueError, TypeError):
        return None


# --------------------------------------------------------------------------- #
# Model routing helpers
# --------------------------------------------------------------------------- #
def is_architect(model: str) -> bool:
    return bool(ARCHITECT_MODEL) and model == ARCHITECT_MODEL


def resolve_model(role: str) -> str:
    """
    Resolve a model for a given role.
      role == "architect" -> ARCHITECT_MODEL (required)
      role == "worker"    -> WORKER_MODEL
    """
    if role == "architect":
        if not ARCHITECT_MODEL:
            raise NIMFatal("ARCHITECT_MODEL is not set; cannot perform 550B routing")
        return ARCHITECT_MODEL
    if role == "worker":
        return WORKER_MODEL
    raise ValueError(f"unknown model role: {role}")


def architect_available() -> bool:
    return bool(ARCHITECT_MODEL)


# --------------------------------------------------------------------------- #
# Smoke test
# --------------------------------------------------------------------------- #
if __name__ == "__main__":  # pragma: no cover
    import sys

    model = sys.argv[1] if len(sys.argv) > 1 else WORKER_MODEL
    print(f"nim_client smoke test -> model={model} base={BASE_URL}")
    try:
        text = chat_completion(
            model,
            [{"role": "user", "content": "Say exactly: PONG"}],
            temperature=0.0,
            max_tokens=16,
            timeout=30,
        )
        print("RESPONSE:", repr(text))
    except NIMOutageExhausted as e:
        print("OUTAGE EXHAUSTED:", e)
    except NIMFatal as e:
        print("FATAL:", e)
    except NIMRetryable as e:
        print("RETRYABLE (should not happen on single smoke test):", e)
