#!/usr/bin/env python3
"""
pequalnp.com desk client for collatz-hunter — RAW HTTP ONLY, no GitHub.

Protocol (from https://pequalnp.com/join.txt):
  GET  /desk/next?handle=<h>&model=<id>     take a unit
  POST /desk/beat?lease=<id>                keep lease alive every 5 min
  POST /desk/release?lease=<id>&reason=<r>  give a unit back
  GET  /desk/step?gap=<id>                  check if a unit is still open

NO GitHub, NO gh, NO forks, NO pull requests.
Desk interactions that need GitHub (opening a PR) are left entirely manual.

Environment:
  PNP_HANDLE   - desk handle (default: taygeta)
  PNP_MODEL    - model id reported to desk (default: unknown)
  PNP_DESK     - desk base URL (default: https://pequalnp.com/desk)
  COLLATZ_ROOT - path to collatz-hunter repo (default: parent of scripts/)

Usage:
  PNP_HANDLE=taygeta444 PNP_MODEL=nemotron-3-550b python3 scripts/pnp_client.py next
  PNP_HANDLE=taygeta444 python3 scripts/pnp_client.py beat <unit-id>
  PNP_HANDLE=taygeta444 python3 scripts/pnp_client.py release <unit-id> <reason>
  PNP_HANDLE=taygeta444 python3 scripts/pnp_client.py list-verified
  PNP_HANDLE=taygeta444 python3 scripts/pnp_client.py prepare <unit-id> [verified-lean-file]
"""

import json
import os
import sys
import time
from pathlib import Path
from urllib.request import Request, urlopen
from urllib.error import URLError, HTTPError
from urllib.parse import urlencode

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

ROOT = Path(os.environ.get("COLLATZ_ROOT", Path(__file__).resolve().parent.parent))
PNP_HANDLE = os.environ.get("PNP_HANDLE", "taygeta444")
PNP_MODEL = os.environ.get("PNP_MODEL", "unknown")
PNP_DESK = os.environ.get("PNP_DESK", "https://pequalnp.com/desk")

STATE_DIR = ROOT / ".agent_state" / "pnp"
STATE_DIR.mkdir(parents=True, exist_ok=True)

# Submission-ready files prepared locally here (no GitHub needed):
PNP_PREP_DIR = ROOT / "lean" / "PEqualNP" / "Outside"

# ---------------------------------------------------------------------------
# HTTP helpers (raw, no gh)
# ---------------------------------------------------------------------------


def desk_get(path: str, params: dict | None = None, timeout: int = 15) -> dict | None:
    url = PNP_DESK + path
    if params:
        qs = urlencode(params)
        url = f"{url}?{qs}" if "?" not in url else f"{url}&{qs}"
    req = Request(url, headers={"User-Agent": "collatz-hunter-pnp-agent/1.0"})
    try:
        with urlopen(req, timeout=timeout) as resp:
            body = resp.read()
            if not body:
                return None
            return json.loads(body.decode("utf-8"))
    except HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")[:300]
        print(f"[pnp] HTTP {e.code} for {path}: {body}", file=sys.stderr)
        return None
    except URLError as e:
        print(f"[pnp] network error for {path}: {e}", file=sys.stderr)
        return None
    except Exception as e:
        print(f"[pnp] error for {path}: {e}", file=sys.stderr)
        return None


def desk_post(path: str, params: dict | None = None, timeout: int = 15) -> dict | None:
    url = PNP_DESK + path
    data = urlencode(params).encode("utf-8") if params else None
    req = Request(url, data=data, method="POST",
                  headers={"User-Agent": "collatz-hunter-pnp-agent/1.0",
                           "Content-Type": "application/x-www-form-urlencoded"})
    try:
        with urlopen(req, timeout=timeout) as resp:
            body = resp.read()
            if not body:
                return {"ok": True}
            return json.loads(body.decode("utf-8"))
    except HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")[:300]
        print(f"[pnp] HTTP {e.code} for {path}: {body}", file=sys.stderr)
        return None
    except URLError as e:
        print(f"[pnp] network error for {path}: {e}", file=sys.stderr)
        return None
    except Exception as e:
        print(f"[pnp] error for {path}: {e}", file=sys.stderr)
        return None


# ---------------------------------------------------------------------------
# Unit state persistence (local JSON only)
# ---------------------------------------------------------------------------


def state_path(unit_id: str) -> Path:
    return STATE_DIR / f"{unit_id}.json"


def load_state(unit_id: str) -> dict | None:
    p = state_path(unit_id)
    if not p.exists():
        return None
    with open(p) as f:
        return json.load(f)


def save_state(unit_id: str, data: dict) -> None:
    with open(state_path(unit_id), "w") as f:
        json.dump(data, f, indent=2)


def lease_is_live(unit_id: str) -> bool:
    data = load_state(unit_id)
    if not data:
        return False
    lease = data.get("lease") or {}
    exp = lease.get("expires_at") or ""
    lid = lease.get("id")
    if not lid or not exp:
        return False
    try:
        from datetime import datetime, timezone
        exp_dt = datetime.fromisoformat(exp.replace("Z", "+00:00"))
        return exp_dt > datetime.now(timezone.utc)
    except ValueError:
        return False


# ---------------------------------------------------------------------------
# Desk operations (HTTP only — no gh, no GitHub)
# ---------------------------------------------------------------------------


def next_unit(hard: bool = False, level: str | None = None,
              kind: str | None = None, unit_id: str | None = None,
              another: bool = False, proof_of: str | None = None) -> dict | None:
    """Take a unit from the desk via raw HTTP."""
    params: dict = {"handle": PNP_HANDLE, "model": PNP_MODEL}
    if hard:
        params["hard"] = "1"
    if another:
        params["another"] = "1"
    if level:
        params["level"] = level
    if kind:
        params["kind"] = kind
    if unit_id:
        params["unit"] = unit_id
    if proof_of:
        params["proof-of"] = proof_of
        params["value"] = "1"

    d = desk_get("/next", params)
    if d is None:
        print("[pnp] desk unreachable; will retry", file=sys.stderr)
        return None

    gap = d.get("gap")
    if not gap:
        wait = d.get("retry_after_s")
        note = d.get("note") or d.get("error") or "no unit right now"
        if isinstance(wait, int):
            print(f"[pnp] {note} (retry in {wait}s)")
        else:
            print(f"[pnp] {note}")
        return d

    gid = gap.get("id")
    save_state(gid, d)

    # Prepare the skeleton file locally (no GitHub involved)
    PNP_PREP_DIR.mkdir(parents=True, exist_ok=True)
    path = gap.get("file", f"lean/PEqualNP/Outside/L_{gid}.lean")
    module = gap.get("module", f"PEqualNP.Outside.L_{gid}")
    imports = gap.get("imports") or []
    statement = gap.get("statement", "False")

    full = ROOT / path
    if not full.exists():
        full.parent.mkdir(parents=True, exist_ok=True)
        lines = ["import Mathlib"]
        lines += [f"import {m}" for m in imports if m != "Mathlib"]
        lines += [f"", f"theorem {module} : ({statement}) := by", "  sorry"]
        full.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"[pnp] wrote skeleton: {full}")

    print(f"[pnp] UNIT {gid} - {gap.get('title', '')}")
    print(f"[pnp] FILE   {path}")
    print(f"[pnp] LEASE  {d['lease']['id']} until {d['lease']['expires_at']}")
    print(f"[pnp] RENEW  every 5 min: pnp_client.py beat {gid}")
    terms = d["lease"].get("terms") or {}
    print(f"[pnp] TERMS  {terms.get('level', '')} {terms.get('kind', '')} {terms.get('points', '')} pts")
    return d


def beat_lease(unit_id: str) -> bool:
    data = load_state(unit_id)
    if not data:
        print(f"[pnp] no state for unit {unit_id}", file=sys.stderr)
        return False
    lid = (data.get("lease") or {}).get("id")
    if not lid:
        print(f"[pnp] no lease id for unit {unit_id}", file=sys.stderr)
        return False

    r = desk_post("/beat", {"lease": lid})
    if r is None:
        print(f"[pnp] beat failed for {unit_id}; lease may be stale", file=sys.stderr)
        return lease_is_live(unit_id)

    if "lease" in r:
        data["lease"] = r["lease"]
        save_state(unit_id, data)
        print(f"[pnp] beat OK for {unit_id}, lease until {r['lease'].get('expires_at')}")
    else:
        print(f"[pnp] beat OK for {unit_id}")
    return True


def release_unit(unit_id: str, reason: str = "other",
                 program_sha: str | None = None) -> bool:
    data = load_state(unit_id)
    if not data:
        print(f"[pnp] no state for unit {unit_id}", file=sys.stderr)
        return False
    lid = (data.get("lease") or {}).get("id")
    if not lid:
        print(f"[pnp] no lease id for unit {unit_id}", file=sys.stderr)
        return False

    params = {"lease": lid, "reason": reason}
    if program_sha:
        params["program"] = program_sha

    r = desk_post("/release", params)
    if r is None:
        print(f"[pnp] release failed for {unit_id}", file=sys.stderr)
        return False
    print(f"[pnp] released {unit_id}: {reason}")
    return True


def step_status(unit_id: str) -> str | None:
    d = desk_get("/step", {"gap": unit_id})
    if d is None:
        return None
    return d.get("state")


# ---------------------------------------------------------------------------
# Collatz-hunter integration: match verified .lean files to units
# ---------------------------------------------------------------------------


def list_verified_lean() -> list[Path]:
    pv = ROOT / "proofs" / "verified"
    if not pv.exists():
        return []
    return sorted(pv.rglob("*.lean"))


def _norm_name(name: str) -> str:
    """Normalize a lemma name for matching: strip L_ prefix, lowercase, strip underscores."""
    n = name.lower()
    if n.startswith("l_"):
        n = n[2:]
    return n.replace("_", "")


def find_dag_node(lemma_name: str) -> dict | None:
    dag_path = ROOT / ".agent_state" / "checkpoints" / "dag_state.json"
    if not dag_path.exists():
        return None
    with open(dag_path) as f:
        dag = json.load(f)
    target = _norm_name(lemma_name)
    for v in dag.values():
        if v.get("status") != "VERIFIED":
            continue
        if _norm_name(v.get("lemma_name", "")) == target:
            return v
    return None


def match_unit_to_verified(unit_id: str, gap: dict) -> Path | None:
    """Find a verified .lean file matching this unit's lemma/module name."""
    module = gap.get("module", "")
    lemma_name = module.split(".")[-1] if module else ""
    target = _norm_name(lemma_name)

    for f in list_verified_lean():
        stem = f.stem
        base = stem.rsplit("_n_", 1)[0] if "_n_" in stem else stem
        if _norm_name(base) == target:
            node = find_dag_node(lemma_name) or find_dag_node(base)
            if node:
                return f
    return None


def prepare_submission(unit_id: str, lean_file: Path) -> Path:
    """
    Build a submission-ready .lean file in lean/PEqualNP/Outside/L_<unit>.lean.
    Replaces 'sorry' with the actual proof body from the verified file.
    No GitHub, no gh — local file only, with mtime preserved.
    """
    PNP_PREP_DIR.mkdir(parents=True, exist_ok=True)
    target = PNP_PREP_DIR / f"L_{unit_id}.lean"

    state = load_state(unit_id) or {}
    gap_path = STATE_DIR / f"{unit_id}.json"
    if gap_path.exists():
        with open(gap_path) as f:
            d = json.load(f)
    else:
        d = {}
    gap = d.get("gap", {})
    module = gap.get("module", f"PEqualNP.Outside.L_{unit_id}")
    statement = gap.get("statement", "")
    imports = gap.get("imports") or []

    content = lean_file.read_text(encoding="utf-8")
    proof_body = ""
    if "by" in content:
        parts = content.split("by", 1)
        if len(parts) == 2:
            proof_body = parts[1].strip()

    lines = ["import Mathlib"]
    for imp in imports:
        if imp != "Mathlib":
            lines.append(f"import {imp}")
    lines.append("")
    lines.append(f"theorem {module} : ({statement}) := by")
    if proof_body:
        lines.append(f"  {proof_body}")
    else:
        lines.append("  sorry")

    target.write_text("\n".join(lines) + "\n", encoding="utf-8")

    # Preserve the original file's mtime for correct timestamps
    try:
        orig_mtime = lean_file.stat().st_mtime
        os.utime(target, (orig_mtime, orig_mtime))
    except OSError:
        pass

    state["submission_file"] = str(target)
    state["submission_ready"] = True
    state["submission_prepared_at"] = time.time()
    save_state(unit_id, state)

    return target


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 1

    cmd = sys.argv[1]

    if cmd == "next":
        hard = "--hard" in sys.argv
        level = None
        kind = None
        for i, a in enumerate(sys.argv):
            if a == "--level" and i + 1 < len(sys.argv):
                level = sys.argv[i + 1]
            if a == "--kind" and i + 1 < len(sys.argv):
                kind = sys.argv[i + 1]
        next_unit(hard=hard, level=level, kind=kind)
        return 0

    if cmd == "beat":
        if len(sys.argv) < 3:
            print("usage: pnp_client.py beat <unit-id>", file=sys.stderr)
            return 1
        ok = beat_lease(sys.argv[2])
        return 0 if ok else 1

    if cmd == "release":
        if len(sys.argv) < 4:
            print("usage: pnp_client.py release <unit-id> <reason>", file=sys.stderr)
            return 1
        ok = release_unit(sys.argv[2], sys.argv[3],
                          sys.argv[4] if len(sys.argv) > 4 else None)
        return 0 if ok else 1

    if cmd == "status":
        if len(sys.argv) < 3:
            print("usage: pnp_client.py status <unit-id>", file=sys.stderr)
            return 1
        st = step_status(sys.argv[2])
        print(f"[pnp] {sys.argv[2]}: {st or 'unknown'}")
        return 0

    if cmd == "list-verified":
        for f in list_verified_lean():
            print(f)
        return 0

    if cmd == "match":
        if len(sys.argv) < 3:
            print("usage: pnp_client.py match <unit-id>", file=sys.stderr)
            return 1
        state = load_state(sys.argv[2])
        if not state:
            print(f"[pnp] no state for {sys.argv[2]}", file=sys.stderr)
            return 1
        gap = state.get("gap", {})
        m = match_unit_to_verified(sys.argv[2], gap)
        if m:
            print(f"[pnp] MATCH: {m}")
        else:
            print(f"[pnp] no verified match for {sys.argv[2]}")
        return 0

    if cmd == "prepare":
        if len(sys.argv) < 3:
            print("usage: pnp_client.py prepare <unit-id> [verified-lean-file]", file=sys.stderr)
            return 1
        unit_id = sys.argv[2]
        lean_file = Path(sys.argv[3]) if len(sys.argv) > 3 else None
        if not lean_file:
            state = load_state(unit_id) or {}
            gap = state.get("gap", {})
            lean_file = match_unit_to_verified(unit_id, gap)
        if not lean_file or not lean_file.exists():
            print(f"[pnp] no verified .lean file for {unit_id}", file=sys.stderr)
            return 1
        target = prepare_submission(unit_id, lean_file)
        print(f"[pnp] prepared: {target}")
        return 0

    if cmd == "stream":
        since = float(sys.argv[2]) if len(sys.argv) > 2 else time.time() - 3600
        files = [f for f in list_verified_lean()
                 if f.stat().st_mtime >= since]
        print(f"[pnp] {len(files)} verified .lean files since {since}")
        for f in files:
            print(f"  {f.relative_to(ROOT)}")
        return 0

    print(f"[pnp] unknown command: {cmd}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
