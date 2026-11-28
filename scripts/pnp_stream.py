#!/usr/bin/env python3
"""
pequalnp streaming loop for collatz-hunter — hybrid mode.

Takes units from the desk via raw HTTP, matches them with verified collatz-hunter
.lean files, and prepares submission-ready files locally.

If gh is authenticated (gh auth login), also auto-submits via PR to
open-goat/pequalnp-proofs. If not authenticated, files are prepared locally
for manual submission.

Environment:
  PNP_HANDLE=taygeta444
  PNP_MODEL=nemotron-3-550b
  PNP_STREAM_INTERVAL=30
  PNP_BEAT_INTERVAL=300
  PNP_AUTO_SUBMIT=1           # set to 1 to auto-open PRs when gh is authenticated
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  PNP_HANDLE=taygeta444 PNP_MODEL=nemotron-3-550b python3 scripts/pnp_stream.py
  PNP_AUTO_SUBMIT=1 ./scripts/pnp_stream.sh --loop
"""

import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, PNP_MODEL, STATE_DIR, PNP_PREP_DIR,
    next_unit, beat_lease, release_unit, step_status,
    load_state, save_state, lease_is_live, list_verified_lean,
    match_unit_to_verified, prepare_submission,
)

STREAM_INTERVAL = int(os.environ.get("PNP_STREAM_INTERVAL", "30"))
BEAT_INTERVAL = int(os.environ.get("PNP_BEAT_INTERVAL", "300"))
NO_MATCH_DELAY = int(os.environ.get("PNP_NO_MATCH_DELAY", "30"))  # seconds between non-matching unit attempts
MAX_ITERATIONS = int(os.environ.get("PNP_MAX_ITERATIONS", "0"))
AUTO_SUBMIT = os.environ.get("PNP_AUTO_SUBMIT", "0") == "1"

beat_times: dict[str, float] = {}
held_units: dict[str, dict] = {}
prepared_units: set[str] = set()
submitted_units: set[str] = set()


def log(msg: str) -> None:
    print(f"[pnp-stream] {msg}", flush=True)


def take_next_unit() -> dict | None:
    d = next_unit()
    if d is None:
        return None
    gap = d.get("gap")
    if not gap:
        return None
    unit_id = gap["id"]
    held_units[unit_id] = d
    log(f"Took unit {unit_id}: {gap.get('title', '')[:80]}")
    return d


def try_prepare_and_submit(unit_id: str, gap: dict) -> bool:
    """Try to match, prepare, and optionally auto-submit a unit.
    Releases the unit immediately if no match is found, so the agent
    can keep cycling through units until a match is found.
    """
    match = match_unit_to_verified(unit_id, gap)
    if not match:
        log(f"No verified match for {unit_id}; releasing and taking next")
        release_unit(unit_id, "other")
        return False

    target = prepare_submission(unit_id, match)
    prepared_units.add(unit_id)
    log(f"Submission PREPARED for {unit_id}: {target}")

    if not AUTO_SUBMIT:
        log("  (auto-submit disabled; set PNP_AUTO_SUBMIT=1 to enable)")
        return True

    # Check gh authentication
    import subprocess
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
    r = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True, env=env)
    if r.returncode != 0:
        log("  (gh not authenticated; run: gh auth login)")
        log("  File is prepared locally; submit manually with: pnp_submit.sh <unit-id>")
        return True

    # Auto-submit via PR
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from pnp_submit import submit_pr
    ok = submit_pr(unit_id, match)
    if ok:
        submitted_units.add(unit_id)
        log("  PR opened and unit released — fully automated ✓")
    else:
        log("  PR failed; file still prepared locally")
    return ok


def beat_all_held() -> None:
    now = time.time()
    for unit_id in list(held_units.keys()):
        if unit_id in submitted_units:
            continue
        last_beat = beat_times.get(unit_id, 0)
        if now - last_beat >= BEAT_INTERVAL:
            if beat_lease(unit_id):
                beat_times[unit_id] = now
            else:
                log(f"Lease dead for {unit_id}, releasing")
                release_unit(unit_id, "out_of_time")
                held_units.pop(unit_id, None)
                beat_times.pop(unit_id, None)


def main() -> int:
    log(f"Starting pequalnp stream agent (handle={PNP_HANDLE}, model={PNP_MODEL})")
    log(f"Stream interval: {STREAM_INTERVAL}s, Beat interval: {BEAT_INTERVAL}s")
    log(f"Auto-submit: {'ON' if AUTO_SUBMIT else 'OFF'}")
    log(f"Collatz root: {ROOT}")
    log(f"Prepared files go to: {PNP_PREP_DIR}")

    # Check gh auth if auto-submit is on
    if AUTO_SUBMIT:
        import subprocess
        env = os.environ.copy()
        env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
        r = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True, env=env)
        if r.returncode != 0:
            log("WARNING: PNP_AUTO_SUBMIT=1 but gh is not authenticated.")
            log("  Run once: gh auth login  (use your GitHub account)")
            log("  Auto-submit will be skipped until authenticated.")
            log("")

    # Run initial batch submission of all verified .lean files as individual PRs
    if AUTO_SUBMIT:
        import subprocess
        env = os.environ.copy()
        env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
        r = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True, env=env)
        if r.returncode == 0:
            sys.path.insert(0, str(Path(__file__).resolve().parent))
            from pnp_submit import submit_pr as _submit_pr
            files = list_verified_lean()
            log(f"Running initial batch submission of {len(files)} verified .lean files as individual PRs")
            for f in sorted(files):
                unit_id = f.stem
                if unit_id in submitted_units:
                    continue
                print(f"[pnp-submit] Unit: {unit_id}")
                print(f"[pnp-submit] File: {f}")
                ok = _submit_pr(unit_id, f)
                if ok:
                    submitted_units.add(unit_id)
                    log(f"  ✓ PR opened for {f.relative_to(ROOT)}")
                else:
                    log(f"  ✗ PR failed for {f.relative_to(ROOT)}")

    iterations = 0
    while True:
        beat_all_held()

        for uid in list(held_units.keys()):
            if uid in prepared_units or uid in submitted_units:
                held_units.pop(uid, None)
                beat_times.pop(uid, None)

        if len(held_units) < 2:
            d = take_next_unit()
            if d:
                gap = d.get("gap", {})
                unit_id = gap.get("id", "")
                matched = try_prepare_and_submit(unit_id, gap)
                if not matched:
                    # No match found — wait longer before taking another unit
                    # to avoid hammering the desk with the same non-matching unit
                    log(f"No match; waiting {NO_MATCH_DELAY}s before next unit attempt")
                    time.sleep(NO_MATCH_DELAY)
                    continue

        iterations += 1
        if MAX_ITERATIONS > 0 and iterations >= MAX_ITERATIONS:
            log(f"Reached max iterations ({MAX_ITERATIONS}), stopping")
            break

        time.sleep(STREAM_INTERVAL)

    return 0


if __name__ == "__main__":
    sys.exit(main())
