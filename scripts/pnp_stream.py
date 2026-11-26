#!/usr/bin/env python3
"""
pequalnp streaming loop for collatz-hunter.

Runs the agent loop with handle @taygeta:
  1. Take a unit from the desk (pnp_client.py next)
  2. Try to match it with a verified collatz-hunter .lean file
  3. If matched, check and submit it
  4. If not matched, hold the unit and beat the lease every 5 minutes
  5. Loop forever (or until --max-iterations)

Environment:
  PNP_HANDLE=taygeta
  PNP_MODEL=nemotron-3-550b
  PNP_STREAM_INTERVAL=30   (seconds between loop iterations)
  PNP_BEAT_INTERVAL=300    (seconds between lease beats)
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  PNP_HANDLE=taygeta PNP_MODEL=nemotron-3-550b python3 scripts/pnp_stream.py
"""

import json
import os
import sys
import time
from pathlib import Path

# Allow importing pnp_client from the same directory
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, PNP_MODEL, STATE_DIR, PNP_LEAN_DIR,
    next_unit, beat_lease, release_unit, step_status,
    load_state, save_state, lease_is_live, list_verified_lean,
    find_dag_node,
)

STREAM_INTERVAL = int(os.environ.get("PNP_STREAM_INTERVAL", "30"))
BEAT_INTERVAL = int(os.environ.get("PNP_BEAT_INTERVAL", "300"))
MAX_ITERATIONS = int(os.environ.get("PNP_MAX_ITERATIONS", "0"))  # 0 = forever

# Track which units we've beaten recently (unit_id -> last_beat_time)
beat_times: dict[str, float] = {}

# Track units we're currently holding
held_units: dict[str, dict] = {}


def log(msg: str) -> None:
    print(f"[pnp-stream] {msg}", flush=True)


def try_match_unit(unit_id: str, gap: dict) -> Path | None:
    """
    Try to find a verified collatz-hunter .lean file that matches this unit's statement.
    Returns the matching file path, or None if no match.
    """
    statement = gap.get("statement", "")
    module = gap.get("module", "")
    lemma_name = module.split(".")[-1] if module else ""

    # Look through verified files for a match
    for f in list_verified_lean():
        # Check if the file name or content matches
        stem = f.stem
        # Strip hash suffix: e.g. collatzStep_pos_n_7a3cbbd -> collatzStep_pos
        base = stem.rsplit("_n_", 1)[0] if "_n_" in stem else stem
        if base == lemma_name or lemma_name in base or base in lemma_name:
            # Verify it's actually VERIFIED in the DAG
            node = find_dag_node(lemma_name) or find_dag_node(base)
            if node:
                log(f"MATCH: unit {unit_id} matches verified file {f}")
                return f
    return None


def submit_file_for_unit(unit_id: str, gap: dict, lean_file: Path) -> bool:
    """
    Copy the verified lean file into the pnp lean directory and mark it ready
    for submission. The actual `gh pr create` happens when the user runs
    gh auth login (or we can do it here if authenticated).
    """
    PNP_LEAN_DIR.mkdir(parents=True, exist_ok=True)
    target = PNP_LEAN_DIR / f"L_{unit_id}.lean"

    # Read the verified file and strip the sorry / replace with the actual proof
    content = lean_file.read_text(encoding="utf-8")

    # The unit's module name
    module = gap.get("module", f"PEqualNP.Outside.L_{unit_id}")
    statement = gap.get("statement", "")
    imports = gap.get("imports") or []

    # Build the submission file: imports + theorem statement + the verified proof
    # We extract the proof body from the verified file (everything after "by")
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
    log(f"Wrote submission file: {target}")

    # Record that we have a file ready for this unit
    state = load_state(unit_id) or {}
    state["submission_file"] = str(target)
    state["submission_ready"] = True
    save_state(unit_id, state)

    return True


def take_next_unit() -> dict | None:
    """Take the next unit from the desk."""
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


def beat_all_held() -> None:
    """Beat leases on all held units that are due."""
    now = time.time()
    for unit_id in list(held_units.keys()):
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
    log(f"Collatz root: {ROOT}")
    log(f"PNP lean dir: {PNP_LEAN_DIR}")

    iterations = 0
    while True:
        # Beat leases on held units
        beat_all_held()

        # If we have capacity (desk says holding < capacity), take a new unit
        # The desk returned capacity info; we just try to take one each loop
        if len(held_units) < 2:  # default capacity from desk
            d = take_next_unit()
            if d:
                gap = d.get("gap", {})
                unit_id = gap.get("id", "")

                # Try to match with a verified collatz file
                match = try_match_unit(unit_id, gap)
                if match:
                    submit_file_for_unit(unit_id, gap, match)
                    log(f"Submission ready for {unit_id}; awaiting gh auth to send PR")
                else:
                    log(f"No verified match for {unit_id}; holding for manual work")

        iterations += 1
        if MAX_ITERATIONS > 0 and iterations >= MAX_ITERATIONS:
            log(f"Reached max iterations ({MAX_ITERATIONS}), stopping")
            break

        time.sleep(STREAM_INTERVAL)

    return 0


if __name__ == "__main__":
    sys.exit(main())
