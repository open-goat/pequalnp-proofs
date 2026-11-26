#!/usr/bin/env python3
"""
Report prepared submission-ready files for pequalnp — NO GitHub required.

Lists all units that have been prepared (matching verified .lean files found)
and gives manual submission instructions. No `gh`, no PRs, no GitHub account.

Environment:
  PNP_HANDLE=taygeta
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  PNP_HANDLE=taygeta444 python3 scripts/pnp_submit.py [unit-id]
  # With no unit-id: list all prepared files
"""

import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, STATE_DIR, PNP_PREP_DIR,
    load_state, list_verified_lean, match_unit_to_verified,
)


def find_verified_file(unit_id: str) -> Path | None:
    state = load_state(unit_id)
    if state and state.get("submission_file"):
        p = Path(state["submission_file"])
        if p.exists():
            return p
    gap_path = STATE_DIR / f"{unit_id}.json"
    if gap_path.exists():
        with open(gap_path) as f:
            d = json.load(f)
        gap = d.get("gap", {})
        return match_unit_to_verified(unit_id, gap)
    return None


def list_prepared() -> None:
    """List all prepared submission files."""
    prepared = []
    for state_file in STATE_DIR.glob("*.json"):
        try:
            with open(state_file) as f:
                d = json.load(f)
        except (json.JSONDecodeError, OSError):
            continue
        if d.get("submission_ready"):
            unit_id = d.get("gap", {}).get("id", state_file.stem)
            sub_file = d.get("submission_file", "")
            lease = d.get("lease", {})
            prepared.append((unit_id, sub_file, lease.get("id", "?"), lease.get("expires_at", "?")))

    if not prepared:
        print("[pnp-submit] No prepared submission files yet.")
        print("  Run: pnp_client.py next  (to take a unit and try to match)")
        return

    print(f"[pnp-submit] {len(prepared)} prepared submission file(s):")
    print()
    for unit_id, sub_file, lease_id, expires in prepared:
        exists = Path(sub_file).exists() if sub_file else False
        status = "OK" if exists else "MISSING"
        print(f"  [{status}] {unit_id}")
        print(f"         file: {sub_file}")
        print(f"         lease: {lease_id} (expires {expires})")
        print()


def show_manual_instructions(unit_id: str) -> None:
    """Show manual submission instructions for a specific unit."""
    state = load_state(unit_id)
    if not state:
        print(f"[pnp-submit] No state for unit {unit_id}", file=sys.stderr)
        return

    gap = state.get("gap", {})
    sub_file = state.get("submission_file", "")
    lease = state.get("lease", {})

    print(f"=== Manual submission for unit {unit_id} ===")
    print()
    print(f"Title: {gap.get('title', '')}")
    print(f"Statement: {gap.get('statement', '')}")
    print(f"File: {sub_file}")
    print(f"Lease: {lease.get('id', '?')}")
    print()
    print("To submit:")
    print(f"  1. Open a PR in open-goat/pequalnp-proofs")
    print(f"  2. Add this file at: lean/PEqualNP/Outside/L_{unit_id}.lean")
    print(f"  3. PR title: {unit_id}")
    print(f"  4. PR body: include 'Lease: {lease.get('id', '?')}'")
    print()
    print("Or keep the file locally — nothing is sent unless you send it.")


def main() -> int:
    if len(sys.argv) > 1:
        unit_id = sys.argv[1]
        show_manual_instructions(unit_id)
    else:
        list_prepared()
    return 0


if __name__ == "__main__":
    sys.exit(main())
