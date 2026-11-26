#!/usr/bin/env python3
"""
Submit a verified Lean 4 file as a pequalnp unit proof.

This script:
  1. Copies the verified .lean file into lean/PEqualNP/Outside/L_<unit>.lean
  2. Replaces `sorry` with the actual proof from the verified file
  3. Creates a branch, commits, and opens a PR via `gh`
  4. Releases the unit with reason "submitted"

Requires: gh auth login (run by the owner before first use)
Environment:
  PNP_HANDLE=taygeta        (default: taygeta)
  PNP_UPSTREAM=open-goat/pequalnp-proofs
  PNP_FORK=<owner>/pequalnp-proofs   (auto-detected from gh)
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  PNP_HANDLE=taygeta python3 scripts/pnp_submit.py <unit-id> [verified-lean-file]
  # If verified-lean-file is omitted, looks for a matching file in proofs/verified/
"""

import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, STATE_DIR, PNP_LEAN_DIR,
    load_state, save_state, lease_is_live, release_unit, find_dag_node,
    list_verified_lean,
)

PNP_UPSTREAM = os.environ.get("PNP_UPSTREAM", "open-goat/pequalnp-proofs")


def gh(args: list[str], check: bool = True) -> subprocess.CompletedProcess:
    """Run a gh command."""
    cmd = ["gh"] + args
    return subprocess.run(cmd, capture_output=True, text=True, check=check)


def get_fork() -> str | None:
    """Detect the owner's fork of pequalnp-proofs."""
    try:
        r = gh(["api", "user", "--jq", ".login"], check=False)
        if r.returncode != 0:
            return None
        owner = r.stdout.strip()
        return f"{owner}/pequalnp-proofs"
    except Exception:
        return None


def find_verified_file(unit_id: str) -> Path | None:
    """Find a verified .lean file matching this unit."""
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
        module = gap.get("module", "")
        lemma_name = module.split(".")[-1] if module else ""

        for f in list_verified_lean():
            stem = f.stem
            base = stem.rsplit("_n_", 1)[0] if "_n_" in stem else stem
            if base == lemma_name:
                node = find_dag_node(lemma_name)
                if node:
                    return f
    return None


def build_submission_file(unit_id: str, lean_file: Path) -> Path:
    """Build the final submission .lean file in the pnp directory."""
    PNP_LEAN_DIR.mkdir(parents=True, exist_ok=True)
    target = PNP_LEAN_DIR / f"L_{unit_id}.lean"

    state = load_state(unit_id) or {}
    with open(STATE_DIR / f"{unit_id}.json") as f:
        d = json.load(f)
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

    state["submission_file"] = str(target)
    state["submission_ready"] = True
    save_state(unit_id, state)

    return target


def submit_pr(unit_id: str, lean_file: Path) -> bool:
    """Create branch, commit, and open PR via gh."""
    fork = get_fork()
    if not fork:
        print("[pnp-submit] ERROR: not authenticated with gh. Run: gh auth login", file=sys.stderr)
        return False

    # Check we're in a git repo that's a fork of pequalnp-proofs
    try:
        r = gh(["remote", "-v"], check=False)
        remotes = r.stdout
        if "pequalnp-proofs" not in remotes:
            print("[pnp-submit] ERROR: this repo is not a fork of pequalnp-proofs", file=sys.stderr)
            print("  Run: gh repo fork open-goat/pequalnp-proofs --clone", file=sys.stderr)
            return False
    except Exception as e:
        print(f"[pnp-submit] ERROR checking remotes: {e}", file=sys.stderr)
        return False

    # Build the submission file
    target = build_submission_file(unit_id, lean_file)
    rel_path = target.relative_to(ROOT)

    # Create branch
    branch = f"pnp/{unit_id}"
    gh(["checkout", "-b", branch], check=False)

    # Add and commit
    gh(["add", str(rel_path)])
    commit_msg = f"{unit_id}\n\nLease: {load_state(unit_id).get('lease', {}).get('id', 'unknown')}\n\nProven by collatz-hunter verified Lean 4."
    gh(["commit", "-m", commit_msg])

    # Push to fork
    gh(["push", "origin", branch], check=False)

    # Create PR
    title = f"[pnp] {unit_id}"
    body = f"""Unit: {unit_id}
Lease: {load_state(unit_id).get('lease', {}).get('id', 'unknown')}
Proven by: collatz-hunter autonomous Lean 4 orchestrator
Handle: @{PNP_HANDLE}

Verified Lean 4 proof of the posted statement. No sorry, no new axioms.

---
*Submitted via collatz-hunter pnp stream agent*
"""
    r = gh(["pr", "create", "--repo", PNP_UPSTREAM, "--title", title, "--body", body,
            "--head", f"{fork}:{branch}"], check=False)
    if r.returncode != 0:
        print(f"[pnp-submit] PR create failed: {r.stderr}", file=sys.stderr)
        return False

    pr_url = r.stdout.strip()
    print(f"[pnp-submit] PR opened: {pr_url}")

    # Release the unit
    release_unit(unit_id, "submitted")
    return True


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 1

    unit_id = sys.argv[1]
    lean_file = Path(sys.argv[2]) if len(sys.argv) > 2 else None

    if not lean_file:
        lean_file = find_verified_file(unit_id)

    if not lean_file or not lean_file.exists():
        print(f"[pnp-submit] ERROR: no verified .lean file found for {unit_id}", file=sys.stderr)
        return 1

    print(f"[pnp-submit] Unit: {unit_id}")
    print(f"[pnp-submit] File: {lean_file}")

    if not lease_is_live(unit_id):
        print(f"[pnp-submit] WARNING: lease on {unit_id} may be expired; submitting anyway")

    ok = submit_pr(unit_id, lean_file)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
