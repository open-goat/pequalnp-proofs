#!/usr/bin/env python3
"""
Submit a verified Lean 4 file as a pequalnp unit proof via gh/git.

Pushes the branch to our fork (taygeta444/pequalnp-proofs), then attempts
automatic PR creation on upstream (open-goat/pequalnp-proofs) via cross-fork
PR. If token lacks upstream write (fine-grained github_pat_ tokens fail),
logs the manual compare URL as a silent fallback and keeps polling.

Requires: gh auth login (run ONCE with your GitHub account)
Environment:
  PNP_HANDLE=taygeta444
  PNP_UPSTREAM=open-goat/pequalnp-proofs
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  PNP_HANDLE=taygeta444 python3 scripts/pnp_submit.py <unit-id> [verified-lean-file]
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

# Use classic PAT from GH_TAYGETA_TOKEN as GH_TOKEN fallback so gh uses it
if not os.environ.get("GH_TOKEN") and os.environ.get("GH_TAYGETA_TOKEN"):
    os.environ["GH_TOKEN"] = os.environ["GH_TAYGETA_TOKEN"]

# Ensure gh and git are on PATH
os.environ["PATH"] = os.path.expanduser("~/.local/bin") + ":" + os.environ.get("PATH", "")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, STATE_DIR, PNP_PREP_DIR,
    load_state, save_state, list_verified_lean, match_unit_to_verified, prepare_submission,
)

PNP_UPSTREAM = os.environ.get("PNP_UPSTREAM", "open-goat/pequalnp-proofs")
PNP_FORK = f"{PNP_HANDLE}/pequalnp-proofs"


def gh(args: list[str], check: bool = True) -> subprocess.CompletedProcess:
    """Run a gh command with PATH including ~/.local/bin."""
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
    return subprocess.run(["gh"] + args, capture_output=True, text=True, check=check, env=env)


def git(args: list[str], check: bool = True) -> subprocess.CompletedProcess:
    """Run a git command with PATH including ~/.local/bin."""
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
    return subprocess.run(["git"] + args, capture_output=True, text=True, check=check, env=env, cwd=ROOT)


def gh_authenticated() -> bool:
    r = gh(["auth", "status"], check=False)
    return r.returncode == 0


def check_token_prefix() -> None:
    """Warn once if the active token is fine-grained (github_pat_...) which
    cannot open cross-fork PRs against public upstream repos. A classic PAT
    (ghp_... with public_repo scope) is required for fully automated PR
    creation. Non-fatal — the pipeline continues and prints a manual URL."""
    try:
        r = gh(["api", "user", "--jq", ".login"], check=False)
        if r.returncode != 0:
            return
    except Exception:
        return

    hosts_file = Path(os.path.expanduser("~/.config/gh/hosts.yml"))
    if hosts_file.exists():
        content = hosts_file.read_text()
        m = re.search(r'oauth_token:\s*(\S+)', content)
        if m:
            token = m.group(1)
            if token.startswith("github_pat_"):
                print("[pnp-submit] NOTE: active token is fine-grained (github_pat_...).",
                      file=sys.stderr)
                print("[pnp-submit]       Cross-fork PR creation against upstream may fail.",
                      file=sys.stderr)
                print("[pnp-submit]       Use a classic PAT (ghp_... with public_repo scope) for",
                      file=sys.stderr)
                print("[pnp-submit]       fully automated PR creation. Manual compare URL logged as fallback.",
                      file=sys.stderr)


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


def extract_lean_description(lean_file: Path) -> str:
    """Extract a short description from the Lean file (theorem statement or first comment)."""
    try:
        content = lean_file.read_text(encoding="utf-8")
        lines = content.splitlines()

        # Look for the main theorem/lemma statement
        for i, line in enumerate(lines):
            stripped = line.strip()
            # Skip imports and blank lines
            if stripped.startswith("import") or not stripped:
                continue
            # Found first non-import line - likely the theorem statement
            if stripped.startswith("theorem") or stripped.startswith("lemma") or stripped.startswith("def"):
                # Return the statement up to ":=" or end of line
                if ":=" in stripped:
                    return stripped.split(":=")[0].strip() + " ..."
                return stripped
            # If it's a comment, skip
            if stripped.startswith("--") or stripped.startswith("/-"):
                continue
            # Otherwise return first meaningful line
            return stripped[:120] + ("..." if len(stripped) > 120 else "")
        return "Verified Lean 4 proof"
    except Exception:
        return "Verified Lean 4 proof"


def submit_pr(unit_id: str, lean_file: Path) -> bool:
    """Create branch, commit, open PR via gh/git.

    Pushes to fork, attempts PR creation on upstream. Never halts on
    PR-creation failure — manual compare URL logged as silent fallback.
    """
    if not gh_authenticated():
        print("[pnp-submit] ERROR: not authenticated with gh.", file=sys.stderr)
        print("  Run once: gh auth login  (use your GitHub account)", file=sys.stderr)
        return False

    check_token_prefix()

    fork = get_fork()
    if not fork:
        print("[pnp-submit] ERROR: could not detect your fork.", file=sys.stderr)
        return False

    # Prepare submission file
    target = prepare_submission(unit_id, lean_file)
    rel_path = target.relative_to(ROOT)

    # Stash any uncommitted changes before switching branches
    git(["stash"], check=False)

    # Fetch upstream to ensure we have the latest main
    git(["fetch", "upstream"], check=False)

    # Create branch using git - start from upstream/main for clean PR
    branch = f"pnp/{unit_id}"
    git(["checkout", "upstream/main", "-b", branch], check=False)

    # Add and commit using git
    git(["add", str(rel_path)])
    state = load_state(unit_id) or {}
    lease_id = (state.get("lease") or {}).get("id", "unknown")
    commit_msg = f"{unit_id}\n\nLease: {lease_id}\n\nProven by collatz-hunter autonomous Lean 4 orchestrator.\nHandle: @{PNP_HANDLE}"
    r = git(["commit", "-m", commit_msg], check=False)
    if r.returncode != 0:
        print(f"[pnp-submit] WARNING: commit may have no changes: {r.stderr}", file=sys.stderr)

    # Push to fork using git (force to handle existing remote branches)
    r = git(["push", "origin", branch, "--force-with-lease"], check=False)
    if r.returncode != 0:
        r = git(["push", "origin", branch, "--force"], check=False)
        if r.returncode != 0:
            git(["push", "origin", "--delete", branch], check=False)
            r = git(["push", "origin", branch], check=False)
            if r.returncode != 0:
                print(f"[pnp-submit] ERROR: push failed: {r.stderr}", file=sys.stderr)
                return False

    # Extract description from the lean file
    description = extract_lean_description(lean_file)

    # Create PR via gh on upstream (fork -> upstream).
    # head = fork:branch, base = main (upstream default branch).
    title = f"[pnp] {unit_id}"
    body = f"""Unit: {unit_id}
Lease: {lease_id}
Proven by: collatz-hunter autonomous Lean 4 orchestrator
Handle: @{PNP_HANDLE}

**Description:** {description}

Verified Lean 4 proof of the posted statement. No sorry, no new axioms (only propext, Classical.choice, Quot.sound allowed).

---
*Submitted via collatz-hunter pnp stream agent (automated)*"""
    r = gh(["pr", "create", "--repo", PNP_UPSTREAM, "--title", title, "--body", body,
            "--head", f"{fork}:{branch}"], check=False)
    if r.returncode != 0:
        if "already exists" in r.stderr.lower():
            print(f"[pnp-submit] PR already exists for {unit_id}")
        else:
            # Silent fallback: log manual compare URL, do NOT halt polling
            manual_url = f"https://github.com/{PNP_UPSTREAM}/compare/main...{fork}:{branch}?expand=1"
            print(f"[pnp-submit] PR auto-create skipped (token may lack upstream write):",
                  file=sys.stderr)
            print(f"[pnp-submit]   Manual URL: {manual_url}", file=sys.stderr)
    else:
        pr_url = r.stdout.strip()
        print(f"[pnp-submit] PR opened: {pr_url}")

    # Release the unit
    from pnp_client import release_unit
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

    ok = submit_pr(unit_id, lean_file)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())