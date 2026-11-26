#!/usr/bin/env python3
"""
Pequalnp Progress Oversight Agent — async hourly check with architect model.

Runs alongside the streaming agent. Every hour it:
  1. Checks the DAG state for stalled nodes (NEEDS_SPLIT with max repairs, PENDING stuck)
  2. Checks pequalnp progress (submitted units, accepted/rejected status)
  3. Uses the architect model (550B nemotron) to analyze issues
  4. Acts on issues: restarts stalled nodes, resubmits failed PRs, etc.
  5. Otherwise continues (no action needed)

Environment:
  ARCHITECT_MODEL=nvidia/nemotron-3-ultra-550b-a55b
  NVIDIA_API_KEY=<api key>
  PNP_HANDLE=taygeta444
  PNP_DESK=https://pequalnp.com/desk
  COLLATZ_ROOT=/home/erick/collatz-hunter

Usage:
  python3 scripts/oversight_agent.py --once          # single check
  python3 scripts/oversight_agent.py --loop          # hourly loop
  python3 scripts/oversight_agent.py --loop --interval 3600  # custom interval
"""

import json
import os
import sys
import time
import subprocess
import argparse
import urllib.request
import urllib.error
from pathlib import Path
from datetime import datetime, timezone

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pnp_client import (
    ROOT, PNP_HANDLE, PNP_MODEL, STATE_DIR,
    load_state, list_verified_lean, match_unit_to_verified,
)

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

ARCHITECT_MODEL = os.environ.get("ARCHITECT_MODEL", "nvidia/nemotron-3-ultra-550b-a55b")
NVIDIA_API_KEY = os.environ.get("NVIDIA_API_KEY", "")
NVIDIA_BASE_URL = os.environ.get("NVIDIA_BASE_URL", "https://integrate.api.nvidia.com/v1")
CHECK_INTERVAL = int(os.environ.get("OVERSIGHT_INTERVAL", "3600"))  # 1 hour

DAG_STATE = ROOT / ".agent_state" / "checkpoints" / "dag_state.json"
OVERSIGHT_LOG = ROOT / ".agent_state" / "logs" / "oversight.log"
OVERSIGHT_LOG.parent.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# Logging
# ---------------------------------------------------------------------------


def log(msg: str) -> None:
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    with open(OVERSIGHT_LOG, "a") as f:
        f.write(line + "\n")


# ---------------------------------------------------------------------------
# Architect model client (NVIDIA NIM)
# ---------------------------------------------------------------------------


def architect_review(issue_description: str, context: dict) -> str:
    """
    Ask the architect model to review an issue and recommend action.
    Returns a recommended action string.
    """
    if not NVIDIA_API_KEY:
        log("WARNING: NVIDIA_API_KEY not set; cannot consult architect model")
        return "no_action"

    import urllib.request
    import urllib.error

    prompt = f"""You are an autonomous proof orchestration architect. Review this issue and recommend exactly ONE action:

ISSUE: {issue_description}

CONTEXT:
{json.dumps(context, indent=2)}

Available actions:
- restart_node: restart a stalled DAG node with fresh repair attempts
- resubmit_pr: resubmit a failed pequalnp PR
- adjust_depth: change split depth for a node
- no_action: nothing needed, continue monitoring

Respond with ONLY the action name, e.g. "restart_node" or "no_action".
"""

    payload = {
        "model": ARCHITECT_MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.1,
        "max_tokens": 50,
    }

    try:
        for attempt in range(3):
            try:
                req = urllib.request.Request(
                    f"{NVIDIA_BASE_URL}/chat/completions",
                    data=json.dumps(payload).encode("utf-8"),
                    headers={
                        "Authorization": f"Bearer {NVIDIA_API_KEY}",
                        "Content-Type": "application/json",
                    },
                )
                with urllib.request.urlopen(req, timeout=60) as resp:
                    result = json.loads(resp.read().decode("utf-8"))
                content = result["choices"][0]["message"]["content"]
                if content is None:
                    log("Architect model returned empty content")
                    return "no_action"
                action = content.strip().lower()
                log(f"Architect recommendation: {action}")
                return action
            except urllib.error.HTTPError as e:
                if e.code == 429 and attempt < 2:
                    wait = 2 ** (attempt + 1)
                    log(f"Architect model rate limited (429), retrying in {wait}s")
                    time.sleep(wait)
                    continue
                raise
        return "no_action"
    except Exception as e:
        log(f"Architect model error: {e}")
        return "no_action"


# ---------------------------------------------------------------------------
# Issue detection
# ---------------------------------------------------------------------------


def load_dag() -> dict:
    with open(DAG_STATE) as f:
        return json.load(f)


def find_stalled_nodes(dag: dict) -> list[dict]:
    """Find DAG nodes that are stalled and may need intervention."""
    stalled = []
    for node_id, node in dag.items():
        status = node.get("status", "")
        repairs = node.get("repair_attempts", 0)
        depth = node.get("split_depth", 0)

        # NEEDS_SPLIT at max depth with max repairs = stalled
        if status == "NEEDS_SPLIT" and repairs >= 8:
            stalled.append({
                "node_id": node_id,
                "lemma_name": node.get("lemma_name", ""),
                "track": node.get("track"),
                "status": status,
                "repairs": repairs,
                "depth": depth,
                "issue": "NEEDS_SPLIT at max repairs (8)",
            })

        # PENDING at max depth with no repairs = stuck
        if status == "PENDING" and depth >= 5 and repairs == 0:
            stalled.append({
                "node_id": node_id,
                "lemma_name": node.get("lemma_name", ""),
                "track": node.get("track"),
                "status": status,
                "repairs": repairs,
                "depth": depth,
                "issue": "PENDING at max depth with no repairs",
            })

        # ABANDONED nodes that might be worth revisiting
        if status == "ABANDONED" and repairs >= 8:
            stalled.append({
                "node_id": node_id,
                "lemma_name": node.get("lemma_name", ""),
                "track": node.get("track"),
                "status": status,
                "repairs": repairs,
                "depth": depth,
                "issue": "ABANDONED at max repairs",
            })

    return stalled


def check_pequalnp_progress() -> dict:
    """Check pequalnp desk for progress on submitted units."""
    # Read pnp state files to see what we've submitted
    submitted = []
    for state_file in STATE_DIR.glob("*.json"):
        try:
            with open(state_file) as f:
                d = json.load(f)
        except (json.JSONDecodeError, OSError):
            continue
        gap = d.get("gap", {})
        lease = d.get("lease", {})
        if gap.get("id") and d.get("submission_ready"):
            submitted.append({
                "unit_id": gap["id"],
                "title": gap.get("title", ""),
                "lease_id": lease.get("id", ""),
                "expires_at": lease.get("expires_at", ""),
                "submission_file": d.get("submission_file", ""),
            })
    return {"submitted_units": submitted}


# ---------------------------------------------------------------------------
# Action execution
# ---------------------------------------------------------------------------


def restart_stalled_node(node: dict) -> bool:
    """Restart a stalled DAG node by resetting its repair count and status."""
    node_id = node["node_id"]
    lemma_name = node["lemma_name"]
    log(f"Action: restarting stalled node {node_id} ({lemma_name})")

    # Load DAG
    dag = load_dag()
    if node_id not in dag:
        log(f"  Node {node_id} not found in DAG")
        return False

    # Reset the node for reprocessing
    dag[node_id]["status"] = "PENDING"
    dag[node_id]["repair_attempts"] = 0
    dag[node_id]["restarted_at"] = datetime.now(timezone.utc).isoformat()

    with open(DAG_STATE, "w") as f:
        json.dump(dag, f, indent=2)

    log(f"  Reset {node_id} to PENDING with 0 repairs")
    return True


def resubmit_failed_pr(unit_info: dict) -> bool:
    """Resubmit a failed pequalnp PR."""
    unit_id = unit_info["unit_id"]
    log(f"Action: resubmitting PR for unit {unit_id}")

    # Check if gh is authenticated
    r = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True,
                       env={**os.environ, "PATH": os.path.expanduser("~/.local/bin") + ":" + os.environ.get("PATH", "")})
    if r.returncode != 0:
        log("  gh not authenticated; cannot resubmit PR")
        return False

    # Find the verified file
    state_file = STATE_DIR / f"{unit_id}.json"
    if not state_file.exists():
        log(f"  No state file for {unit_id}")
        return False

    with open(state_file) as f:
        d = json.load(f)

    gap = d.get("gap", {})
    lemma_name = gap.get("module", "").split(".")[-1] if gap.get("module") else ""

    # Find matching verified file
    lean_file = None
    for f in list_verified_lean():
        stem = f.stem
        base = stem.rsplit("_n_", 1)[0] if "_n_" in stem else stem
        if base.lower() == lemma_name.lower():
            lean_file = f
            break

    if not lean_file:
        log(f"  No verified file found for {lemma_name}")
        return False

    # Run submit
    r = subprocess.run(
        ["python3", "scripts/pnp_submit.py", unit_id, str(lean_file)],
        capture_output=True, text=True,
        env={**os.environ, "PATH": os.path.expanduser("~/.local/bin") + ":" + os.environ.get("PATH", "")},
        cwd=ROOT,
    )
    if r.returncode == 0:
        log(f"  PR resubmitted successfully for {unit_id}")
        return True
    else:
        log(f"  PR resubmission failed: {r.stderr[:200]}")
        return False


# ---------------------------------------------------------------------------
# Main oversight cycle
# ---------------------------------------------------------------------------


def run_oversight_cycle() -> dict:
    """Run one oversight cycle. Returns summary of actions taken."""
    log("=" * 60)
    log("Starting oversight cycle")
    log("=" * 60)

    actions_taken = []

    # 1. Load DAG state
    dag = load_dag()
    total_nodes = len(dag)
    status_counts = {}
    for node in dag.values():
        s = node.get("status", "unknown")
        status_counts[s] = status_counts.get(s, 0) + 1

    log(f"DAG: {total_nodes} nodes, statuses: {status_counts}")

    # 2. Find stalled nodes
    stalled = find_stalled_nodes(dag)
    log(f"Found {len(stalled)} stalled nodes")

    for node in stalled:
        log(f"  Stalled: {node['node_id']} ({node['lemma_name'][:50]}) - {node['issue']}")

        # Consult architect model
        context = {
            "node_id": node["node_id"],
            "lemma_name": node["lemma_name"],
            "track": node["track"],
            "status": node["status"],
            "repairs": node["repairs"],
            "depth": node["depth"],
            "issue": node["issue"],
        }
        action = architect_review(node["issue"], context)

        if action == "restart_node":
            if restart_stalled_node(node):
                actions_taken.append(f"restarted {node['node_id']}")
        elif action == "no_action":
            log(f"  Architect recommends no action for {node['node_id']}")
        else:
            log(f"  Architect recommends {action} (not implemented yet)")

    # 3. Check pequalnp progress
    progress = check_pequalnp_progress()
    submitted = progress.get("submitted_units", [])
    log(f"Pequalnp: {len(submitted)} submitted units")

    for unit in submitted:
        # Check if lease is still live
        exp = unit.get("expires_at", "")
        if exp:
            try:
                exp_dt = datetime.fromisoformat(exp.replace("Z", "+00:00"))
                now = datetime.now(timezone.utc)
                if exp_dt <= now:
                    log(f"  Unit {unit['unit_id']} lease expired; may need resubmission")
                    # Consult architect
                    context = {"unit_id": unit["unit_id"], "title": unit["title"]}
                    action = architect_review(
                        f"Unit {unit['unit_id']} lease expired; PR may not have been submitted",
                        context,
                    )
                    if action == "resubmit_pr":
                        if resubmit_failed_pr(unit):
                            actions_taken.append(f"resubmitted {unit['unit_id']}")
            except ValueError:
                pass

    # 4. Summary
    if actions_taken:
        log(f"Actions taken: {', '.join(actions_taken)}")
    else:
        log("No actions needed; all systems nominal")

    log("Oversight cycle complete")
    return {
        "stalled_nodes": len(stalled),
        "submitted_units": len(submitted),
        "actions_taken": actions_taken,
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description="Pequalnp progress oversight agent")
    parser.add_argument("--once", action="store_true", help="Run one cycle and exit")
    parser.add_argument("--loop", action="store_true", help="Run in a loop")
    parser.add_argument("--interval", type=int, default=CHECK_INTERVAL,
                        help="Seconds between cycles (default: 3600)")
    args = parser.parse_args()

    if args.once:
        run_oversight_cycle()
        return 0

    if args.loop:
        log(f"Starting oversight loop (interval={args.interval}s)")
        while True:
            try:
                run_oversight_cycle()
            except Exception as e:
                log(f"Oversight cycle error: {e}")
            log(f"Sleeping {args.interval}s until next cycle")
            time.sleep(args.interval)
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
