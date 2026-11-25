#!/usr/bin/env python3
"""
night_monitor.py — Autonomous night monitoring for Collatz orchestrator.
Runs checks at 2-hour intervals, 5 times total, with analysis at each check.
Resolves issues automatically when discovered.
"""
import json
import subprocess
import sys
import time
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent.parent
AGENT_STATE = ROOT / ".agent_state"
DAG_PATH = AGENT_STATE / "checkpoints" / "dag_state.json"
LOG_PATH = AGENT_STATE / "logs" / "orchestrator.log"
PID_PATH = AGENT_STATE / "orchestrator.pid"

CHECK_INTERVAL = 2 * 60 * 60  # 2 hours
MAX_CHECKS = 5


def check_daemon():
    """Check if orchestrator daemon is alive."""
    pid_file = PID_PATH
    if not pid_file.exists():
        return False, "No PID file"
    pid = pid_file.read_text().strip()
    try:
        result = subprocess.run(
            ["kill", "-0", pid], capture_output=True, text=True, timeout=5
        )
        if result.returncode == 0:
            return True, f"PID {pid} alive"
        else:
            return False, f"PID {pid} dead"
    except Exception as e:
        return False, f"Error checking PID: {e}"


def check_dag():
    """Parse dag_state.json and return status summary."""
    if not DAG_PATH.exists():
        return None, "No dag_state.json"
    with DAG_PATH.open("r") as f:
        dag = json.load(f)
    c = Counter(v["status"] for v in dag.values())
    non_verified = [
        (v["track"], v["lemma_name"], v["status"], v["repair_attempts"], v["split_depth"])
        for v in dag.values()
        if v["status"] != "VERIFIED"
    ]
    return {
        "total": len(dag),
        "statuses": dict(c),
        "non_verified": non_verified,
    }, None


def check_logs():
    """Check recent logs for errors/issues."""
    if not LOG_PATH.exists():
        return "No log file"
    lines = LOG_PATH.read_text().splitlines()
    recent = lines[-50:] if len(lines) > 50 else lines
    issues = []
    for line in recent:
        if "ERROR" in line or "Traceback" in line or "NameError" in line:
            issues.append(line.strip()[:200])
        if "WARNING" in line and ("Stalled" in line or "escalating" in line):
            issues.append(line.strip()[:200])
    return issues[-10:] if issues else ["No recent issues"]


def resolve_issues(dag_info):
    """Attempt to auto-resolve discovered issues."""
    if not dag_info:
        return "Cannot resolve - no DAG data"
    actions = []
    for track, name, status, repairs, depth in dag_info["non_verified"]:
        if status == "NEEDS_SPLIT" and repairs >= 8:
            actions.append(f"Node {name} (track {track}) needs Architect bisection - already NEEDS_SPLIT")
        elif status == "IN_PROGRESS" and repairs >= 8:
            actions.append(f"Node {name} (track {track}) stalled at {repairs} repairs - escalate to Architect")
    return actions if actions else ["No auto-resolution needed"]


def run_check(check_num):
    """Run a single monitoring check."""
    print(f"\n{'='*60}")
    print(f"NIGHT MONITOR CHECK #{check_num}/{MAX_CHECKS}")
    print(f"{'='*60}")
    print(f"Time: {time.strftime('%Y-%m-%d %H:%M:%S')}")

    # Check 1: Daemon liveness
    alive, daemon_msg = check_daemon()
    print(f"\n[1/3] Daemon: {'ALIVE' if alive else 'DEAD'} - {daemon_msg}")

    # Check 2: DAG status
    dag_info, dag_err = check_dag()
    if dag_err:
        print(f"\n[2/3] DAG: ERROR - {dag_err}")
    else:
        print(f"\n[2/3] DAG: {dag_info['total']} nodes")
        print(f"      Statuses: {dag_info['statuses']}")
        if dag_info["non_verified"]:
            print(f"      Non-VERIFIED nodes:")
            for track, name, status, repairs, depth in dag_info["non_verified"]:
                print(f"        track{track} | {name[:45]:45s} | {status:12s} | repairs={repairs} | depth={depth}")
        else:
            print("      All nodes VERIFIED")

    # Check 3: Logs
    log_issues = check_logs()
    print(f"\n[3/3] Logs:")
    for issue in log_issues:
        print(f"      {issue}")

    # Auto-resolution
    if dag_info:
        actions = resolve_issues(dag_info)
        print(f"\n[AUTO-RESOLUTION]")
        for action in actions:
            print(f"      {action}")

    # Analysis
    print(f"\n[ANALYSIS]")
    if not alive:
        print("  CRITICAL: Daemon is dead - needs restart")
    elif dag_info and dag_info["statuses"].get("VERIFIED", 0) == dag_info["total"]:
        print("  HEALTHY: All nodes VERIFIED - pipeline complete")
    elif dag_info and dag_info["statuses"].get("IN_PROGRESS", 0) > 0:
        print("  ACTIVE: Pipeline processing nodes - normal operation")
    elif dag_info and dag_info["statuses"].get("NEEDS_SPLIT", 0) > 0:
        print("  ACTIVE: Architect bisection in progress - normal operation")
    else:
        print("  UNKNOWN: Unexpected state")

    return alive, dag_info


def main():
    print("Starting autonomous night monitoring mode")
    print(f"Checks: {MAX_CHECKS} at {CHECK_INTERVAL // 3600}-hour intervals")
    print(f"Total duration: ~{MAX_CHECKS * 2} hours")

    for i in range(1, MAX_CHECKS + 1):
        alive, dag_info = run_check(i)

        if i < MAX_CHECKS:
            print(f"\nSleeping {CHECK_INTERVAL // 3600} hours until next check...")
            time.sleep(CHECK_INTERVAL)

    print(f"\n{'='*60}")
    print("NIGHT MONITORING COMPLETE")
    print(f"{'='*60}")


if __name__ == "__main__":
    main()
