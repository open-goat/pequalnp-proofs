#!/bin/bash
set -euo pipefail

ROOT_DIR="$(pwd)"
AGENT_STATE="${ROOT_DIR}/.agent_state"
DAG_STATE="${AGENT_STATE}/checkpoints/dag_state.json"
LOG_DIR="${AGENT_STATE}/logs"
ORCH_LOG="${LOG_DIR}/orchestrator.log"
OVERNIGHT_LOG="${LOG_DIR}/overnight_watch.log"
PID_PATH="${AGENT_STATE}/orchestrator.pid"
START_DAEMON="${ROOT_DIR}/scripts/start_daemon.sh"

MAX_CHECKS=120
CHECK_INTERVAL=300
STALL_THRESHOLD=900

backup_files() {
    local ts dest f
    ts=$(date +%Y%m%d_%H%M%S)
    dest="${AGENT_STATE}/backups/overnight_${ts}"
    mkdir -p "$dest"
    for f in scripts/orchestrator.py blueprint/Track6_IntermediateCut.lean METAPROMPT.md .agent_state/checkpoints/dag_state.json; do
        if [ -f "${ROOT_DIR}/${f}" ]; then
            mkdir -p "$dest/$(dirname "$f")"
            cp "${ROOT_DIR}/${f}" "$dest/$f"
        fi
    done
    echo "[$(date -Iseconds)] Backup: $dest" >> "$OVERNIGHT_LOG"
}

restart_daemon() {
    local pid_file="${AGENT_STATE}/orchestrator.pid"
    local pid=""
    if [ -f "$pid_file" ]; then
        pid="$(cat "$pid_file" 2>/dev/null || true)"
    fi
    if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
        kill -TERM "$pid" 2>/dev/null || true
        sleep 3
        kill -KILL "$pid" 2>/dev/null || true
    fi
    rm -f "$pid_file"
    export ARCHITECT_MODEL="${ARCHITECT_MODEL:-nvidia/nemotron-3-ultra-550b-a55b}"
    nohup bash "${ROOT_DIR}/scripts/start_daemon.sh" >> "$OVERNIGHT_LOG" 2>&1 &
    echo "$!" > "$pid_file"
    echo "[$(date -Iseconds)] Restarted orchestrator PID $(cat "$pid_file")" >> "$OVERNIGHT_LOG"
}

check_daemon_liveness() {
    local pid_file="${AGENT_STATE}/orchestrator.pid"
    local pid=""
    if [ ! -f "$pid_file" ]; then
        echo "WARNING: PID file missing, restarting daemon" >> "$OVERNIGHT_LOG"
        restart_daemon
        return 1
    fi
    pid="$(cat "$pid_file" 2>/dev/null || true)"
    if [ -z "$pid" ] || ! kill -0 "$pid" 2>/dev/null; then
        echo "WARNING: PID $pid not running, restarting daemon" >> "$OVERNIGHT_LOG"
        restart_daemon
        return 1
    fi
    return 0
}

check_stall() {
    local dag_mtime log_mtime now
    dag_mtime=$(stat -c %Y "$DAG_STATE" 2>/dev/null || echo 0)
    log_mtime=$(stat -c %Y "$ORCH_LOG" 2>/dev/null || echo 0)
    now=$(date +%s)
    if [ "$now" -gt $((dag_mtime + STALL_THRESHOLD)) ] && [ "$now" -gt $((log_mtime + STALL_THRESHOLD)) ]; then
        echo "WARNING: No checkpoint/log update in ${STALL_THRESHOLD}s, restarting daemon" >> "$OVERNIGHT_LOG"
        restart_daemon
        return 1
    fi
    return 0
}

check_tautology_lint() {
    local suspicious_files
    suspicious_files=$(find "${ROOT_DIR}/proofs/verified" -name "*.lean" -newer "$DAG_STATE" -type f 2>/dev/null || true)
    if [ -z "$suspicious_files" ]; then
        return 0
    fi
    local tautology_found=0
    local f
    for f in $suspicious_files; do
        if grep -q "theorem.*:=\s*by\s*trivial\b" "$f" 2>/dev/null; then
            echo "WARNING: Tautology detected in $f" >> "$OVERNIGHT_LOG"
            tautology_found=1
        fi
        if grep -q "theorem.*:=\s*by\s*simp\s*$" "$f" 2>/dev/null; then
            echo "WARNING: Tautology detected in $f" >> "$OVERNIGHT_LOG"
            tautology_found=1
        fi
    done
    if [ "$tautology_found" -eq 1 ]; then
        python3 -c "
import json
from pathlib import Path
dag_path = '${DAG_STATE}'
with open(dag_path) as f:
    dag = json.load(f)
for k, v in dag.items():
    if v['status'] == 'VERIFIED':
        vp = v.get('verified_path')
        if vp and Path(vp).exists():
            content = Path(vp).read_text()
            import re
            if re.search(r'theorem\s+\w+\s*:=\s*by\s+trivial', content) or re.search(r'theorem\s+\w+\s*:=\s*by\s+simp\s*$', content):
                v['status'] = 'REJECTED_TRIVIAL'
                v['updated_at'] = __import__('time').time()
with open(dag_path, 'w') as f:
    json.dump(dag, f, indent=2)
" 2>/dev/null || true
        restart_daemon
        return 1
    fi
    return 0
}

check_outage_health() {
    local log_file="$ORCH_LOG"
    if [ ! -f "$log_file" ]; then
        return 0
    fi
    local error_count
    error_count=$(tail -40 "$log_file" 2>/dev/null | grep -cE "(429|404|502|503|Timeout|TimeoutError|JSONDecodeError)" || true)
    if [ "$error_count" -ge 5 ]; then
        echo "WARNING: API outage detected ($error_count errors in last 40 log lines), consider backoff" >> "$OVERNIGHT_LOG"
    fi
    return 0
}

check_halting_ceiling() {
    local dag_file="$DAG_STATE"
    local verified_count pending_count
    verified_count=$(python3 -c "
import json
d = json.load(open('${DAG_STATE}'))
print(sum(1 for v in d.values() if v['status'] == 'VERIFIED'))
" 2>/dev/null || echo 0)
    local pending_count
    pending_count=$(python3 -c "
import json
d = json.load(open('${DAG_STATE}'))
print(sum(1 for v in d.values() if v['status'] in ('PENDING', 'IN_PROGRESS', 'EMPIRICAL_CHECK', 'NEEDS_SPLIT') and v['status'] != 'VERIFIED'))
" 2>/dev/null || echo 0)
    if [ "$pending_count" -eq 0 ] && [ "$verified_count" -gt 0 ]; then
        local root_verified
        root_verified=$(python3 -c "
import json
d = json.load(open('${DAG_STATE}'))
for v in d.values():
    if v.get('lemma_name') == 'root_conjecture' and v['status'] == 'VERIFIED':
        print('yes')
        break
else:
    print('no')
" 2>/dev/null || echo "no")
        if [ "$root_verified" != "yes" ]; then
            echo "WARNING: No pending nodes and root_conjecture not verified" >> "$OVERNIGHT_LOG"
        fi
    fi
    return 0
}

check_memory_health() {
    local free_mb
    free_mb=$(free -m | awk '/Mem:/ {print $4}' 2>/dev/null || echo 0)
    free_mb="${free_mb//[^0-9]/}"
    if [ "$free_mb" -lt 400 ]; then
        echo "WARNING: Low memory (${free_mb}MB), killing runaway lean processes" >> "$OVERNIGHT_LOG"
        pkill -f "lake env lean" 2>/dev/null || true
        pkill -f "lean " 2>/dev/null || true
    fi
    return 0
}

main() {
    mkdir -p "$LOG_DIR"
    echo "[$(date -Iseconds)] Overnight orchestrator watchdog starting" >> "$OVERNIGHT_LOG"

    local check_count=0
    while [ "$check_count" -lt "$MAX_CHECKS" ]; do
        check_count=$((check_count + 1))
        echo "[$(date -Iseconds)] Check $check_count/$MAX_CHECKS" >> "$OVERNIGHT_LOG"

        check_daemon_liveness || continue
        check_stall || continue
        check_tautology_lint || continue
        check_outage_health || true
        check_halting_ceiling || true
        check_memory_health || true

        sleep "$CHECK_INTERVAL"
    done

    echo "[$(date -Iseconds)] Overnight orchestrator watchdog completed $MAX_CHECKS checks" >> "$OVERNIGHT_LOG"
}

main "$@"