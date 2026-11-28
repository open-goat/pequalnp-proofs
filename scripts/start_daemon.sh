#!/usr/bin/env bash
# start_daemon.sh — Launch the Collatz orchestrator as a detached nohup daemon.
#
# Usage: ./scripts/start_daemon.sh
set -euo pipefail

cd "$(dirname "$0")/.."

# Require the NVIDIA API key (read-only, never logged).
if [ -z "${NVIDIA_API_KEY:-}" ]; then
  echo "ERROR: NVIDIA_API_KEY is not set in the environment." >&2
  exit 1
fi

# Default ARCHITECT_MODEL (550B) if unset; must match a model available at
# https://integrate.api.nvidia.com/v1 (OpenAI-compatible chat completions).
if [ -z "${ARCHITECT_MODEL:-}" ]; then
  export ARCHITECT_MODEL="nvidia/nemotron-3-ultra-550b-a55b"
  echo "ARCHITECT_MODEL not set; defaulting to $ARCHITECT_MODEL"
fi

mkdir -p .agent_state/logs .agent_state/checkpoints

# Gracefully stop any previously running orchestrator first.
if [ -f .agent_state/orchestrator.pid ]; then
  OLD_PID="$(cat .agent_state/orchestrator.pid 2>/dev/null || true)"
  if [ -n "${OLD_PID:-}" ] && kill -0 "$OLD_PID" 2>/dev/null; then
    echo "Stopping previous orchestrator (pid $OLD_PID)..."
    kill -TERM "$OLD_PID" 2>/dev/null || true
    for i in $(seq 1 15); do
      if ! kill -0 "$OLD_PID" 2>/dev/null; then break; fi
      sleep 1
    done
    if kill -0 "$OLD_PID" 2>/dev/null; then
      kill -KILL "$OLD_PID" 2>/dev/null || true
    fi
  fi
  rm -f .agent_state/orchestrator.pid
fi

# Launch detached, unbuffered, with stdin from /dev/null.
nohup python3 -u scripts/orchestrator.py </dev/null >> .agent_state/logs/orchestrator.log 2>&1 &
ORCH_PID=$!
echo "$ORCH_PID" > .agent_state/orchestrator.pid
disown "$ORCH_PID" 2>/dev/null || true

echo "Launched orchestrator pid $ORCH_PID"
sleep 5

# Verify liveness: process alive AND startup output present in the log.
if ! kill -0 "$ORCH_PID" 2>/dev/null; then
  echo "ERROR: orchestrator process is not running after 5s." >&2
  exit 1
fi
if [ ! -s .agent_state/logs/orchestrator.log ]; then
  echo "ERROR: orchestrator log is empty after 5s." >&2
  exit 1
fi

echo "Daemon liveness confirmed (pid $ORCH_PID, log non-empty)."
