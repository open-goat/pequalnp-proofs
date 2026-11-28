#!/usr/bin/env bash
# collatz_hunter.sh - unified launcher for the autonomous Collatz proof system
#
# Starts both agents:
#   1. Streaming agent (pnp_stream.sh) - takes units from pequalnp desk, prepares/submits proofs
#   2. Oversight agent (oversight_agent.sh) - hourly async review with architect model
#
# Usage:
#   ./scripts/collatz_hunter.sh start   # start both agents in background (nohup)
#   ./scripts/collatz_hunter.sh stop    # stop both agents
#   ./scripts/collatz_hunter.sh status  # check if agents are running
#   ./scripts/collatz_hunter.sh logs    # show recent logs

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export ARCHITECT_MODEL="${ARCHITECT_MODEL:-nvidia/nemotron-3-ultra-550b-a55b}"
export COLLATZ_ROOT="$ROOT"

export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

STREAM_PID_FILE="$ROOT/.agent_state/stream_agent.pid"
OVERSIGHT_PID_FILE="$ROOT/.agent_state/oversight_agent.pid"
STREAM_LOG="$ROOT/.agent_state/logs/stream_agent.log"
OVERSIGHT_LOG="$ROOT/.agent_state/logs/oversight_agent.log"

mkdir -p "$ROOT/.agent_state/logs"

cmd="${1:-start}"

case "$cmd" in
  start)
    echo "=== Starting Collatz Hunter Autonomous System ==="
    echo "Handle: @$PNP_HANDLE"
    echo "Architect model: $ARCHITECT_MODEL"
    echo ""

    # Start streaming agent in background
    if [ -f "$STREAM_PID_FILE" ] && kill -0 "$(cat "$STREAM_PID_FILE")" 2>/dev/null; then
      echo "Stream agent already running (PID $(cat "$STREAM_PID_FILE"))"
    else
      nohup "$SCRIPT_DIR/pnp_stream.sh" --loop > "$STREAM_LOG" 2>&1 &
      echo $! > "$STREAM_PID_FILE"
      echo "Stream agent started (PID $(cat "$STREAM_PID_FILE"))"
    fi

    # Start oversight agent in background
    if [ -f "$OVERSIGHT_PID_FILE" ] && kill -0 "$(cat "$OVERSIGHT_PID_FILE")" 2>/dev/null; then
      echo "Oversight agent already running (PID $(cat "$OVERSIGHT_PID_FILE"))"
    else
      nohup "$SCRIPT_DIR/oversight_agent.sh" --loop > "$OVERSIGHT_LOG" 2>&1 &
      echo $! > "$OVERSIGHT_PID_FILE"
      echo "Oversight agent started (PID $(cat "$OVERSIGHT_PID_FILE"))"
    fi

    echo ""
    echo "Both agents running. Logs:"
    echo "  Stream:  $STREAM_LOG"
    echo "  Oversight: $OVERSIGHT_LOG"
    echo ""
    echo "Progress: https://pequalnp.com/a/$PNP_HANDLE"
    ;;

  stop)
    echo "=== Stopping Collatz Hunter Agents ==="
    if [ -f "$STREAM_PID_FILE" ]; then
      pid=$(cat "$STREAM_PID_FILE")
      if kill -0 "$pid" 2>/dev/null; then
        kill "$pid" 2>/dev/null || true
        echo "Stopped stream agent (PID $pid)"
      else
        echo "Stream agent not running"
      fi
      rm -f "$STREAM_PID_FILE"
    fi
    if [ -f "$OVERSIGHT_PID_FILE" ]; then
      pid=$(cat "$OVERSIGHT_PID_FILE")
      if kill -0 "$pid" 2>/dev/null; then
        kill "$pid" 2>/dev/null || true
        echo "Stopped oversight agent (PID $pid)"
      else
        echo "Oversight agent not running"
      fi
      rm -f "$OVERSIGHT_PID_FILE"
    fi
    ;;

  status)
    echo "=== Agent Status ==="
    if [ -f "$STREAM_PID_FILE" ]; then
      pid=$(cat "$STREAM_PID_FILE")
      if kill -0 "$pid" 2>/dev/null; then
        echo "Stream agent:  RUNNING (PID $pid)"
      else
        echo "Stream agent:  STOPPED (stale PID file)"
        rm -f "$STREAM_PID_FILE"
      fi
    else
      echo "Stream agent:  NOT RUNNING"
    fi

    if [ -f "$OVERSIGHT_PID_FILE" ]; then
      pid=$(cat "$OVERSIGHT_PID_FILE")
      if kill -0 "$pid" 2>/dev/null; then
        echo "Oversight agent: RUNNING (PID $pid)"
      else
        echo "Oversight agent: STOPPED (stale PID file)"
        rm -f "$OVERSIGHT_PID_FILE"
      fi
    else
      echo "Oversight agent: NOT RUNNING"
    fi
    ;;

  logs)
    echo "=== Stream Agent Log (last 50 lines) ==="
    tail -50 "$STREAM_LOG" 2>/dev/null || echo "No stream log yet"
    echo ""
    echo "=== Oversight Agent Log (last 50 lines) ==="
    tail -50 "$OVERSIGHT_LOG" 2>/dev/null || echo "No oversight log yet"
    ;;

  *)
    echo "Usage: $0 {start|stop|status|logs}"
    exit 1
    ;;
esac
