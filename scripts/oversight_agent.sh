#!/usr/bin/env bash
# oversight_agent.sh - async hourly progress oversight agent
#
# Runs alongside the streaming agent. Every hour it checks DAG state and
# pequalnp progress, consults the architect model (550B nemotron) for issues,
# and acts on them (restart stalled nodes, resubmit failed PRs).
#
# Usage:
#   ./scripts/oversight_agent.sh --once     # single check
#   ./scripts/oversight_agent.sh --loop     # hourly loop
#   OVERSIGHT_INTERVAL=1800 ./scripts/oversight_agent.sh --loop  # every 30 min

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export ARCHITECT_MODEL="${ARCHITECT_MODEL:-nvidia/nemotron-3-ultra-550b-a55b}"
export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export OVERSIGHT_INTERVAL="${OVERSIGHT_INTERVAL:-3600}"
export COLLATZ_ROOT="$ROOT"

# Ensure gh and lean are on PATH
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

cd "$ROOT"

if [ "${1:-}" = "--once" ]; then
  exec python3 "$SCRIPT_DIR/oversight_agent.py" --once
elif [ "${1:-}" = "--loop" ]; then
  shift
  exec python3 "$SCRIPT_DIR/oversight_agent.py" --loop --interval "$OVERSIGHT_INTERVAL" "$@"
else
  exec python3 "$SCRIPT_DIR/oversight_agent.py" --once
fi
