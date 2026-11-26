#!/usr/bin/env bash
# pnp_stream.sh - pequalnp streaming agent for collatz-hunter
#
# Runs the pnp_stream.py loop with handle @taygeta.
# Source environment before running:
#   export PNP_HANDLE=taygeta
#   export PNP_MODEL=nemotron-3-550b
#
# Usage:
#   ./scripts/pnp_stream.sh          # run once (one iteration)
#   ./scripts/pnp_stream.sh --loop   # run forever

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export COLLATZ_ROOT="$ROOT"

# Make sure gh and lean are on PATH
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

cd "$ROOT"

if [ "${1:-}" = "--loop" ]; then
  exec python3 "$SCRIPT_DIR/pnp_stream.py"
else
  # Single iteration: take one unit, try to match, report
  python3 "$SCRIPT_DIR/pnp_client.py" next
fi
