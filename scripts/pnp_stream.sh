#!/usr/bin/env bash
# pnp_stream.sh - pequalnp streaming agent for collatz-hunter
#
# NO GitHub required. Raw HTTP only.
# Takes units from the desk, prepares submission-ready .lean files locally.
# Submission is entirely manual — you decide when/how to send.
#
# Usage:
#   ./scripts/pnp_stream.sh                   # one iteration
#   ./scripts/pnp_stream.sh --loop            # run forever

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export COLLATZ_ROOT="$ROOT"

export PATH="$HOME/.elan/bin:$PATH"

cd "$ROOT"

if [ "${1:-}" = "--loop" ]; then
  exec python3 "$SCRIPT_DIR/pnp_stream.py"
else
  python3 "$SCRIPT_DIR/pnp_client.py" next
fi
