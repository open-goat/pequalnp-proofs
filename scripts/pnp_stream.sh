#!/usr/bin/env bash
# pnp_stream.sh - pequalnp streaming agent for collatz-hunter
#
# Takes units from the desk via raw HTTP, prepares submission-ready .lean files.
# If gh is authenticated (gh auth login), also auto-submits via PR.
#
# Usage:
#   ./scripts/pnp_stream.sh                   # one iteration
#   PNP_AUTO_SUBMIT=1 ./scripts/pnp_stream.sh --loop   # fully automated

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export COLLATZ_ROOT="$ROOT"

export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

cd "$ROOT"

if [ "${1:-}" = "--loop" ]; then
  exec python3 "$SCRIPT_DIR/pnp_stream.py"
else
  python3 "$SCRIPT_DIR/pnp_client.py" next
fi
