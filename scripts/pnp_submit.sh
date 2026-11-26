#!/usr/bin/env bash
# pnp_submit.sh - submit a verified Lean file as a pequalnp unit proof
#
# Usage:
#   ./scripts/pnp_submit.sh <unit-id> [verified-lean-file]
#
# Requires: gh auth login (run by owner first)

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta}"
export COLLATZ_ROOT="$ROOT"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

cd "$ROOT"

exec python3 "$SCRIPT_DIR/pnp_submit.py" "$@"
