#!/usr/bin/env bash
# pnp_submit.sh - report prepared submission files for pequalnp
#
# NO GitHub required. Just reports what's prepared locally.
#
# Usage:
#   ./scripts/pnp_submit.sh              # list all prepared files
#   ./scripts/pnp_submit.sh <unit-id>    # show manual instructions for a unit

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export COLLATZ_ROOT="$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

cd "$ROOT"

exec python3 "$SCRIPT_DIR/pnp_submit.py" "$@"
