#!/usr/bin/env bash
# pnp_submit.sh - submit a verified Lean file as a pequalnp unit proof
#
# If gh is authenticated (gh auth login), opens a PR via gh.
# Otherwise reports the prepared file for manual submission.
#
# Usage:
#   ./scripts/pnp_submit.sh <unit-id> [verified-lean-file]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export COLLATZ_ROOT="$ROOT"

export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

cd "$ROOT"

exec python3 "$SCRIPT_DIR/pnp_submit.py" "$@"
