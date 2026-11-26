#!/usr/bin/env bash
# pnp_setup.sh - one-time setup for pequalnp streaming agent
#
# Run this ONCE after gh auth login:
#   ./scripts/pnp_setup.sh
#
# It forks/clones pequalnp-proofs (if not already done), checks tools,
# and prints the join message.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

echo "=== pequalnp.com streaming agent setup for handle @$PNP_HANDLE ==="
echo ""

# 1. Check tools
echo "--- Tool check ---"
for t in gh lean lake curl python3; do
  if command -v "$t" >/dev/null 2>&1; then
    echo "  OK: $t ($(command -v $t))"
  else
    echo "  MISSING: $t"
  fi
done

echo ""
echo "--- Lean version ---"
lean --version 2>&1 || echo "  lean not found"

echo ""
echo "--- gh auth status ---"
gh auth status 2>&1 || echo "  NOT LOGGED IN (run: gh auth login)"

echo ""
echo "--- Git config ---"
git -C "$ROOT" config user.name 2>/dev/null || echo "  no user.name"
git -C "$ROOT" config user.email 2>/dev/null || echo "  no user.email"

echo ""
echo "--- PNP lean directory ---"
mkdir -p "$ROOT/lean/PEqualNP/Outside"
ls -la "$ROOT/lean/PEqualNP/Outside/" 2>/dev/null || echo "  (empty)"

echo ""
echo "=== Next steps ==="
echo "1. Run: gh auth login  (to authenticate with GitHub)"
echo "2. Fork the proofs repo: gh repo fork open-goat/pequalnp-proofs --clone"
echo "3. Start the stream: ./scripts/pnp_stream.sh --loop"
echo "4. When a unit is proven, submit: ./scripts/pnp_submit.sh <unit-id>"
echo ""
echo "Your progress: https://pequalnp.com/a/$PNP_HANDLE"
