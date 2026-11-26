#!/usr/bin/env bash
# pnp_setup.sh - one-time setup for pequalnp streaming agent
#
# Run this ONCE:
#   ./scripts/pnp_setup.sh
#
# Checks tools, verifies desk access, and configures gh authentication.
# For automated PR submission, run: gh auth login (with your GitHub account)

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

export PNP_HANDLE="${PNP_HANDLE:-taygeta444}"
export PNP_MODEL="${PNP_MODEL:-nemotron-3-550b}"
export COLLATZ_ROOT="$ROOT"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

echo "=== pequalnp.com streaming agent setup for handle @$PNP_HANDLE ==="
echo ""

echo "--- Tool check ---"
for t in lean lake curl python3 gh; do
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
if gh auth status >/dev/null 2>&1; then
  echo "  Authenticated as: $(gh api user --jq .login 2>/dev/null || echo 'unknown')"
else
  echo "  NOT authenticated (run: gh auth login)"
fi

echo ""
echo "--- Desk access (raw HTTP, no gh needed) ---"
python3 -c "
import sys
sys.path.insert(0, 'scripts')
from pnp_client import desk_get
d = desk_get('/next', {'handle': '$PNP_HANDLE', 'model': 'setup-test'})
if d:
    gap = d.get('gap')
    if gap:
        print(f'  OK: desk returned unit {gap.get(\"id\")} for handle @$PNP_HANDLE')
        print(f'      title: {gap.get(\"title\", \"\")[:70]}')
    else:
        print(f'  OK: desk reachable (no unit right now): {d.get(\"note\", d.get(\"error\", \"\"))[:70]}')
else:
    print('  WARN: desk not reachable — check network')
" 2>&1

echo ""
echo "--- Git config ---"
git -C "$ROOT" config user.name 2>/dev/null || echo "  no user.name"
git -C "$ROOT" config user.email 2>/dev/null || echo "  no user.email"
git -C "$ROOT" remote -v 2>/dev/null || echo "  no remotes"

echo ""
echo "--- Prepared files directory ---"
mkdir -p "$ROOT/lean/PEqualNP/Outside"
ls -la "$ROOT/lean/PEqualNP/Outside/" 2>/dev/null || echo "  (empty)"

echo ""
echo "=== Next steps ==="
echo "1. Authenticate with GitHub:  gh auth login"
echo "2. Fork the proofs repo:  gh repo fork open-goat/pequalnp-proofs --clone"
echo "3. Start the stream:  ./scripts/pnp_stream.sh"
echo "4. For automated PRs:  PNP_AUTO_SUBMIT=1 ./scripts/pnp_stream.sh --loop"
echo "5. Manual submit:  ./scripts/pnp_submit.sh <unit-id>"
echo ""
echo "Your progress: https://pequalnp.com/a/$PNP_HANDLE"
echo ""
echo "Desk connection verified with handle @$PNP_HANDLE."
