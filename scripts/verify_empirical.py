#!/usr/bin/env python3
"""Verify exported Lean files compile with Mathlib."""
import json, subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
lean_files = sorted(Path(ROOT / "collatz_export" / "lean_proofs").glob("*.lean"))

print(f"{len(lean_files)} Lean files to verify")
all_ok = True
for f in lean_files:
    r = subprocess.run(["lake", "env", "lean", str(f)],
                       capture_output=True, text=True, timeout=120,
                       cwd=ROOT,
                       env={"PATH": "/home/erick/.elan/bin:" + __import__("os").environ.get("PATH", "")})
    if r.returncode == 0:
        print(f"  OK: {f.name}")
    else:
        print(f"  FAIL: {f.name} -- {r.stderr[:150]}")
        all_ok = False

print()
failed = sum(1 for f in lean_files if subprocess.run(["lake", "env", "lean", str(f)], capture_output=True, text=True, timeout=120, cwd=ROOT, env={"PATH": "/home/erick/.elan/bin:" + __import__("os").environ.get("PATH", "")}).returncode != 0)
print(f"{len(lean_files)} verified, {failed} failed")