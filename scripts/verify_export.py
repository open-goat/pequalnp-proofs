#!/usr/bin/env python3
"""
Verify that all exported Lean 4 files compile cleanly with Mathlib.
Usage: python3 scripts/verify_export.py [export_dir]
"""
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPORT_DIR = ROOT / "collatz_export"
LEAN_DIR = EXPORT_DIR / "lean_proofs"

def main():
    if not LEAN_DIR.exists():
        print(f"Directory {LEAN_DIR} does not exist. Run export first.")
        return 1

    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    print(f"Found {len(lean_files)} Lean files to verify")
    
    all_pass = True
    for f in lean_files:
        result = __import__('subprocess').run(
            ["lake", "env", "lean", str(f)],
            capture_output=True, text=True, timeout=120,
            cwd=ROOT
        )
        if result.returncode == 0:
            print(f"  OK: {f.name}")
        else:
            print(f"  FAIL: {f.name}")
            print(f"    {result.stderr[:200]}")
            all_pass = False

    print(f"\n{'All compiled successfully!' if all_pass else 'SOME FAILED!'}")
    return 0 if all_pass else 1

if __name__ == "__main__":
    exit(main())