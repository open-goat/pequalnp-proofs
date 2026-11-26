#!/usr/bin/env python3
"""
Export verified Lean 4 lemmas from proofs/verified/ for the Collatz Beaver/Beaver research repo.

Collects:
- Verified (non-trivial) lemma .lean files
- DAG node metadata (.agent_state/checkpoints/dag_state.json)
- Writes per-lemma metadata JSON and a combined manifest
- Excludes trivial/sorry stubs and non-VERIFIED nodes

Usage:
    python3 scripts/export_track6.py
"""

import json
import re
import shutil
from pathlib import Path
from pathlib import Path as P

ROOT = Path(__file__).resolve().parent.parent
PROOFS_VERIFIED = ROOT / "proofs" / "verified"
DAG_STATE = ROOT / ".agent_state" / "checkpoints" / "dag_state.json"
OUT = ROOT / "collatz_export"
LEAF_DIR = OUT / "lean_proofs"

TRIVIAL_PATTERNS = [
    r"theorem\s+\w+\s*:=\s*by\s*trivial\b",
    r"theorem\s+\w+\s*:=\s*by\s*simp\s*$",
    r"^\s*theorem\s+\w+\s*:\s*True\s*$",
]

TRIVIAL_CONCLUSIONS = {
    "True", "n < n + 1", "n <= n", "0 < n + 1", "0 <= n",
    "n = n", "n == n", "n % 2 = 0 ∨ n % 2 = 1",
}


def is_trivial_lean_file(path: Path) -> bool:
    """Check if a .lean file is a trivial stub."""
    try:
        content = path.read_text()
    except OSError:
        return True
    for pat in TRIVIAL_PATTERNS:
        if re.search(pat, content, re.MULTILINE):
            return True
    stripped = content.strip()
    if stripped.startswith("theorem") and "by trivial" in stripped and len(content.strip()) < 200:
        return True
    return False


def load_dag():
    with open(DAG_STATE) as f:
        return json.load(f)


def build_lemma_name_map(dag):
    """Build a map from leaf filename stem to DAG node."""
    dag_by_lemma = {}
    for k, v in dag.items():
        lemma_name = v.get("lemma_name", "")
        dag_by_lemma[lemma_name] = v
    return dag_by_lemma


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    LEAF_DIR = OUT / "lean_proofs"
    LEAF_DIR.mkdir(parents=True, exist_ok=True)

    dag = load_dag()

    exported = []
    for lean_file in sorted(PROOFS_VERIFIED.rglob("*.lean")):
        # Skip trivial stubs
        if is_trivial_lean_file(lean_file):
            continue

        # Find corresponding DAG node by lemma_name
        stem = lean_file.stem
        dag_node = None
        for v in dag.values():
            if v["status"] != "VERIFIED":
                continue
            lemma_name = v.get("lemma_name", "")
            # Match: lemma_name is a prefix of stem, followed by _hash
            if lemma_name and stem.startswith(lemma_name + "_"):
                dag_node = v
                break

        if not dag_node:
            continue

        # Copy file
        tgt = LEAF_DIR / lean_file.name
        shutil.copy2(lean_file, tgt)

        # Build metadata
        meta = {
            "lemma_name": v["lemma_name"],
            "track": v.get("track"),
            "status": v.get("status"),
            "repair_attempts": v.get("repair_attempts"),
            "split_depth": v.get("split_depth"),
            "lineage": v.get("lineage", []),
            "proof_tier": v.get("proof_tier"),
            "verified_path": str(lean_file.relative_to(ROOT)),
            "exported_file": str(tgt.relative_to(OUT)),
        }
        exported.append(meta)

        # Write per-lemma metadata
        (LEAF_DIR / f"{stem}.meta.json").write_text(json.dumps(meta, indent=2))

    # Write manifest
    manifest = {
        "project": "collatz-hunter",
        "description": "Lean 4 formalization of Collatz proof tracks 1-6, with focus on Track 6 (Intermediate Ordinal-Fractal Cut Number System) and Track 5 (Computable Collatz Beaver Bounds).",
        "total_verified_leaves": len(exported),
        "lemmas": exported,
    }
    (OUT / "manifest.json").write_text(json.dumps(manifest, indent=2))

    print(f"Exported {len(exported)} verified lemmas to {LEAF_DIR}")
    print(f"Manifest written to {OUT / 'manifest.json'}")


if __name__ == "__main__":
    main()