#!/usr/bin/env python3
"""
Standalone script to bisect NEEDS_SPLIT nodes via the 550B Architect NIM API.
Uses direct httpx.post (not httpx.Client) to avoid connection pooling issues.
"""
import os, sys, json, time, re, hashlib
import httpx
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

API_KEY = os.environ["NVIDIA_API_KEY"]
ARCHITECT_MODEL = os.environ.get("ARCHITECT_MODEL", "nvidia/nemotron-3-ultra-550b-a55b")
BASE_URL = os.environ.get("NVIDIA_BASE_URL", "https://integrate.api.nvidia.com/v1").rstrip("/")
ROOT = Path(__file__).resolve().parent.parent
DAG_PATH = ROOT / ".agent_state" / "checkpoints" / "dag_state.json"

MAX_SPLIT_DEPTH = 5
MAX_CHILDREN = 3


def node_id(track: int, lemma_name: str, depth: int = 0) -> str:
    base = f"t{track}_{lemma_name}_d{depth}" if depth else f"t{track}_{lemma_name}"
    return "n_" + hashlib.sha1(base.encode()).hexdigest()[:12]


def load_dag():
    with DAG_PATH.open("r") as f:
        return json.load(f)


def save_dag(dag):
    tmp = DAG_PATH.with_suffix(".tmp")
    with tmp.open("w") as f:
        json.dump(dag, f, indent=2, sort_keys=True)
    os.replace(tmp, DAG_PATH)


def bisect_node(node):
    """Call the 550B Architect to bisect a stalled node."""
    prompt = (
        "You are the 550B Architect for an autonomous Lean 4 Collatz proof DAG.\n"
        f"NODE: id={node['id']} track={node['track']} lemma={node['lemma_name']}\n"
        f"STATEMENT (stalled):\n{node['statement']}\n"
        "This lemma stalled after 8 repair attempts by the 30B worker.\n"
        "Bisect into 2-3 smaller isolated leaf lemmas with exact type signatures "
        "and `sorry` stubs. Each lemma must be self-contained (import Mathlib) and "
        "bounded for pure tactics (omega, ring, linarith, simp, norm_num, induction, "
        "modular congruences, padicValNat, WellFounded, Prod.Lex).\n"
        "Return PURE Lean 4 code only. Format: `theorem <name> (<params>) : <prop> := by sorry`\n"
        "Do NOT generate trivial rfl/trivial/tautology lemmas. "
        "Each lemma must reference Collatz-specific concepts (collatzStep, collatzIter, "
        "ReachesOne, IntermediateCutElem, FractalCylinderDim, icut_lt, padicValNat, etc.)."
    )

    payload = {
        "model": ARCHITECT_MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.2,
        "max_tokens": 6144,
        "stream": False,
    }

    try:
        r = httpx.post(
            f"{BASE_URL}/chat/completions",
            json=payload,
            headers={"Authorization": f"Bearer {API_KEY}", "Content-Type": "application/json"},
            timeout=120,
        )
    except httpx.TimeoutException:
        print(f"  TIMEOUT for {node['lemma_name']}")
        return []
    except Exception as e:
        print(f"  ERROR for {node['lemma_name']}: {type(e).__name__}: {e}")
        return []

    if r.status_code != 200:
        print(f"  HTTP {r.status_code} for {node['lemma_name']}: {r.text[:200]}")
        return []

    try:
        data = r.json()
        content = data["choices"][0]["message"].get("content") or ""
        if not content:
            content = data["choices"][0]["message"].get("reasoning_content") or ""
    except Exception as e:
        print(f"  PARSE ERROR for {node['lemma_name']}: {e}")
        return []

    children = []
    for m in re.finditer(r"theorem\s+(\w+)\s+([^\n]*?):=\s*by\s+sorry", content):
        name = m.group(1)
        stmt = m.group(0)
        # Anti-triviality check
        conclusion = stmt.split(":=")[0].rsplit(":", 1)[-1].strip()
        trivial = {"True", "n < n + 1", "n <= n", "0 < n + 1", "0 <= n", "n = n", "n == n"}
        if conclusion in trivial:
            print(f"  Rejected trivial: {name}")
            continue
        domain_ids = ["collatzStep", "collatzIter", "ReachesOne", "IntermediateCutElem",
                      "FractalCylinderDim", "icut_lt", "padicValNat", "CollatzReachesOne",
                      "Antihydra", "antihydra"]
        if not any(did in stmt for did in domain_ids):
            print(f"  Rejected no-domain: {name}")
            continue
        tid = node_id(node["track"], name, node.get("split_depth", 0) + 1)
        children.append({
            "id": tid,
            "track": node["track"],
            "lemma_name": name,
            "statement": stmt,
            "status": "PENDING",
            "retry_count": 0,
            "split_depth": node.get("split_depth", 0) + 1,
            "repair_attempts": 0,
            "empirical_passed": False,
            "counterexample": None,
            "proof_tier": node.get("proof_tier", "EPSILON_0_ORDINAL"),
            "antihydra_transferable": False,
            "children": [],
            "parent": node["id"],
            "verified_path": None,
            "lineage": node.get("lineage", []) + [node["id"]],
            "created_at": time.time(),
            "updated_at": time.time(),
        })
        if len(children) >= MAX_CHILDREN:
            break

    return children


def main():
    import httpx
    dag = load_dag()
    needs_split = [v for v in dag.values() if v["status"] == "NEEDS_SPLIT"]
    print(f"Found {len(needs_split)} NEEDS_SPLIT nodes")

    for node in needs_split:
        if node.get("split_depth", 0) >= MAX_SPLIT_DEPTH:
            print(f"  {node['lemma_name']}: at max depth, skipping")
            continue
        print(f"  Bisecting {node['lemma_name']} (depth={node.get('split_depth', 0)})...")
        children = bisect_node(node)
        if children:
            for c in children:
                dag[c["id"]] = c
            print(f"    Generated {len(children)} children: {[c['lemma_name'] for c in children]}")
        else:
            print(f"    No children generated")

    save_dag(dag)
    print(f"\nTotal nodes: {len(dag)}")
    from collections import Counter
    print(f"Statuses: {Counter(v['status'] for v in dag.values())}")


if __name__ == "__main__":
    main()
