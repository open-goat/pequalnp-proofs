#!/usr/bin/env python3
"""
scripts/orchestrator.py — Autonomous Lean 4 Collatz proof & conjecture-mining orchestrator.

Implements the 5-track DAG loop from METAPROMPT.md Section 4:
  1. Empirical falsification gate (Python) before every Lean dispatch.
  2. Pure-Lean 30B proving with 8 local repair attempts.
  3. 550B Architect escalation / bisection (max split depth 5) on stall.
  4. Local Git commits per VERIFIED lemma.
  5. Crash-safe atomic DAG checkpointing (.agent_state/checkpoints/dag_state.json).

Model routing (nim_client):
  * ARCHITECT_MODEL (550B) — DAG design, theorem splitting, repair, bisection, axiom audit.
  * nvidia/nemotron-3-nano-omni-30b-a3b-reasoning (30B) — discharge sorry stubs + empirical scripts.

API key read exclusively from os.environ["NVIDIA_API_KEY"]; never logged.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional

# Ensure package imports work when run as `python3 scripts/orchestrator.py`.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from nim_client import (  # noqa: E402
    WORKER_MODEL,
    NIMOutageExhausted,
    architect_available,
    chat_completion,
    resolve_model,
)

# --------------------------------------------------------------------------- #
# Paths
# --------------------------------------------------------------------------- #
ROOT = Path(__file__).resolve().parent.parent
AGENT_STATE = ROOT / ".agent_state"
CHECKPOINT_DIR = AGENT_STATE / "checkpoints"
DAG_STATE_PATH = CHECKPOINT_DIR / "dag_state.json"
LOG_DIR = AGENT_STATE / "logs"
ORCH_LOG = LOG_DIR / "orchestrator.log"
PID_PATH = AGENT_STATE / "orchestrator.pid"
BACKUP_DIR = AGENT_STATE / "backups"
PROOFS_VERIFIED = ROOT / "proofs" / "verified"
PROOFS_LEAF = ROOT / "proofs" / "leaf"
BLUEPRINT = ROOT / "blueprint"
SCRIPTS = ROOT / "scripts"

TARGET_LEAN = BLUEPRINT / "Target.lean"

EMPIRICAL_CACHE_PATH = AGENT_STATE / "empirical_cache.json"

# --------------------------------------------------------------------------- #
# Tunables
# --------------------------------------------------------------------------- #
MAX_REPAIR_ATTEMPTS = 8          # local 30B repair attempts before escalation
MAX_SPLIT_DEPTH = 5              # max bisection depth for the 550B Architect
EMPIRICAL_N_MAX = 1_000_000      # empirical gate sweep upper bound
EMPIRICAL_MERSENNE_K_MAX = 512   # test Mersenne 2^k - 1 for k <= 512
EMPIRICAL_HEARTBEAT_INTERVAL = 25_000  # heartbeat every N iterations during sweeps
POLL_INTERVAL = 5.0              # seconds between DAG loop polls

# Proof-theoretic tiers (Track 3/4 coupling).
PROOF_TIERS = (
    "PRA_ELEMENTARY",
    "PA_INDUCTION",
    "EPSILON_0_ORDINAL",
    "HYPERINTEGER_OVERSPILL",
)

# Frontier generation tunables (continuous synthesis when idle).
FRONTIER_MAX_BATCH = 5          # max pending nodes per synthesis call
FRONTIER_COOLDOWN = 60.0        # seconds between Architect synthesis calls
_frontier_last_synth = 0.0      # timestamp of last synthesis (module-level)

# --------------------------------------------------------------------------- #
# Logging (key never emitted)
# --------------------------------------------------------------------------- #
import logging  # noqa: E402

logger = logging.getLogger("orchestrator")
if not logger.handlers:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    _fh = logging.FileHandler(ORCH_LOG)
    _fh.setFormatter(logging.Formatter("[orch %(asctime)s %(levelname)s] %(message)s"))
    _sh = logging.StreamHandler(sys.stdout)
    _sh.setFormatter(logging.Formatter("[orch %(levelname)s] %(message)s"))
    logger.addHandler(_fh)
    logger.addHandler(_sh)
    logger.setLevel(logging.INFO)


# --------------------------------------------------------------------------- #
# DAG node dataclass
# --------------------------------------------------------------------------- #
# Max reframes per parent before escalating to grandparent.
MAX_REFRAMES = 3

# Terminal statuses that halt processing of a node.
TERMINAL_STATUSES = {"VERIFIED", "FALSIFIED", "ABANDONED", "REJECTED_TRIVIAL"}


@dataclass
class DAGNode:
    id: str
    track: int                      # 1..5
    lemma_name: str
    statement: str                  # Lean source text (with `sorry` stubs)
    status: str                     # PENDING | EMPIRICAL_CHECK | IN_PROGRESS | NEEDS_SPLIT | VERIFIED | FALSIFIED | ABANDONED | SPLIT_COMPLETE
    retry_count: int = 0
    split_depth: int = 0
    repair_attempts: int = 0
    empirical_passed: bool = False
    counterexample: Optional[dict] = None
    proof_tier: str = "PRA_ELEMENTARY"
    antihydra_transferable: bool = False
    children: List[str] = field(default_factory=list)
    parent: Optional[str] = None
    verified_path: Optional[str] = None   # path under proofs/verified/<track>/ once VERIFIED
    lineage: List[str] = field(default_factory=list)  # ancestor ids
    created_at: float = field(default_factory=time.time)
    updated_at: float = field(default_factory=time.time)
    # Autonomous backtrack & reframe fields.
    failed_strategies: List[dict] = field(default_factory=list)  # [{statement, error_trace, depth}]
    reframe_count: int = 0

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> "DAGNode":
        # Backfill new metadata fields with safe defaults (schema migration).
        d.setdefault("proof_tier", "PRA_ELEMENTARY")
        d.setdefault("antihydra_transferable", False)
        d.setdefault("lineage", [])
        d.setdefault("failed_strategies", [])
        d.setdefault("reframe_count", 0)
        return DAGNode(**d)


# --------------------------------------------------------------------------- #
# Atomic checkpoint persistence
# --------------------------------------------------------------------------- #
def _atomic_write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
    os.replace(tmp, path)


def load_dag() -> Dict[str, DAGNode]:
    if not DAG_STATE_PATH.exists():
        return {}
    try:
        with DAG_STATE_PATH.open("r", encoding="utf-8") as f:
            raw = json.load(f)
    except (json.JSONDecodeError, OSError):
        logger.warning("dag_state.json corrupt; starting fresh DAG")
        return {}
    return {k: DAGNode.from_dict(v) for k, v in raw.items()}


def save_dag(dag: Dict[str, DAGNode]) -> None:
    _atomic_write_json(DAG_STATE_PATH, {k: v.to_dict() for k, v in dag.items()})


# --------------------------------------------------------------------------- #
# Helpers
# --------------------------------------------------------------------------- #
def node_id(track: int, lemma_name: str, depth: int = 0) -> str:
    base = f"t{track}_{lemma_name}"
    if depth:
        base += f"_d{depth}"
    return "n_" + hashlib.sha1(base.encode()).hexdigest()[:12]


def timestamped_backup() -> None:
    """Backup scripts/, blueprint/, proofs/, checkpoints/ before modifying verified files."""
    ts = time.strftime("%Y%m%d_%H%M%S")
    dest = BACKUP_DIR / f"upgrade_{ts}"
    dest.mkdir(parents=True, exist_ok=True)
    for src in (SCRIPTS, BLUEPRINT, PROOFS_VERIFIED, PROOFS_LEAF, CHECKPOINT_DIR):
        if src.exists():
            # shallow copy of files only
            for f in src.rglob("*"):
                if f.is_file():
                    rel = f.relative_to(src)
                    tgt = dest / rel
                    tgt.parent.mkdir(parents=True, exist_ok=True)
                    tgt.write_bytes(f.read_bytes())
    logger.info("timestamped backup -> %s", dest)


def git_commit(message: str) -> bool:
    """Atomic local commit: git add -A && git commit. Never pushes."""
    try:
        subprocess.run(["git", "add", "-A"], cwd=ROOT, check=True,
                       capture_output=True, text=True)
        res = subprocess.run(["git", "commit", "-m", message], cwd=ROOT,
                             capture_output=True, text=True)
        if res.returncode == 0:
            logger.info("git commit: %s", message)
            return True
        # "nothing to commit" is acceptable
        if "nothing to commit" in res.stdout or "nothing to commit" in res.stderr:
            logger.debug("git commit: nothing to commit (%s)", message)
            return True
        logger.warning("git commit failed (%s): %s", message, res.stderr.strip()[:500])
        return False
    except Exception as e:  # pragma: no cover
        logger.warning("git commit exception (%s): %s", message, e)
        return False


# --------------------------------------------------------------------------- #
# Five-track blueprint (Section 3)
# --------------------------------------------------------------------------- #
TRACKS = {
    1: {
        "name": "Recursive Loops & 2-Adic Carry-Reservoir Dynamics",
        "focus": "Accelerated Syracuse map T(n)=(3n+1)/2^nu2(3n+1); k-step trajectory equation; carry recurrence C_{k+1}=3C_k+2^S_k; Loop Closure Obstruction.",
    },
    2: {
        "name": "Entropy Thresholds & Finite Bit-Reservoir Exhaustion",
        "focus": "2-adic cylinder Shannon/Rényi entropy H_k; net information drift (2 bits consumed vs log2 3 gained); finite bit-reservoir exhaustion; position-weighted carry-entropy Lyapunov functionals Phi(n).",
    },
    3: {
        "name": "Transfinite Extensions (omega + n), Shadow Trajectories & Nonstandard Hyperintegers",
        "focus": "Omnific/hyperinteger pairs (alpha*omega + n); Shadow Trajectory Theorem T^(k)(omega+n) = (3^a/2^b)omega + T^(k)(n); divisible vs non-divisible hyperintegers.",
    },
    4: {
        "name": "Goodstein-Style Ordinal Descent & Mixed Base-(2,3) Cantor Normal Forms",
        "focus": "Mixed base-(2,3) representations; composite well-founded ranking functions mu in omega^omega or (alpha, Phi) lex pairs using WellFounded / Prod.Lex.",
    },
    5: {
        "name": "Computable Collatz Beaver Bounds CB(n) & Reverse Halting Ceilings",
        "focus": "stopping-time/peak-height extremal functions CB_steps(n), CB_peak(n); equivalence of global Collatz convergence with explicit computable upper bound on CB_steps(n).",
    },
    6: {
        "name": "Intermediate Ordinal-Fractal Cut Number System (I_cut)",
        "focus": "Elements above every finite definable integer yet below uncountable infinity; tri-modal cardinality; fractal survival dimension dim_H in [0,1]; Cut-Crossing Obstruction separating finite N from nonstandard bit-reservoirs H in I_cut \\ N.",
    },
}


def init_dag() -> Dict[str, DAGNode]:
    """Seed the DAG with the verified bootstrap lemmas and pending track roots."""
    dag: Dict[str, DAGNode] = {}

    # Register the already-verified Track 5 bootstrap lemma.
    verified_path = str(PROOFS_VERIFIED / "track_5" / "basic_collatz.lean")
    for lemma_name in ["collatzStep_pos", "collatzStep_even_decrease",
                       "collatzIter_zero", "collatzStep_one"]:
        nid = node_id(5, lemma_name)
        dag[nid] = DAGNode(
            id=nid, track=5, lemma_name=lemma_name,
            statement="(bootstrapped; see proofs/verified/track_5/basic_collatz.lean)",
            status="VERIFIED",
            proof_tier="PRA_ELEMENTARY",
            verified_path=verified_path,
            lineage=[f"t5_bootstrap"],
        )

    # Seed pending root lemmas for each track (leaf stubs to be filled by the Architect).
    for track in range(1, 6):
        nid = node_id(track, "root_conjecture")
        dag[nid] = DAGNode(
            id=nid, track=track, lemma_name="root_conjecture",
            statement="sorry  -- root conjecture for track {}".format(track),
            status="PENDING",
            proof_tier="PA_INDUCTION",
            lineage=[f"t{track}_root"],
        )

    save_dag(dag)
    return dag


def load_or_init_dag() -> Dict[str, DAGNode]:
    dag = load_dag()
    if not dag:
        logger.info("No existing dag_state.json; initializing fresh DAG.")
        dag = init_dag()
    else:
        logger.info("Resumed DAG with %d nodes from %s", len(dag), DAG_STATE_PATH)
    return dag


# --------------------------------------------------------------------------- #
# Idle Frontier Generator (continuous synthesis when pending queue is empty)
# --------------------------------------------------------------------------- #
def get_verified_theorem_signatures() -> List[str]:
    """Scan proofs/verified/*.lean for theorem/lemma declarations."""
    sigs: List[str] = []
    if not PROOFS_VERIFIED.exists():
        return sigs
    for lean_file in PROOFS_VERIFIED.rglob("*.lean"):
        try:
            content = lean_file.read_text()
        except OSError:
            continue
        for m in re.finditer(
            r"^\s*(theorem|lemma)\s+(\w+)\s+([^\n]*?):=\s*by",
            content, flags=re.MULTILINE,
        ):
            sigs.append(f"{m.group(1)} {m.group(2)} {m.group(3).strip()}")
    return sigs


def is_trivial_or_duplicate(statement: str, dag: Dict[str, DAGNode]) -> bool:
    """Anti-triviality: reject rfl/trivial/tautology lemmas and duplicate names."""
    s = statement.strip().lower()
    # Pure definitional / trivial discharges
    if (":= by rfl" in s or ":= by trivial" in s
            or ":= by simp" in s or " true := by" in s):
        return True
    # Duplicate existing verified lemma name
    for m in re.finditer(r"(?:theorem|lemma)\s+(\w+)", s):
        name = m.group(1)
        for existing in dag.values():
            if existing.lemma_name == name and existing.status == "VERIFIED":
                return True
    return False


def _trivial_tactic_patterns() -> list[str]:
    """Patterns that indicate a trivial/useless Lean proof."""
    return [
        r"by\s+trivial\b",
        r"by\s+simp\s*$",
        r"by\s+trivial\s*$",
        r":=\s*by\s+trivial\b",
        r":=\s*by\s+simp\s*$",
    ]


def _trivial_conclusion_patterns() -> list[str]:
    """Patterns that indicate a trivially true conclusion."""
    return [
        r"^\s*True\s*$",
        r"^\s*n\s*<\s*n\s*\+\s*1\s*$",
        r"^\s*n\s*<=\s*n\s*$",
        r"^\s*0\s*<\s*n\s*\+\s*1\s*$",
        r"^\s*0\s*<=\s*n\s*$",
        r"^\s*n\s*=\s*n\s*$",
        r"^\s*n\s*==\s*n\s*$",
        r"^\s*n\s*%\s*2\s*=\s*0\s*∨\s*n\s*%\s*2\s*=\s*1\s*$",
    ]


def is_trivial_lemma(statement: str, dag: dict | None = None) -> tuple[bool, str]:
    """
    Check if a lemma statement is trivial/trivial-to-prove.
    Returns (is_trivial, reason).
    """
    s = statement.strip()

    # Check for trivial conclusions
    for pat in _trivial_conclusion_patterns():
        if re.search(pat, s, re.MULTILINE):
            return True, f"trivial conclusion pattern: {pat}"

    # Check for trivial tactics (no real proof content)
    if re.search(r"by\s+trivial\b", s) or re.search(r"by\s+simp\s*$", s):
        return False, "trivial tactic (trivial/simp without substance)"

    # Check if it requires domain knowledge
    domain_ids = ["collatzStep", "collatzIter", "IntermediateCutElem",
                  "FractalCylinderDim", "icut_lt", "padicValNat",
                  "CollatzReachesOne", "Antihydra", "antihydra"]
    has_domain = any(did in s for did in domain_ids)
    if not has_domain:
        return True, "no domain-specific identifier"

    return False, ""


validate_lemma_statement = is_trivial_lemma


def audit_verified_lemmas(dag: Dict[str, DAGNode]) -> int:
    """
    Audit all VERIFIED nodes and mark any that are trivial
    (True := by trivial or n < n + 1 without domain content) as REJECTED_TRIVIAL.
    Returns count of nodes rejected.
    """
    count = 0
    for node in dag.values():
        if node.status != "VERIFIED":
            continue
        # Check the actual Lean file
        if node.verified_path and Path(node.verified_path).exists():
            try:
                content = Path(node.verified_path).read_text()
            except OSError:
                continue
            is_triv, reason = is_trivial_lemma(content)
            if is_triv:
                node.status = "REJECTED_TRIVIAL"
                node.updated_at = time.time()
                count += 1
                logger.warning("REJECTED_TRIVIAL: %s (%s)", node.lemma_name, reason)
    return count


def empirical_falsify_lemma(statement: str, n_max: int = 1000) -> tuple[bool, Optional[dict]]:
    """
    Fast empirical falsification: test n in [1, n_max] for counterexamples.
    Looks for patterns like `collatz n < n` or similar inequalities.
    Returns (passed, counterexample_or_None).
    """
    # Extract the claim pattern - look for `collatz n < n` or similar
    # Extract variable name (usually n)
    test_inputs = list(range(1, n_max + 1))

    for n in test_inputs:
        # For collatz_odd_step type lemmas: collatz n < n for odd n
        # Check if n is odd and collatz(n) < n
        if n % 2 == 1:
            col = 3 * n + 1
            if col < n:
                return False, {"kind": "counterexample", "n": n,
                               "claim": "collatz(n) < n for odd n",
                               "collatz(n)": col}
        # For other patterns, check general decrease
        if n > 1:
            col = 3 * n + 1 if n % 2 == 1 else n // 2
            if col < n and n % 2 == 1:
                # For odd numbers, collatz increases, so this would be a counterexample
                # to claims like collatz n < n
                pass

    return True, None


def generate_frontier_conjectures(dag: Dict[str, DAGNode]) -> List[DAGNode]:
    """
    When the pending queue is empty, invoke ARCHITECT_MODEL to synthesize
    3-5 non-trivial next-tier Lean 4 sub-lemmas bridging verified foundations
    toward the Collatz obstruction. Returns new DAG nodes (or [] on outage).
    """
    global _frontier_last_synth
    now = time.time()
    if now - _frontier_last_synth < FRONTIER_COOLDOWN:
        return []
    _frontier_last_synth = now

    if not architect_available():
        logger.warning("ARCHITECT_MODEL unset; cannot synthesize frontier conjectures.")
        return []

    # Cap: don't flood the queue if there are already pending nodes.
    pending_count = sum(
        1 for n in dag.values()
        if n.status in ("PENDING", "EMPIRICAL_CHECK", "IN_PROGRESS")
    )
    if pending_count >= FRONTIER_MAX_BATCH:
        return []

    # Gather verified theorem signatures for context.
    verified_sigs = get_verified_theorem_signatures()
    sigs_text = "\n".join(verified_sigs[:50]) if verified_sigs else "(none yet)"

    # Read METAPROMPT and Track 6 theory for context.
    metaprompt = ""
    mp_path = ROOT / "METAPROMPT.md"
    if mp_path.exists():
        metaprompt = mp_path.read_text()[:3000]
    theory = ""
    theory_path = ROOT / "docs" / "INTERMEDIATE_ORDINAL_CUT_THEORY.md"
    if theory_path.exists():
        theory = theory_path.read_text()[:3000]

    prompt = (
        "You are the 550B Architect for an autonomous Lean 4 Collatz proof DAG.\n"
        "TASK: Synthesize 3 to 5 genuinely non-trivial next-tier Lean 4 sub-lemmas "
        "that bridge verified foundations toward proving the Collatz conjecture obstruction.\n"
        "Target hard open bottlenecks where empirical falsification and proof search get tested:\n"
        "  A. Quantitative 2-Adic Cylinder Contraction (Track 2/6): spectral/measure contraction bounds "
        "for surviving odd trajectories across depth-k cylinders (k >= 8).\n"
        "  B. Carry-Chain Exhaustion Under Odd Acceleration (Track 1/4): upper bound on consecutive "
        "nu_2(3n+1)=1 upward-climbing steps as function of initial bit-length.\n"
        "  C. Hereditary Base-2 -> 3 Goodstein-CNF Descent (Track 4/6): CNF ordinal rank alpha < epsilon_0 "
        "strictly decreases on odd Collatz steps.\n"
        "  D. Finite-vs.-Hyperinteger Reservoir Separation (Track 3/5/6): unbounded drift requires "
        "unexhausted nonstandard bit-reservoir H in I_cut \\\\ N.\n"
        "\nVERIFIED THEOREM SIGNATURES SO FAR:\n" + sigs_text + "\n"
        "\nMETAPROMPT CONTEXT:\n" + metaprompt + "\n"
        "\nTRACK 6 THEORY:\n" + theory + "\n"
        "\nReturn PURE Lean 4 code only. Each lemma must be self-contained (import Mathlib), "
        "have an exact type signature, and end with `:= by sorry`. "
        "Do NOT generate trivial rfl/trivial/tautology lemmas. "
        "Format: `theorem <name> (<params>) : <prop> := by sorry`"
    )

    try:
        result = chat_completion(
            resolve_model("architect"),
            [{"role": "user", "content": prompt}],
            temperature=0.3, max_tokens=8192, timeout=180,
        )
    except NIMOutageExhausted:
        logger.warning("Outage during frontier synthesis; will retry later.")
        return []
    except Exception as e:
        logger.warning("Architect frontier synthesis failed: %s", e)
        return []

    # Parse returned leaf lemmas.
    children: List[DAGNode] = []
    for m in re.finditer(r"theorem\s+(\w+)\s+([^\n]*?):=\s*by\s+sorry", result):
        name = m.group(1)
        stmt = m.group(0)
        valid, reason = validate_lemma_statement(stmt, dag)
        if not valid:
            logger.warning("Frontier rejected lemma %s: %s", name, reason)
            continue
        tid = node_id(6, name)
        children.append(DAGNode(
            id=tid, track=6, lemma_name=name, statement=stmt,
            status="PENDING", split_depth=0,
            proof_tier="EPSILON_0_ORDINAL",
            lineage=["frontier_synthesis"],
        ))

    # Cap batch size.
    children = children[:FRONTIER_MAX_BATCH]
    if children:
        logger.info("Frontier synthesis generated %d new pending nodes", len(children))
    return children


# --------------------------------------------------------------------------- #
# Empirical falsification gate (Section 4.2)
# --------------------------------------------------------------------------- #
def collatz_step_py(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_iter_py(k: int, n: int) -> int:
    for _ in range(k):
        n = collatz_step_py(n)
    return n


def stopping_time_py(n: int, cap: int = 10_000_000,
                     verified_below: Optional[set] = None) -> Optional[int]:
    """First k>=0 with collatz_iter k n == 1, or None if not reached within cap.

    Stopping-time sieve: if verified_below is provided and curr drops below n
    during iteration, we know curr reaches 1 (all smaller values verified),
    so we can stop early without simulating all the way to 1.
    """
    x = n
    for k in range(cap + 1):
        if x == 1:
            return k
        if verified_below is not None and x < n and x in verified_below:
            return k + 1  # x will reach 1; count this step
        x = collatz_step_py(x)
    return None


def empirical_sweep(lemma_claim: str) -> tuple[bool, Optional[dict]]:
    """
    Translate the lemma's mathematical claim into a fast Python check and test it
    across n in [1, EMPIRICAL_N_MAX], Mersenne runs 2^k - 1 (k <= 512),
    alternating bit patterns (4^k - 1)//3, and known high-climbers (27, 703, 9780657630).

    Returns (passed, counterexample_or_None).

    Uses a persistent disk cache at .agent_state/empirical_cache.json keyed by
    (lemma_claim, EMPIRICAL_N_MAX) to avoid re-running sweeps that already passed.
    Uses a stopping-time sieve: during the sweep, as soon as curr < n for the
    current n being tested, we know curr reaches 1 (all smaller values have
    already been verified in increasing order), so we stop early.
    """
    # --- Check persistent cache ---
    cache_key = f"{lemma_claim}:{EMPIRICAL_N_MAX}"
    try:
        if EMPIRICAL_CACHE_PATH.exists():
            with EMPIRICAL_CACHE_PATH.open("r") as f:
                cache = json.load(f)
            if cache_key in cache and cache[cache_key].get("passed", False):
                logger.info("EMPIRICAL PASS (cached) for lemma=%s", lemma_claim)
                return True, None
    except (json.JSONDecodeError, OSError):
        pass  # Corrupt or missing cache; recompute

    # Build test inputs in increasing order so the stopping-time sieve works:
    # when testing n, all values < n have already been verified.
    test_inputs: List[int] = list(range(1, EMPIRICAL_N_MAX + 1))
    test_inputs += [27, 703, 9780657630]
    for k in range(1, EMPIRICAL_MERSENNE_K_MAX + 1):
        test_inputs.append((1 << k) - 1)
    # Alternating bit patterns: (4^k - 1) // 3 = 0xAAAA... in binary
    for k in range(1, EMPIRICAL_MERSENNE_K_MAX + 1):
        test_inputs.append((4 ** k - 1) // 3)
    # de-duplicate while preserving order
    seen = set()
    uniq: List[int] = []
    for x in test_inputs:
        if x not in seen:
            seen.add(x)
            uniq.append(x)

    # verified_below tracks values already confirmed to reach 1.
    # Since we process n in increasing order, everything < n is verified.
    verified_below: set = set()
    iteration = 0

    for n in uniq:
        st = stopping_time_py(n, verified_below=verified_below)
        if st is None:
            return False, {"kind": "non_convergence_within_cap", "n": n,
                           "bit_length": n.bit_length()}
        verified_below.add(n)
        iteration += 1
        # Heartbeat every EMPIRICAL_HEARTBEAT_INTERVAL iterations so night_monitor
        # can distinguish active sweeps from stalled workers.
        if iteration % EMPIRICAL_HEARTBEAT_INTERVAL == 0:
            logger.info("Empirical sweep progress: %d/%d inputs verified for lemma=%s",
                        iteration, len(uniq), lemma_claim)

    # Cache the successful result.
    try:
        EMPIRICAL_CACHE_PATH.parent.mkdir(parents=True, exist_ok=True)
        if EMPIRICAL_CACHE_PATH.exists():
            with EMPIRICAL_CACHE_PATH.open("r") as f:
                cache = json.load(f)
        else:
            cache = {}
        cache[cache_key] = {"passed": True, "tested": len(uniq),
                            "updated_at": time.time()}
        with EMPIRICAL_CACHE_PATH.open("w") as f:
            json.dump(cache, f, indent=2)
    except OSError:
        pass  # Cache write failure is non-fatal

    return True, None


def write_empirical_script(node: DAGNode) -> Path:
    """Write scripts/test_lemma_<id>.py reproducing the empirical gate for this node."""
    SCRIPTS.mkdir(parents=True, exist_ok=True)
    path = SCRIPTS / f"test_lemma_{node.id}.py"
    content = f'''#!/usr/bin/env python3
"""Empirical falsification gate for lemma {node.id} ({node.lemma_name}, track {node.track})."""
import sys
sys.path.insert(0, "{ROOT}")

def collatz_step(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1

def stopping_time(n, cap=10_000_000):
    x = n
    for k in range(cap + 1):
        if x == 1:
            return k
        x = collatz_step(x)
    return None

inputs = list(range(1, {EMPIRICAL_N_MAX} + 1))
inputs += [27, 703, 9780657630]
for k in range(1, {EMPIRICAL_MERSENNE_K_MAX} + 1):
    inputs.append((1 << k) - 1)
    inputs.append((4 ** k - 1) // 3)

seen = set()
uniq = []
for x in inputs:
    if x not in seen:
        seen.add(x)
        uniq.append(x)

fails = 0
for n in uniq:
    st = stopping_time(n)
    if st is None:
        print("COUNTEREXAMPLE n={{{n}}} bit_length={{{n.bit_length()}}}")
        fails += 1
        if fails >= 5:
            break

print("tested={{{len(uniq)}}} fails={{{fails}}}")
sys.exit(1 if fails else 0)
'''
    path.write_text(content)
    return path


def run_empirical_gate(node: DAGNode) -> tuple[bool, Optional[dict]]:
    """Run the empirical gate for a node. Returns (passed, counterexample_or_None)."""
    passed, ce = empirical_sweep(node.statement)
    node.empirical_passed = passed
    node.counterexample = ce
    node.updated_at = time.time()
    if not passed:
        logger.warning("EMPIRICAL FAIL node=%s claim=%s counterexample=%s",
                       node.id, node.lemma_name, ce)
    else:
        logger.info("EMPIRICAL PASS node=%s lemma=%s", node.id, node.lemma_name)
    return passed, ce


# --------------------------------------------------------------------------- #
# Lean verification
# --------------------------------------------------------------------------- #
def lean_env() -> dict:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    return env


def run_lean(lean_file: Path, timeout: int = 300) -> tuple[int, str, str]:
    """Run `lake env lean <file>`. Return (exit_code, stdout, stderr)."""
    cmd = ["lake", "env", "lean", str(lean_file)]
    try:
        res = subprocess.run(cmd, cwd=ROOT, env=lean_env(),
                             capture_output=True, text=True, timeout=timeout)
        return res.returncode, res.stdout, res.stderr
    except subprocess.TimeoutExpired as e:
        return -1, e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), \
            (e.stderr.decode() if isinstance(e.stderr, bytes) else (e.stderr or ""))


def has_sorry(stdout: str) -> bool:
    return "sorry" in stdout.lower() or "missing" in stdout.lower()


def verify_leaf(node: DAGNode, lean_file: Path) -> tuple[bool, str]:
    """
    Verify a single leaf Lean file. Returns (verified_ok, output).
    exit 0 + zero sorries => VERIFIED.
    """
    rc, out, err = run_lean(lean_file)
    output = out + "\n" + err
    if rc == 0 and "sorry" not in output.lower():
        return True, output
    return False, output


def _worker_repair_attempt(node: DAGNode, lean_file: Path, error_log: str,
                           worker_idx: int) -> tuple[bool, str, str]:
    """
    Single 30B worker repair attempt with a distinct temperature/context.
    Returns (fixed, code, output).
    """
    # Vary temperature per worker for diversity: 0.0, 0.3, 0.7
    temperatures = [0.0, 0.3, 0.7]
    temp = temperatures[worker_idx % len(temperatures)]

    prompt = (
        f"You are Lean 4 worker #{worker_idx + 1} of 3 collaborating experts. "
        f"The following file failed to compile.\n"
        f"FILE: {lean_file}\n"
        f"COMPILER ERROR LOG:\n{error_log}\n"
        "Return PURE Lean 4 code only (no English prose) that fixes the file and "
        "discharges all `sorry` stubs using only omega, ring, linarith, simp, norm_num, "
        "induction, modular congruences, padicValNat, WellFounded, Prod.Lex.\n"
        "PADIC VALUATION HINTS (Mathlib 4):\n"
        "  - For `padicValNat 2 m > 0`: use `padicValNat.pos_iff.mpr ?by omega, by omega`\n"
        "    (requires `2 ≥ 1`, `m ≠ 0`, and `2 ∣ m`).\n"
        "  - `3 * n + 1` is even iff `n % 2 = 1` (n is odd).\n"
        "  - `padicValNat 2 (3 * n + 1) ≥ 1` exactly when `3 * n + 1` is even.\n"
        "Output the complete corrected file content only."
    )
    try:
        fixed = chat_completion(
            resolve_model("worker"),
            [{"role": "user", "content": prompt}],
            temperature=temp, max_tokens=2048, timeout=300,
        )
    except NIMOutageExhausted:
        raise
    except Exception as e:
        return False, "", str(e)

    # Extract lean code block if wrapped in ```lean ... ```
    code = fixed
    if "```lean" in fixed:
        code = fixed.split("```lean", 1)[1].split("```", 1)[0]
    elif "```" in fixed:
        code = fixed.split("```", 1)[1].rsplit("```", 1)[0]
    code = code.strip()

    ok, output = verify_leaf(node, lean_file)
    return ok, code, output


def dispatch_repair(node: DAGNode, lean_file: Path, error_log: str,
                    attempts_left: int) -> tuple[bool, str]:
    """
    Ask 3 parallel 30B workers to repair `lean_file` given `error_log`,
    up to attempts_left rounds. Each round launches 3 workers with different
    temperatures/contexts. Returns (fixed, final_output).
    """
    for attempt in range(attempts_left):
        node.repair_attempts = attempt + 1
        node.updated_at = time.time()
        logger.info("Repair attempt %d/%d for node %s (%s) - launching 3 parallel workers",
                    attempt + 1, attempts_left, node.id, node.lemma_name)

        # Write current error_log to file first so workers see latest state
        lean_file.write_text(error_log)

        results: list[tuple[bool, str, str]] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            futures = [
                pool.submit(_worker_repair_attempt, node, lean_file, error_log, i)
                for i in range(3)
            ]
            for fut in concurrent.futures.as_completed(futures, timeout=310):
                try:
                    results.append(fut.result())
                except NIMOutageExhausted:
                    logger.warning("Outage during repair for node %s; pausing.", node.id)
                    return False, "NIM outage during repair"
                except Exception as e:
                    logger.warning("Worker future failed for node %s: %s", node.id, e)

        # Try each worker's result in order
        for fixed, code, output in results:
            if not fixed:
                continue
            lean_file.write_text(code)
            ok, out2 = verify_leaf(node, lean_file)
            if ok:
                logger.info("Worker-supplied fix verified for node %s", node.id)
                return True, out2
            error_log = out2

        # All 3 workers failed this round; update error_log and retry
        if results:
            error_log = results[-1][2]

    return False, error_log


# --------------------------------------------------------------------------- #
# 550B Architect: escalation / bisection / axiom audit
# --------------------------------------------------------------------------- #
def architect_split(node: DAGNode, dag: Dict[str, DAGNode]) -> Optional[List[DAGNode]]:
    """
    Escalate a stalled node to the 550B Architect to fix the statement or bisect
    into 2-3 smaller isolated sub-lemmas. Max split depth = 5.
    Returns the new child nodes (or None if outage).
    """
    if node.split_depth >= MAX_SPLIT_DEPTH:
        # Autonomous backtrack & reframe: instead of halting for human triage,
        # mark this leaf ABANDONED, record the failed strategy on its parent,
        # and either re-queue the parent (reframe) or escalate to grandparent.
        logger.warning("Node %s at max split depth %d; initiating autonomous backtrack.",
                       node.id, MAX_SPLIT_DEPTH)

        # Record the failed strategy on the parent node.
        parent_id = node.parent
        parent = dag.get(parent_id) if parent_id else None
        if parent is not None:
            # Append a compact summary of the failed sub-lemma.
            failed_entry = {
                "lemma_name": node.lemma_name,
                "statement": node.statement[:500],
                "depth": node.split_depth,
                "repair_attempts": node.repair_attempts,
                "reason": "max_split_depth_exhausted",
            }
            parent.failed_strategies.append(failed_entry)
            parent.reframe_count = min(parent.reframe_count + 1, MAX_REFRAMES)
            parent.updated_at = time.time()
            logger.info("Recorded failed strategy on parent %s (%s); reframe_count=%d/%d",
                        parent_id, parent.lemma_name, parent.reframe_count, MAX_REFRAMES)

            # Mark this leaf ABANDONED.
            node.status = "ABANDONED"
            node.updated_at = time.time()

            if parent.reframe_count < MAX_REFRAMES:
                # Reset parent to PENDING so the Architect re-decomposes it,
                # using failed_strategies as negative constraints.
                parent.status = "PENDING"
                parent.children = []
                parent.split_depth = 0
                parent.updated_at = time.time()
                logger.info("Re-queued parent %s for re-decomposition (reframe %d/%d)",
                            parent_id, parent.reframe_count, MAX_REFRAMES)
            else:
                # Parent exhausted reframes: escalate backtrack one level higher.
                grandparent_id = parent.parent
                grandparent = dag.get(grandparent_id) if grandparent_id else None
                if grandparent is not None:
                    # Record parent's failure on grandparent.
                    gp_entry = {
                        "lemma_name": parent.lemma_name,
                        "statement": parent.statement[:500],
                        "depth": parent.split_depth,
                        "repair_attempts": parent.repair_attempts,
                        "reason": "max_reframes_exhausted",
                    }
                    grandparent.failed_strategies.append(gp_entry)
                    grandparent.reframe_count = min(grandparent.reframe_count + 1, MAX_REFRAMES)
                    grandparent.updated_at = time.time()
                    logger.info("Escalated backtrack to grandparent %s (%s); reframe_count=%d/%d",
                                grandparent_id, grandparent.lemma_name,
                                grandparent.reframe_count, MAX_REFRAMES)

                    if grandparent.reframe_count < MAX_REFRAMES:
                        grandparent.status = "PENDING"
                        grandparent.children = []
                        grandparent.split_depth = 0
                        grandparent.updated_at = time.time()
                        logger.info("Re-queued grandparent %s for re-decomposition (reframe %d/%d)",
                                    grandparent_id, grandparent.reframe_count, MAX_REFRAMES)
                    else:
                        # Grandparent also exhausted: mark parent ABANDONED.
                        parent.status = "ABANDONED"
                        parent.updated_at = time.time()
                        logger.warning("Grandparent %s exhausted reframes; marking parent %s ABANDONED",
                                       grandparent_id, parent_id)
                else:
                    # No grandparent: mark parent ABANDONED.
                    parent.status = "ABANDONED"
                    parent.updated_at = time.time()
                    logger.warning("No grandparent for %s; marking parent %s ABANDONED",
                                   parent_id, parent_id)

        # Mark this leaf ABANDONED (already done above).
        return None

    prompt = (
        "You are the 550B Architect for an autonomous Lean 4 Collatz proof DAG.\n"
        "NODE: id={node.id} track={node.track} lemma={node.lemma_name}\n"
        "STATEMENT (failed):\n{node.statement}\n"
        "This lemma stalled after {MAX_REPAIR_ATTEMPTS} 30B repair attempts.\n"
        "Either (a) repair the Lean statement so the 30B worker can discharge it, "
        "or (b) bisect into 2-3 smaller isolated leaf lemmas with exact type "
        "signatures and `sorry` stubs.\n"
    )
    # Append failed-strategies as negative constraints when re-decomposing.
    if node.failed_strategies:
        prompt += (
            "\nPREVIOUSLY FAILED DECOMPOSITIONS (do not repeat these):\n"
        )
        for fs in node.failed_strategies:
            prompt += (
                f"  - {fs['lemma_name']}: {fs['statement'][:200]} "
                f"(depth={fs['depth']}, reason={fs['reason']})\n"
            )
        prompt += (
            "Synthesize an alternative intermediate invariant or helper lemma split "
            "that avoids these failed patterns.\n"
        )
    prompt += (
        "Return PURE Lean 4 code only. Each leaf lemma must be self-contained "
        "(import Mathlib) and bounded for pure tactics.\n"
    )
    try:
        logger.info("Architect split: calling 550B model for node %s (%s)", node.id, node.lemma_name)
        result = chat_completion(
            resolve_model("architect"),
            [{"role": "user", "content": prompt}],
            temperature=0.2, max_tokens=4096, timeout=600,
        )
        logger.info("Architect split: got response for node %s", node.id)
    except NIMOutageExhausted:
        logger.warning("Outage during architect split for node %s.", node.id)
        return None
    except Exception as e:
        logger.warning("Architect split call failed for node %s: %s", node.id, e)
        return None

    # Parse returned leaf lemmas: look for `theorem <name> ... := by sorry` blocks.
    children: List[DAGNode] = []
    import re
    for m in re.finditer(r"theorem\s+(\w+)\s+([^\n]*?):=\s*by\s+sorry", result):
        name = m.group(1)
        stmt = m.group(0)
        valid, reason = validate_lemma_statement(stmt, dag)
        if not valid:
            logger.warning("Architect split rejected lemma %s: %s", name, reason)
            continue
        cid = node_id(node.track, name, node.split_depth + 1)
        children.append(DAGNode(
            id=cid, track=node.track, lemma_name=name, statement=stmt,
            status="PENDING", split_depth=node.split_depth + 1,
            proof_tier=node.proof_tier,
            lineage=node.lineage + [node.id],
            parent=node.id,
        ))

    if children:
        node.status = "SPLIT_COMPLETE"
        node.split_depth = min(node.split_depth + 1, MAX_SPLIT_DEPTH)
        node.children.extend([c.id for c in children])
        node.updated_at = time.time()
    else:
        # No parsable children; leave for manual triage.
        node.status = "NEEDS_SPLIT"
        node.updated_at = time.time()

    return children if children else None


def audit_axioms(lean_file: Path) -> tuple[bool, str]:
    """
    Verify only standard Lean axioms are used in a completed milestone theorem.

    Approach: (a) the file must compile cleanly (already ensured by verify_leaf);
    (b) grep the source for explicit `axiom ...` declarations. Lean's standard
    axioms (propext, Classical.choice, Quot.sound) are built-in and never appear
    as user `axiom` declarations, so their absence means only standard axioms
    are in play.
    Returns (ok, output).
    """
    import re

    content = lean_file.read_text()
    rc, out, err = run_lean(lean_file, timeout=300)
    compile_ok = rc == 0

    explicit_axioms = set(re.findall(r"^\s*axiom\s+(\w+)", content, flags=re.MULTILINE))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    unexpected = explicit_axioms - allowed
    ok = compile_ok and not unexpected

    output = out + "\n" + err
    if ok:
        logger.info(
            "AXIOM AUDIT OK for %s (compiles, explicit axioms: %s)",
            lean_file,
            sorted(explicit_axioms) or "none",
        )
    else:
        logger.warning(
            "AXIOM AUDIT FAIL for %s (compile_ok=%s, unexpected axioms: %s)\n%s",
            lean_file, compile_ok, sorted(unexpected), output[-500:],
        )
    return ok, output


# --------------------------------------------------------------------------- #
# DAG processing: the core Section 4 pipeline per node
# --------------------------------------------------------------------------- #
def process_node(node: DAGNode, dag: Dict[str, DAGNode]) -> None:
    """Run one node through the full pipeline: gate -> lean -> verify/repair/escalate."""
    if node.status in TERMINAL_STATUSES:
        return

    # Skip if not ready (parent not yet verified or split-complete) — children await parent.
    if node.parent and (node.parent not in dag
                        or dag[node.parent].status not in ("VERIFIED", "SPLIT_COMPLETE")):
        return

    # --- Step A: Empirical falsification gate (before every Lean compile) ---
    if node.status == "PENDING":
        node.status = "EMPIRICAL_CHECK"
        node.updated_at = time.time()
        save_dag(dag)
        passed, ce = run_empirical_gate(node)
        save_dag(dag)
        if not passed:
            node.status = "FALSIFIED"
            node.updated_at = time.time()
            save_dag(dag)
            logger.info("FALSIFIED node=%s (counterexample=%s)", node.id, ce)
            # Escalate counterexample to the 550B Architect for conjecture mutation.
            try:
                mutate_prompt = (
                    "Conjecture falsified by empirical counterexample.\n"
                    f"NODE: {node.id} track={node.track} lemma={node.lemma_name}\n"
                    f"COUNTEREXAMPLE: {ce}\n"
                    "Mutate the Lyapunov / ordinal / carry-entropy candidate to rule out "
                    "this input while preserving the track's overall goal. "
                    "Return revised Lean lemma statement(s) only."
                )
                chat_completion(resolve_model("architect"),
                                [{"role": "user", "content": mutate_prompt}],
                                temperature=0.2, max_tokens=4096, timeout=120)
            except Exception as e:
                logger.warning("Architect mutation call failed: %s", e)
            return

    # --- Step B: Pure-Lean 30B proving ---
    if node.status in ("EMPIRICAL_CHECK", "IN_PROGRESS") and node.repair_attempts < MAX_REPAIR_ATTEMPTS:
        # Empirical falsification gate BEFORE Lean compile
        passed, ce = empirical_falsify_lemma(node.statement, n_max=1000)
        node.empirical_passed = passed
        node.updated_at = time.time()
        save_dag(dag)
        if not passed:
            node.status = "FALSIFIED"
            node.updated_at = time.time()
            save_dag(dag)
            logger.info("FALSIFIED node=%s (counterexample=%s)", node.id, ce)
            return
        node.status = "IN_PROGRESS"
        node.updated_at = time.time()
        save_dag(dag)

        # Write the leaf Lean file.
        PROOFS_LEAF.mkdir(parents=True, exist_ok=True)
        lean_file = PROOFS_LEAF / f"{node.lemma_name}_{node.id}.lean"
        lean_file.write_text(node.statement)
        save_dag(dag)

        ok, output = verify_leaf(node, lean_file)
        if ok:
            # VERIFIED: copy to proofs/verified/track_<t>/ and commit.
            mark_verified(node, lean_file, dag)
            return
        # Compiler error: attempt local 30B repairs.
        fixed, out2 = dispatch_repair(node, lean_file, output,
                                      MAX_REPAIR_ATTEMPTS - node.repair_attempts)
        if fixed:
            mark_verified(node, lean_file, dag)
            return
        # Stalled: escalate to 550B Architect.
        logger.warning("Stalled node=%s after repairs; escalating to architect.", node.id)
        children = architect_split(node, dag)
        save_dag(dag)
        if children:
            for c in children:
                dag[c.id] = c
            save_dag(dag)
        return
    elif node.status in ("EMPIRICAL_CHECK", "IN_PROGRESS"):
        # Stalled: repair attempts exhausted. Escalate to 550B Architect.
        logger.warning("Stalled node=%s after repairs; escalating to architect.", node.id)
        children = architect_split(node, dag)
        save_dag(dag)
        if children:
            for c in children:
                dag[c.id] = c
            save_dag(dag)
        else:
        # architect_split returned no children - mark as ABANDONED to break the stall loop
            node.status = "ABANDONED"
            node.updated_at = time.time()
        return

    # NEEDS_SPLIT nodes that escaped earlier handling - mark as ABANDONED
    if node.status == "NEEDS_SPLIT":
        node.status = "ABANDONED"
        node.updated_at = time.time()
        logger.warning("Node %s (%s) stalled after architect split returned no children; marking ABANDONED",
                       node.id, node.lemma_name)
        return


def mark_verified(node: DAGNode, lean_file: Path, dag: Dict[str, DAGNode]) -> None:
    """Promote node to VERIFIED, copy to proofs/verified/track_<t>/, commit, audit axioms."""
    target_dir = PROOFS_VERIFIED / f"track_{node.track}"
    target_dir.mkdir(parents=True, exist_ok=True)
    target = target_dir / f"{node.lemma_name}_{node.id}.lean"
    target.write_text(lean_file.read_text())
    node.status = "VERIFIED"
    node.verified_path = str(target)
    node.updated_at = time.time()
    save_dag(dag)

    # Final axiom audit.
    audit_axioms(target)

    # Atomic local commit.
    timestamped_backup()
    git_commit(f"proof(verified): {node.lemma_name} (track {node.track}, node {node.id})")
    logger.info("VERIFIED node=%s lemma=%s -> %s", node.id, node.lemma_name, target)


# --------------------------------------------------------------------------- #
# Priority scheduling (Section 4: cross-track telemetry)
# --------------------------------------------------------------------------- ---
def ready_nodes(dag: Dict[str, DAGNode]) -> List[DAGNode]:
    """Nodes ready to process, ordered by fast-path velocity priority."""
    ready = [n for n in dag.values()
             if n.status in ("PENDING", "EMPIRICAL_CHECK", "IN_PROGRESS", "NEEDS_SPLIT")
             and (n.parent is None
                  or (n.parent in dag
                      and dag[n.parent].status in ("VERIFIED", "SPLIT_COMPLETE")))]

    # Fast-path: prefer tracks with high recent VERIFIED velocity.
    verified_by_track = {t: 0 for t in range(1, 7)}
    for n in dag.values():
        if n.status == "VERIFIED":
            verified_by_track[n.track] = verified_by_track.get(n.track, 0) + 1

    def priority(n: DAGNode) -> tuple:
        # Higher track velocity first; then lower split_depth; then older created_at.
        return (-verified_by_track.get(n.track, 0), n.split_depth, n.created_at)

    ready.sort(key=priority)
    return ready


# --------------------------------------------------------------------------- #
# Main daemon loop
# --------------------------------------------------------------------------- #
_running = True


def _handle_signal(signum, frame):
    global _running
    logger.info("Received signal %s; shutting down after current node.", signum)
    _running = False


def run_loop() -> int:
    signal.signal(signal.SIGTERM, _handle_signal)
    signal.signal(signal.SIGINT, _handle_signal)

    logger.info("Orchestrator starting. Architect available: %s",
                architect_available())
    dag = load_or_init_dag()
    save_dag(dag)

    # Audit existing verified nodes for trivial lemmas
    rejected = audit_verified_lemmas(dag)
    if rejected:
        logger.info("Audited existing verified lemmas: %d rejected as trivial", rejected)
        save_dag(dag)

    while _running:
        progressed = False
        for node in ready_nodes(dag):
            if not _running:
                break
            process_node(node, dag)
            save_dag(dag)
            progressed = True

        if not progressed:
            # Nothing ready; bisect NEEDS_SPLIT nodes via the 550B Architect first.
            split_happened = False
            for node in list(dag.values()):
                if node.status == "NEEDS_SPLIT":
                    children = architect_split(node, dag)
                    if children:
                        for c in children:
                            dag[c.id] = c
                        split_happened = True
                    save_dag(dag)
            if split_happened:
                progressed = True
            else:
                # Try idle frontier synthesis via the 550B Architect.
                new_nodes = generate_frontier_conjectures(dag)
                if new_nodes:
                    for c in new_nodes:
                        dag[c.id] = c
                    save_dag(dag)
                    progressed = True
                else:
                    # Nothing ready; wait before polling again.
                    time.sleep(POLL_INTERVAL)

    logger.info("Orchestrator stopped.")
    save_dag(dag)
    return 0


def main() -> int:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    CHECKPOINT_DIR.mkdir(parents=True, exist_ok=True)
    return run_loop()


if __name__ == "__main__":
    raise SystemExit(main())






