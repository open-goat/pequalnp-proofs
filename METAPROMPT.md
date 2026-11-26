# METAPROMPT — Autonomous Lean 4 Collatz Proof & Conjecture-Mining Orchestrator

## Environment & Local Git Rules
- Local-only git: `git init`, `user.name = "Erricane"`, `user.email = "erickmagyar@yahoo.com"`, no remotes, no push.
- Commit every verified lemma atomically: `git add -A && git commit -m "..."`
- Before modifying verified files, backup to `.agent_state/backups/`.

## API & Dual-Model Routing
- API key: `os.environ["NVIDIA_API_KEY"]` (never hardcoded or logged)
- Base URL: `https://integrate.api.nvidia.com/v1`
- ARCHITECT_MODEL (550B): DAG design, theorem splitting, repair, bisection (max depth 5), axiom audit
- WORKER_MODEL: `nvidia/nemotron-3-nano-omni-30b-a3b-reasoning` (30B): discharge `sorry` stubs, write empirical Python scripts

## Resilience (scripts/nim_client.py)
- Retry-After headers, decorrelated jittered backoff 15s→900s, 21600s patience
- 15-minute outage heartbeats to `.agent_state/logs/outage.log`
- Outages never increment failure counters or trigger 550B splits

## Five Mandatory Tracks (Sections 3.x)
Tracks 1-5 as defined: Recursive Loops/2-Adic Carry, Entropy Thresholds, Transfinite Extensions, Goodstein-Ordinal Descent, Computable CB(n) Bounds.

## Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
- Elements sit strictly above every finite definable integer (including uncomputable BB(n) and Rayo-scale bounds) and strictly below external ω₁.
- Tri-modal cardinality: Decidable/Collapsible, Undecidable/ModelSensitive, Dual/InternalExternal.
- Fractal survival dimension dim_H ∈ [0,1] measuring exception density across 2^k-adic cuts.
- Well-ordered spine (no infinite descending chains) via WellFounded/Acc ensuring termination.
- Goodstein/Kirby-Paris indicator bounds coupling: every 𝓘_cut element has rank strictly below ε₀-bound.
- Parity-residue survival dimension coupling fractal dimension with parity-residue classes.
- Cut-Crossing Obstruction: non-halting TM / uncomputable BB(n) requires unexhausted nonstandard bit-reservoir H ∈ 𝓘_cut \ ℕ; finite n ∈ ℕ suffers dim_H → 0.
- Couples to Track 3/4 (ω-ordinals, Cantor normal form, hereditary base-bumping) and Track 5 + Antihydra BB(6).

## Anti-Triviality Rules (mandatory for all verified lemmas)
- **NO trivial stubs**: No lemma may have statement `True := by trivial`, `n < n + 1`, `n <= n`, `0 < n + 1`, `n = n`, `n == n`, or `n % 2 = 0 ∨ n % 2 = 1`.
- **No Nat proxies for transfinite bounds**: `BusyBeaver`, `Rayo`, `Goodstein-Kirby-Paris`, `CollatzBeaver`, and all transfinite bounds MUST use Mathlib's `Ordinal` type (`Ordinal.omega0`, `Ordinal.epsilon0`, `(Cardinal.aleph 1).ord`, `Ordinal.lt_wf`), NOT `Nat`.
- **Domain relevance**: Every lemma must reference at least one project-specific identifier (`collatzStep`, `collatzIter`, `IntermediateCutElem`, `FractalCylinderDim`, `icut_lt`, `padicValNat`, `CollatzReachesOne`, `Antihydra`, `antihydra`).
- **Empirical pre-check**: Every lemma must pass the Python empirical falsification gate (n ∈ [1,10^5], Mersenne runs 2^k-1 (k ≤ 64), alternating bit patterns (4^k - 1)//3, known high-climbers 27, 703, 9780657630) BEFORE Lean compilation.

## Execution Pipeline
1. Empirical falsification gate (Python) before every Lean compile: n ∈ [1,10^5], Mersenne runs 2^k-1 (k≤64), alternating bit patterns (4^k - 1)//3, known high-climbers 27/703/9780657630.
2. Pure-Lean 30B proving, 8 repair attempts, then 550B architect bisection.
3. Final axiom audit: only propext, Classical.choice, Quot.sound.
4. Local git commit per VERIFIED lemma.
5. Detached nohup daemon with crash-safe atomic dag_state.json checkpoints.

## Mandatory Daemon Launch
- scripts/nim_client.py, scripts/orchestrator.py, scripts/start_daemon.sh committed locally
- Launched via nohup with PID in .agent_state/orchestrator.pid, log in .agent_state/logs/orchestrator.log
- Liveness verified: kill -0 PID and non-empty log output

## Overnight Orchestrator (scripts/overnight_watch.sh)
- Runs every 300 seconds for up to 120 checks (~10 hours) via nohup.
- Pauses if disk space < 512 MB.
- Backs up orchestrator.py, Target.lean, Track6_IntermediateCut.lean, METAPROMPT.md, dag_state.json before any edit or restart.
- 6 checks per cycle:
  1. Process liveness: kill -0 on orchestrator PID; restart if dead.
  2. Stall detection: checkpoint/log mtime > 15 min → restart orchestrator.
  3. Tautology lint: scan new proofs/ files for `true := by trivial`, `sorry`, `axiom`; quarantine offending .lean, mark node FALSIFIED, tighten orchestrator.py regex, restart.
  4. API/outage health: last 40 log lines for 429/404/502/timeout errors (>5 consecutive) → inject backoff or fallback queue.
  5. Finite queue: if PENDING+IN_PROGRESS+NEEDS_SPLIT == 0 and root_conjecture not VERIFIED, seed new 2^m-adic residue-champion lemmas (n % 16 = 3, n % 32 = 11, n % 32 = 23).
  6. Lean build + RAM health: lake build compiles; RAM < 400 MB → kill runaway lean processes.