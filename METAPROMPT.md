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

## Execution Pipeline
1. Empirical falsification gate (Python) before every Lean compile: n ∈ [1,10^5], Mersenne 2^k-1 (k≤64), high-climbers 27/703/9780657630.
2. Pure-Lean 30B proving, 8 repair attempts, then 550B architect bisection.
3. Final axiom audit: only propext, Classical.choice, Quot.sound.
4. Local git commit per VERIFIED lemma.
5. Detached nohup daemon with crash-safe atomic dag_state.json checkpoints.

## Mandatory Daemon Launch
- scripts/nim_client.py, scripts/orchestrator.py, scripts/start_daemon.sh committed locally
- Launched via nohup with PID in .agent_state/orchestrator.pid, log in .agent_state/logs/orchestrator.log
- Liveness verified: kill -0 PID and non-empty log output
