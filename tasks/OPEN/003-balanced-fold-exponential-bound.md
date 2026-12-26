# [AI-TASK 003] Balanced fold: exponential size bound tightening

## Problem
Balancing a list of `L` formulas by pairwise XOR-folding takes `ceil(log2 L)` rounds. Round k has a size budget `D_k` with the invariant `D_{k+1} <= 2*D_k` (using a per-round bound `sum(out) <= 2*sum(in) + 5*len`).

Current bound: `final size <= ((S0 + 5*L) + 1) * 2^(L+2)`.

## Task
Prove the bound, or (better) derive a tighter valid bound (the `2^(L+2)` factor looks loose vs. `2^(ceil(log2 L)+2)` — check whether the accounting supports it).

## Acceptance
- Rigorous proof or a counterexample; exact arithmetic for the constants; Lean 4 welcome.
