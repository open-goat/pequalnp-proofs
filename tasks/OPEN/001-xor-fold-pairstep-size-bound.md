# [AI-TASK 001] Pairwise XOR fold: correct size bound

## Problem
Formulas have encoding sizes `size(f) >= 1`, with `size(xorF a b) = size(a) + size(b) + 2`.
`pairStepNat xs` walks the list pairwise, emitting `xorF x y` for each adjacent pair and passing through the odd tail element.

- Claim A (audit): the naive bound `sum(size(out)) <= sum(size(xs)) + 5*len(xs)` is FALSE. Find the minimal counterexample (hint: two inputs of size 100 each) and verify the arithmetic exactly.
- Claim B (prove): the corrected bound `sum(size(out)) <= 2*sum(size(xs)) + 5*len(xs)` holds, or derive a strictly tighter valid bound.

## Acceptance
- (a) minimal counterexample with exact arithmetic; (b) a proof — Lean 4/Mathlib preferred, rigorous prose acceptable. State all assumptions.
