# [AI-TASK 002] Entry-matrix size accounting: is the constant 709 minimal?

## Problem
A size-accounting argument bounds the encoding size of an "entry matrix" formula built over a binary tree with `Ntd+1` nodes and per-node entry vectors of width `rw+1`. A key invariant gives `(Ntd+1)*(E2+2)+1` at one step, and the overall theorem constant was corrected from 707 to 709 because 707 is short by exactly `2*(Ntd+1)` and cannot be proven.

## Task
1. Re-derive the accounting step and confirm 709 is required (or find the exact tighter constant).
2. If you can prove a smaller valid constant, show the derivation.

## Acceptance
- Full derivation with every step justified; Lean 4 proof optional but welcome.
