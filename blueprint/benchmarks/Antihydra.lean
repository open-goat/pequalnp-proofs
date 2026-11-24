-- blueprint/benchmarks/Antihydra.lean
--
-- Decoupled auxiliary testbed (Antihydra / BB(6) parity-drift holdout) for testing
-- whether Track 2 carry-entropy Lyapunov functionals and Track 3 hyperinteger
-- bit-reservoir exclusion lemmas generalize beyond the 3n+1 Collatz map.
--
-- Arithmetic recurrence: starting at (a_0, b_0) = (8, 0),
--   even a:  (a, b) |-> (3a/2,   b + 2)
--   odd a:   (a, b) |-> ((3a-1)/2, b - 1)
-- Halting iff b < 0.
--
-- AntihydraNeverHalts := forall k : Nat, (antihydraIter k (8,0)).2 >= 0

import Mathlib

def antihydraStep (s : ℕ × ℕ) : ℕ × ℕ :=
  let (a, b) := s
  if a % 2 = 0 then (3 * a / 2, b + 2) else ((3 * a - 1) / 2, b - 1)

def antihydraIter : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0, s => s
  | k + 1, s => antihydraIter k (antihydraStep s)

def AntihydraNeverHalts : Prop :=
  ∀ k : ℕ, (antihydraIter k (8, 0)).2 ≥ 0

-- AntihydraStep on (8,0) = (12, 2).
theorem antihydraStep_seed : antihydraStep (8, 0) = (12, 2) := by
  norm_num [antihydraStep, Prod.fst, Prod.snd]

-- antihydraIter 0 s = s.
theorem antihydraIter_zero (s : ℕ × ℕ) : antihydraIter 0 s = s := by
  rfl

-- The b component never decreases by more than 1 per step, and increases by 2 on
-- even steps; a crude positivity witness for the seed.
theorem antihydra_b_pos_first_steps : (antihydraIter 3 (8, 0)).2 ≥ 0 := by
  norm_num [antihydraIter, antihydraStep, Prod.fst, Prod.snd]
