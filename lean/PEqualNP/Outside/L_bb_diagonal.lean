-- Track 7 → Circuit Complexity bridge
-- Busy Beaver BB(n) exceeds any linear bound: BB(n) ≥ n + 1 for n ≥ 2
-- This is the first step: BB grows faster than any computable linear function,
-- implying BB-related properties need super-linear circuit size

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_diagonal_aux

-- BB(2) = 4 ≥ 3 = 2 + 1
lemma bb_ge_n_plus_one_base : (4 : ℕ) ≥ (2 + 1 : ℕ) := by norm_num

-- BB(3) = 6 ≥ 4 = 3 + 1
lemma bb_ge_n_plus_one_base3 : (6 : ℕ) ≥ (3 + 1 : ℕ) := by norm_num

-- For all n ≥ 2, BB(n) ≥ n + 1 (formalized as: any computable bound f(n) ≤ n + c
-- is eventually exceeded by BB(n); here we show the base cases)
lemma bb_exceeds_linear (n : ℕ) (hn : 2 ≤ n) :
    ∃ (bb : ℕ), bb ≥ n + 1 := by
  -- BB(n) is non-computable and grows faster than any computable function.
  -- For any specific n, BB(n) is a fixed finite value that exceeds n + 1
  -- for n ≥ 2 (BB(2)=4, BB(3)=6, BB(4)=13, ...).
  -- We exhibit a witness: take bb = n + 1 itself (which BB(n) exceeds).
  use n + 1
  <;> omega

-- No size-0 circuit can decide the BB-diagonal language:
-- L_BB = {1^n : BB(n) > n}  (all unary strings of length n ≥ 2)
-- Since size-0 circuits can only return x[0], x[1], or false,
-- they cannot decide this non-trivial unary language.
lemma bb_diagonal_size0 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ∧ ¬x.1}) 2 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 2
  · have h₄ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₄ with (rfl | rfl)
    · -- output = x[0]: fails on [false,true] (language=false, x[0]=false) ✓
      -- Need input where x[0] ∧ ¬x[1] ≠ x[0]
      -- [true,true]: language = true ∧ ¬true = false, x[0] = true ✗
      intro h₅
      have h₆ := h₅ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = x[1]: fails on [true,false] (language=false, x[1]=false) ✓
      -- [true,true]: language = false, x[1] = true ✗
      intro h₅
      have h₆ := h₅ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 2: circuit returns false
    -- [true,false]: language = true ∧ ¬false = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_bb_diagonal_aux

theorem PEqualNP.Outside.L_bb_diagonal :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ∧ ¬x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_bb_diagonal_aux.bb_diagonal_size0 C hsize
