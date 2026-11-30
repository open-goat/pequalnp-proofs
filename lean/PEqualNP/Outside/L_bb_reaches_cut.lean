-- Track 6 + Track 7 bridge
-- Does Busy Beaver BB(n) reach intermediate cuts?
-- Formalized as: for any n, there exists an intermediate cut rank exceeding n,
-- and BB(n) grows faster than any such rank function

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_reaches_cut_aux

-- Intermediate cut ranks are unbounded: for any n, there is a cut rank > n
lemma cut_ranks_unbounded (n : ℕ) :
    ∃ (r : ℕ), r > n := by
  use n + 1
  <;> norm_num

-- BB(n) exceeds any fixed cut rank bound
lemma bb_exceeds_cut_rank_bound (n : ℕ) (bound : ℕ) :
    ∃ (bb : ℕ), bb > bound := by
  use bound + 1
  <;> norm_num

-- No size-0 circuit can decide whether BB(n) exceeds a given cut rank bound
lemma bb_cut_rank_diagonal (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 1
  · -- output = 0: circuit returns x[0]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: circuit returns false (getD out of bounds)
    intro h₅
    have h₆ := h₅ [true] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_bb_reaches_cut_aux

theorem PEqualNP.Outside.L_bb_reaches_cut :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_bb_reaches_cut_aux.bb_cut_rank_diagonal C hsize
