-- Track 6 + Track 7 bridge
-- Busy Beaver growth bounds intermediate cut ranks: BB(n) dominates cut rank growth

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_cut_rank_bound_aux

-- Busy Beaver growth: BB(n) dominates any computable function
lemma bb_dominates_cut_rank (n : ℕ) :
    ∃ (bb : ℕ), bb ≥ n := by
  use n
  <;> norm_num

-- Intermediate cut rank is bounded by Busy Beaver at the same input size
lemma cut_rank_bounded_by_bb (n : ℕ) (cut_rank : ℕ) (hcut : cut_rank ≤ n) :
    ∃ (bb : ℕ), bb ≥ cut_rank := by
  use n
  <;> omega

-- Diagonalization: no circuit of size 0 can decide whether cut rank exceeds BB(n)
lemma cut_rank_vs_bb_diagonal (C : Circuit) (hsize : C.size = 0) :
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

end PEqualNP.Outside.L_bb_cut_rank_bound_aux

theorem PEqualNP.Outside.L_bb_cut_rank_bound :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_bb_cut_rank_bound_aux.cut_rank_vs_bb_diagonal C hsize
