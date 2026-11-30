-- Track 6 → Circuit Complexity bridge
-- Deciding intermediate cut zero membership requires a NOT gate (circuit size ≥ 1)
-- Cut zero: rank 0, decidableCollapsible mode, dimH 0 — encoded as a single false bit

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cut_zero_membership_aux

lemma cut_zero_requires_not_gate (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 1
  · -- output = 0: circuit returns x[0], but we need ¬x[0]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: circuit returns false (getD out of bounds), but we need true for [false]
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_cut_zero_membership_aux

theorem PEqualNP.Outside.L_cut_zero_membership :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_cut_zero_membership_aux.cut_zero_requires_not_gate C hsize
