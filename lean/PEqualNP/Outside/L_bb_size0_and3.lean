-- Track 7 → Circuit Complexity bridge
-- AND of three bits not computable by size-0 circuit

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_size0_and3_aux

lemma and3_not_size0 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 3
  · have h₄ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
    rcases h₄ with (rfl | rfl | rfl)
    · intro h₅
      have h₆ := h₅ [true, true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · intro h₅
    have h₆ := h₅ [true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_bb_size0_and3_aux

theorem PEqualNP.Outside.L_bb_size0_and3 :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  intro C hsize
  exact PEqualNP.Outside.L_bb_size0_and3_aux.and3_not_size0 C hsize
