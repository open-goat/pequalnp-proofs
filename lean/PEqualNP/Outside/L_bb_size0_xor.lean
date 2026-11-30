-- Track 7 → Circuit Complexity bridge
-- XOR of two bits not computable by size-0 circuit (diagonalization)

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_size0_xor_aux

lemma xor_not_size0 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 2
  · have h₄ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₄ with (rfl | rfl)
    · intro h₅
      have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [false, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · intro h₅
    have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_bb_size0_xor_aux

theorem PEqualNP.Outside.L_bb_size0_xor :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_bb_size0_xor_aux.xor_not_size0 C hsize
