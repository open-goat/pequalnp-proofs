-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide AND of 4 bits AND additional constraint
-- Size-0: no gates, output is one input wire or false
-- This is a slightly more complex statement that still requires tracking multiple bits

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_gt2_circuit_aux

lemma size0_not_gt2 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ ¬x.2}) 3 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 3
  · have h₄ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
    rcases h₄ with (rfl | rfl | rfl)
    · intro h₄
      have h₅ := h₅ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₄
      have h₅ := h₅ [true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₄
      have h₅ := h₄ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · intro h₃
    have h₄ := h₃ [true, true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_gt2_circuit_aux

theorem PEqualNP.Outside.L_size0_gt2_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ ¬x.2}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_gt2_circuit_aux.size0_not_gt2 C hsize
