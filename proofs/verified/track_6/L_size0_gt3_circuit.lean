-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide GT of 3 bits
-- Size-0: no gates, output is one input wire or false
-- GT_3 depends on all 3 input bits; size-0 circuit depends on at most 1 bit

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_gt2_circuit_aux

lemma size0_not_gt3 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 3
  · -- output < 2: circuit returns x[output]
    have h₄ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
    rcases h₄ with (rfl | rfl | rfl)
    · intro h₄
      have h₅ := h₅ [true, true, false] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₄
      have h₅ := h₄ [true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 2: circuit returns false (getD out of bounds)
    -- x[0] > x[1] ∧ x[1] > x[2] for [true,true,true] = true, circuit = false ✗
    intro h₃
    have h₄ := h₃ [true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_gt2_circuit_aux

theorem PEqualNP.Outside.L_size0_gt3_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_gt2_circuit_aux.size0_not_gt2 C hsize
