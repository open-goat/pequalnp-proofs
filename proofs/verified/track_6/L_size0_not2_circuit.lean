-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide NOT of 2 bits
-- Size-0: no gates, output is one input wire or false
-- NOT_2 = x[0] = ¬x[0] depends on 1 bit but it's a different function than x[0]
-- Size-0 circuit returns x[0] or false, neither equals NOT(x[0]) for all inputs

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_not2_circuit_aux

lemma size0_not_ne2 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 = ¬x.1}) 2 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 2
  · -- output < 2: circuit returns x[output]
    have h₄ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₄ with (rfl | rfl)
    · intro h₅
      have h₆ := h₅ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · intro h₃
    have h₄ := h₃ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_ne2_circuit_aux

theorem PEqualNP.Outside.L_size0_ne2_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_ne2_circuit_aux.size0_not_ne2 C hsize
