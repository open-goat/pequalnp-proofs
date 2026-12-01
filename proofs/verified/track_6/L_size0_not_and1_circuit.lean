-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide AND of 1 bit
-- Size-0: no gates, output is one input wire or false
-- AND_1 = x[0]; size-0 circuit returns x[0] or false
-- AND_1 = x[0] when output = x[0], so size-0 CAN decide AND_1
-- But AND_1(x) = ¬x[0] ≠ x[0] when x = false (NOT(x[0]) = true, x[0] = false)
-- AND_1(x) ≠ false when x = true (AND_1(true) = true, false ≠ true)
-- Actually AND of one input IS just x[0], so size-0 CAN decide it
-- But NOT(AND_1) = ¬x[0] cannot be decided by size-0
-- NOT(x[0]) ≠ x[0] for all x; NOT(x[0]) ≠ false when x=false

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_not_and1_circuit_aux

lemma size0_not_and1 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 1
  · -- output < 1 means output = 0, circuit returns x[0]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: circuit returns false (getD out of bounds)
    -- NOT(false) = true, circuit = false ✗
    intro h₃
    have h₄ := h₃ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_not_and1_circuit_aux

theorem PEqualNP.Outside.L_size0_not_and1_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ ¬x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_not_and1_circuit_aux.size0_not_and1 C hsize
