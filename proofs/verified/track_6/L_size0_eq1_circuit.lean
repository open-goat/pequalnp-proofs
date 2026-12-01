-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide EQ of 1 bit
-- Size-0: no gates, output is one input wire or false
-- EQ_1(x) = x[0]; size-0 circuit returns x[0] or false
-- EQ_1(x) = x[0] matches x[0], but NOT(x[0]) ≠ x[0]

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_eq1_circuit_aux

lemma size0_not_eq1 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 1
  · -- output < 2: circuit returns x[output]
    have h₄ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ [false] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ 1: circuit returns false (getD out of bounds)
    -- x[0] = false, x[0]≤x[1] ... wait this is size 1 so just x[0]
    -- x[0] for [false] = false, circuit = false ✓ match
    -- x[0] for [true] = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [true] (by norm_num) (by simp [List.cons_val_zero])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_eq1_circuit_aux

theorem PEqualNP.Outside.L_size0_eq1_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 1 ∧ x.0}) 1 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_eq1_circuit_aux.size0_not_eq1 C hsize
