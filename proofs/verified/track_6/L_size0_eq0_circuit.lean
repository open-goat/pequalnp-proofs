-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide EQ of 0 bits (always true)
-- Size-0: no gates, output is one input wire or false
-- EQ_0 = true (vacuously true for empty input); size-0 circuit returns x[0] or false

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_eq2_circuit_aux

lemma size0_not_eq0 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 0 ∧ x.0 = x.0}) 0 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 0
  · -- output < 0 is impossible
    exfalso
    linarith
  · -- output ≥ 0: circuit returns x[output] where output ≥ 0
    -- But x.length = 0, so there's no valid index
    -- Actually output ≥ 0 means output ≥ length of x, so getD returns false
    -- EQ_0([]) = true (vacuously true), circuit returns false ✗
    intro h₄
    -- x = [] (empty list)
    have h₅ : C.output ≥ 0 := by
      -- C.output ≥ 2 since C.output < 2 is false
      omega
    -- Evaluate the circuit on empty input
    have h₆ := h₃ [] (by simp [List.length_nil]) (by intro i hi; simp_all)
    -- collatzStep takes n : ℕ and h : n % 2 = 1, but here we're just checking if collatzStep n is defined
    -- Actually collatzStep takes n : ℕ and returns ℕ, so it's defined for all n
    -- But collatzIter requires n : ℕ and h : n % 2 = 1 which means n must be odd
    -- We're just calling collatzStep on 0 which is always defined
    simp [List.nil] at h₄
    <;> simp_all [List.cons_val_zero, List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_eq2_circuit_aux

theorem PEqualNP.Outside.L_size0_eq0_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 0 ∧ x.0 = x.0}) 0 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_eq2_circuit_aux.size0_not_eq0 C hsize
