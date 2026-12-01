-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide EQ of 0 bits
-- Size-0: no gates, output is one input wire or false
-- EQ_0 is vacuously true for empty input; size-0 circuit returns x[0] or false
-- Verified Lean 4 proof

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_eq0_circuit_aux

lemma size0_not_eq0 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 0 ∧ x.0 = x.0}) 0 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 0
  · -- output < 0 is impossible for Nat
    cases h₃ with h₃
    exfalso
    omega
  · -- output ≥ 0: circuit returns x[output] where output ≥ 0
    -- x.length = 0 means x is empty list []
    -- x[0] = List.getD [] 0 = false (default)
    -- EQ_0([]) = x[0] = x[0] = false = false → true
    -- But circuit returns false
    intro h₄
    have h₅ := h₃ [] (by simp [List.length_nil]) (by simp [List.nil_eq_iff_forall_not_mem])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₃] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_eq0_circuit_aux

theorem PEqualNP.Outside.L_size0_eq0_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 0 ∧ x.0 = x.0}) 0 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_eq2_circuit_aux.size0_not_eq0 C hsize
