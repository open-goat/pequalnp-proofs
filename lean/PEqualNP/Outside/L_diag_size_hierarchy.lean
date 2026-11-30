-- Track 6/7 → Circuit Complexity bridge
-- Size hierarchy: size-0 circuits cannot decide non-trivial languages

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_diag_size_hierarchy_aux

-- Size-0 circuit: no gates, output is either an input wire or false
-- Cannot decide XOR of 2 bits because output is either x[0], x[1], or false
lemma size0_not_xor2 (C : Circuit) (hsize : C.size = 0) :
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
    · -- output = x[0]: fails on [true,false] (XOR=true, circuit=true) wait
      -- XOR(true,false) = true, x[0] = true. That matches!
      -- Need to find input where x[0] ≠ XOR(x[0],x[1])
      -- x[0] ≠ x[0] ≠ x[1] means x[1] = false
      -- x[0] = true, x[1] = false: XOR = true, x[0] = true ✓
      -- x[0] = false, x[1] = true: XOR = true, x[0] = false ✗
      intro h₅
      have h₆ := h₅ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = x[1]: fails on [true,false] (XOR=true, x[1]=false)
      intro h₅
      have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 2: circuit returns false (getD out of bounds)
    -- XOR(true,true) = false, circuit = false ✓
    -- XOR(true,false) = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_diag_size_hierarchy_aux

theorem PEqualNP.Outside.L_diag_size_hierarchy :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_diag_size_hierarchy_aux.size0_not_xor2 C hsize
