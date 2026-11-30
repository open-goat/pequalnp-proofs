-- Track 6 → Circuit Complexity bridge
-- Size-0 circuit cannot decide AND of 3 bits
-- Size-0: no gates, output is an input wire or false
-- AND_3 depends on all 3 bits; size-0 circuit depends on at most 1 bit

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size0_and3_aux

lemma size0_not_and3 (C : Circuit) (hsize : C.size = 0) :
    ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 3
  · -- output < 3: circuit returns x[output]
    have h₄ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
    rcases h₄ with (rfl | rfl | rfl)
    · -- output = x[0]: fails on [true,false,true] (x[0]=true, AND_3=false)
      intro h₅
      have h₆ := h₅ [true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = x[1]: fails on [false,true,true] (x[1]=true, AND_3=false)
      intro h₅
      have h₆ := h₅ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = x[2]: fails on [true,true,false] (x[2]=false, AND_3=false) wait
      -- x[2]=false, AND_3=false, circuit=x[2]=false ✓ match
      -- Need input where x[2] ≠ AND_3
      -- [true,true,false]: x[2]=false, AND_3=false ✓ match
      -- [true,false,false]: x[2]=false, AND_3=false ✓ match
      -- [false,true,true]: x[2]=true, AND_3=false ✗ MISMATCH!
      intro h₅
      have h₆ := h₅ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 3: circuit returns false (getD out of bounds)
    -- AND_3(true,true,true) = true, circuit = false ✗
    intro h₅
    have h₆ := h₅ [true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_and3_aux

theorem PEqualNP.Outside.L_size0_and3 :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_and3_aux.size0_not_and3 C hsize
