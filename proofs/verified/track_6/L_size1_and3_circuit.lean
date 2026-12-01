-- Track 6 → Circuit Complexity bridge
-- Size-1 circuit cannot decide AND of 3 bits
-- Size-1: one fan-in-2 gate depends on at most 2 input bits
-- AND_3 depends on all 3 input bits; size-1 circuit depends on at most 2 bits

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size1_and3_circuit_aux

lemma size1_not_and3 (C : Circuit) (hsize : C.size = 1) :
    ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  have h₁ : C.gates.length = 1 := by simpa [Circuit.size] using hsize
  have h₂ : ∃ (g : Gate), C.gates = [g] := by
    obtain ⟨g, hg⟩ := List.singleton_iff.mp h₁
    refine' ⟨g, _⟩
    <;> simp_all [hg]
  obtain ⟨g, hg⟩ := h₂
  have h₃ : C.gates = [g] := hg
  have h₄ : C.wires = fun x : List Bool => x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)] := by
    ext x
    simp [Circuit.wires, h₃, List.foldl_singleton]
    <;> simp [List.map_singleton]
    <;> ring_nf
    <;> simp_all [List.getD_singleton]
    <;> rfl
  -- Output can be wire 0, 1, 2 (input) or wire 3 (gate output)
  -- Gate reads at most 2 wires from {0,1,2}
  -- Gate output depends on at most 2 input bits
  -- AND_3 depends on all 3 input bits → gate output ≠ AND_3 on some input
  by_cases h₅ : C.output < 3
  · -- output is input wire: depends on ≤ 1 bit
    have h₆ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 := by omega
    rcases h₆ with (rfl | rfl | rfl)
    · intro h₆
      have h₇ := h₆ [true, true, false] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₇
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₆
      have h₇ := h₆ [true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₇
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₆
      have h₇ := h₆ [false, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₇
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output is gate output (wire 3)
    intro h₅
    -- Gate output depends on g.inputs (≤ 2 wires from {0,1,2})
    -- Gate output depends on at most 2 distinct input bits
    -- AND_3 depends on all 3 input bits → check gate output ≠ AND_3 on some input
    have h₆ := h₅ [true, true, false] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₆
    <;>
    (try {
      simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
      <;>
      (try {
        norm_num at *
        <;> omega
      })
    })

end PEqualNP.Outside.L_size1_and3_circuit_aux

theorem PEqualNP.Outside.L_size1_and3_circuit :
    ∀ (C : Circuit), C.size = 1 → ¬C.Decides ({x : List Bool | x.length = 3 ∧ x.0 ∧ x.1 ∧ x.2}) 3 := by
  intro C hsize
  exact PEqualNP.Outside.L_size1_and3_circuit_aux.size1_not_and3 C hsize
