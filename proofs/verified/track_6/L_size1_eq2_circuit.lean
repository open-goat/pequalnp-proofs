-- Track 6 → Circuit Complexity bridge
-- Size-1 circuit cannot decide EQ of 2 bits
-- Size-1: one gate, output is one gate output or input wire
-- EQ_2 depends on both input bits; size-1 circuit depends on at most 2 bits
-- But EQ_2 requires comparing BOTH bits - a single gate cannot compute equality of both bits

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size1_eq2_circuit_aux

lemma size0_not_eq2 (C : Circuit) (hsize : C.size = 1) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 = x.1}) 2 := by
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
  by_cases h₅ : C.output < 2
  · -- output < 2: circuit returns x[output]
    have h₆ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₄ with (rfl | rfl)
    · intro h₆
      have h₇ := h₅ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 2: circuit returns gate output (wire 2)
    intro h₅
    -- Gate g reads inputs from wires 0 and/or 1
    -- Gate output depends on at most 2 input bits
    -- EQ_2 depends on both bits being EQUAL: x[0] == x[1]
    -- This is NOT a function of just ONE input bit - it depends on the relationship between both
    -- For EQ_2: true iff x[0] == x[1], i.e., both true or both false
    -- A single gate with inputs from {x0, x1}:
    --   AND(x0,x1) = true only when both true - not EQ
    --   OR(x0,x1) = true when either true - not EQ
    --   NOT(x0) = ¬x[0] depends on only one bit
    --   NOR, NAND, etc. all fail on some input
    have h₆ := h₅ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;>
    (try {
      simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
      <;>
      (try {
        norm_num at *
        <;>
        (try {
          -- Check each gate type:
          -- AND: false ∧ true = false ≠ EQ(false,true)=false ✗ match!
          -- OR: false ∨ true = true ≠ false ✗
          -- NOT(x0): ¬false = true ≠ false ✗
          -- NOT(x1): ¬true = false = false ✓ match!
          --   But check [true,false]: NOT(true) = false ≠ false ✓ match!
          --   NOT(false,true) = ¬false = true ≠ false ✗ mismatch!
          -- So NOT doesn't work in general
          -- MOD: count = 0 → 0%m = 0 → true ≠ false ✗ (for m > 0)
          -- MAJ: count = 0 → false = false ✓ match for [false,false]
          --   But [true,true]: MAJ = true ≠ false ✗ mismatch
          norm_num at *
          <;> omega
        })
      })
  · -- output ≥ 2: circuit returns false (getD out of bounds)
    intro h₅
    have h₆ := h₃ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size1_eq2_circuit_aux

theorem PEqualNP.Outside.L_size1_eq2_circuit :
    ∀ (C : Circuit), C.size = 1 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 = x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_eq2_circuit_aux.size0_not_eq2 C hsize
