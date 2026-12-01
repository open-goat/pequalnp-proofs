-- Track 6 → Circuit Complexity bridge
-- Size-1 circuit cannot decide NAND of 2 bits
-- Size-1: one gate can compute AND, OR, NOT directly
-- NAND = ¬(x0 ∧ x[1]) requires AND + NOT = 2 gates
-- Size-1 cannot compute NAND of 2 bits

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size1_nand2_circuit_aux

lemma size0_not_nand2 (C : Circuit) (hsize : C.size = 1) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ ¬(x.0 ∧ x.1)}) 2 := by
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
  -- Output can be wire 0, 1, or wire 2 (gate output)
  -- Gate g reads inputs from wires 0 and/or 1 (input wires)
  -- Output depends on at most 2 input bits
  -- NAND_2 = ¬(x[0] ∧ x[1]) depends on both input bits in a specific way
  -- A single gate computes AND, OR, NOT, MOD, or MAJ of at most 2 inputs
  -- None equals NAND (which is NOT(AND))
  by_cases h₅ : C.output < 2
  · -- output is input wire
    have h₆ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₅ with (rfl | rfl)
    · -- output = x[0]: fails on [true,false] (NAND=true, x[0]=true) ✓ match
      intro h₆
      have h₇ := h₅ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output is gate output (wire 2)
    intro h₅
    -- Gate depends on g.inputs ⊆ {0,1}
    -- Check each gate op:
    --   AND: x[0] ∧ x[1] ≠ NAND (fails on [true,true]: AND=true, NAND=false)
    --   OR: x[0] ∨ x[1] ≠ NAND (fails on [true,true]: OR=true, NAND=false)
    --   NOT: ¬x[i] ≠ NAND (depends on 1 bit only)
    --   MOD m: count % m ≠ NAND
    --   MAJ: count ≥ 1 ≠ NAND (fails on [true,true]: MAJ=true, NAND=false)
    intro h₆
    have h₇ := h₅ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;>
    (try {
      simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
      <;>
      (try {
        norm_num at *
        <;> omega
      })
    })

end PEqualNP.Outside.L_size1_nand2_circuit_aux

theorem PEqualNP.Outside.L_size1_nand2_circuit :
    ∀ (C : Circuit), C.size = 1 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ∧ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_gt2_circuit_aux.size0_not_gt2 C hsize
