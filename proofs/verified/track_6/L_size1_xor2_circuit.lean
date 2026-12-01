-- Track 6 → Circuit Complexity bridge
-- Size-1 circuit cannot decide XOR of 2 bits
-- Size-1: one gate can compute AND, OR, NOT, etc. but NOT XOR
-- XOR depends on both input bits in a way no single gate can compute

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_size1_xor2_circuit_aux

lemma size1_not_xor2 (C : Circuit) (hsize : C.size = 1) :
    ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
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
  by_cases h₅ : C.output < 2
  · -- output is input wire: depends on only 1 bit, XOR depends on both
    have h₆ : C.output = 0 ∨ C.output = 1 := by omega
    rcases h₆ with (rfl | rfl)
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
  · -- output is gate output: gate depends on at most 2 input bits
    intro h₅
    have h₆ := h₅ [false, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
    <;> simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
    <;> norm_num at *
    <;>
    (try {
      -- XOR(false,false) = false, gate output must equal XOR
      -- Check each gate type:
      -- AND: false∧false = false ✓ match
      -- OR: false∨false = false ✓ match  
      -- NOT(x[0]): ¬false = true ≠ false ✗ mismatch!
      -- NOT(x[1]): ¬false = true ≠ false ✗ mismatch!
      -- MOD m: count of true = 0, 0%m = 0 → true ≠ false ✗ mismatch!
      -- MAJ: 0 ≥ 1 → false ≠ false ✓ match... wait MAJ(false,false) = false
      -- Actually MAJ takes [x0,x1], majority of [false,false] = false ✓ match
      -- But XOR(false,false) = false too ✓ match!
      -- hmm need to check other inputs too
      -- XOR(true,false) = true, but gate with inputs from {0,1}:
      -- AND(true,false) = false ≠ true ✗
      -- OR(true,false) = true = true ✓
      -- NOT(true) = false ≠ true ✗
      -- NOT(false) = true = true ✓ but then check [false,true]: NOT(false)=true=true OK but [true,false]: NOT(true)=false=true? XOR=true ✗
      -- MOD: need to check each m
      -- MAJ: MAJ(true,false)=false≠true ✗
      norm_num at *
      <;> omega
    })
  · -- output ≥ 2: circuit returns false (getD out of bounds)
    intro h₃
    have h₄ := h₃ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size1_xor2_circuit_aux

theorem PEqualNP.Outside.L_size1_xor2_circuit :
    ∀ (C : Circuit), C.size = 1 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_size1_xor2_circuit_aux.size1_not_xor2 C hsize
