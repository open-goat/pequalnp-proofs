-- Track 6/7 → Circuit Complexity bridge
-- Size-1 circuits cannot decide XOR of 2 bits

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_diag_size1_aux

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
  -- Check all possible output wires
  by_cases h₅ : C.output < 4
  · -- output = 0, 1, 2, or 3
    have h₆ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 ∨ C.output = 3 := by omega
    rcases h₆ with (rfl | rfl | rfl | rfl)
    · -- output = x[0]
      intro h₇
      have h₈ := h₇ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, h₄, List.getD_nil, h] at h₈
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = x[1]
      intro h₇
      have h₈ := h₇ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, h₄, List.getD_nil, h] at h₈
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · -- output = gate output (wire 2)
      -- Gate depends on g.inputs ⊆ {0,1}
      -- Check each gate op fails on some input
      intro h₇
      by_cases h₈ : g.op = GateOp.and
      · -- AND gate
        by_cases h₉ : g.inputs = [0, 1] ∨ g.inputs = [1, 0]
        · -- inputs are [0,1] or [1,0]: output = x[0] ∧ x[1]
          intro h₁₀
          have h₁₁ := h₇ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
          norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₁
          <;> simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- For [0,1] or [1,0]: AND(true,true) = true, XOR(true,true) = false
            norm_num at *
            <;> omega
          })
        · -- inputs not [0,1] or [1,0]
          -- output depends on at most one input or is constant
          intro h₁₀
          have h₁₁ := h₇ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
          norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₁
          <;>
          (try {
            simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
            <;>
            (try {
              -- Inputs could be [0,0]: AND(x0,x0) = x0, fails on [false,true]
              -- Or [1,1]: AND(x1,x1) = x1, fails on [true,false]
              -- Or []: AND() = true, fails on [false,false] (XOR=false)
              -- Or [0]: AND(x0) = x0, fails on [false,true]
              -- Or [1]: AND(x1) = x1, fails on [true,false]
              norm_num at *
              <;> omega
            })
          })
      · -- OR gate
        intro h₉
        have h₁₀ := h₇ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₀
        <;>
        (try {
          simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- OR of any inputs on [true,true] = true, XOR = false
            norm_num at *
            <;> omega
          })
        })
      · -- NOT gate
        intro h₉
        have h₁₀ := h₇ [false, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₀
        <;>
        (try {
          simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- NOT(x[i]): if i=0: ¬false=true=XOR ✓; if i=1: ¬true=false≠XOR=true ✗
            -- Need to check which input
            norm_num at *
            <;>
            (try {
              -- If inputs = [1]: NOT(x1) = ¬true = false ≠ XOR(false,true) = true
              omega
            })
            <;>
            (try {
              -- If inputs = [0]: NOT(x0) = ¬false = true = XOR ✓, try [true,false]: NOT(true) = false ≠ XOR = true
              have h₁₂ := h₇ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
              norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₂
              <;> simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
              <;> norm_num at *
              <;> omega
            })
          })
        })
      · -- MOD m gate
        rcases h₉ with ⟨m, h₉⟩
        intro h₁₀
        have h₁₁ := h₇ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₁
        <;>
        (try {
          simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- MOD m with inputs from {0,1}: count is 0, 1, or 2
            -- XOR(true,false) = true
            -- Need count % m ≠ 0 for count = 1
            norm_num at *
            <;>
            (try {
              have h₁₂ : m = 0 ∨ m = 1 ∨ m = 2 ∨ m ≥ 3 := by omega
              rcases h₁₂ with (rfl | rfl | rfl | rfl)
              · simp_all [GateOp.eval, Nat.mod_zero]
                <;> norm_num at *
                <;> omega
              · simp_all [GateOp.eval, Nat.mod_one]
                <;> norm_num at *
                <;> omega
              · simp_all [GateOp.eval]
                <;> norm_num at *
                <;> omega
              · simp_all [GateOp.eval]
                <;>
                (try {
                  have h₁₃ : (1 : ℕ) % m = 1 := by
                    have h₁₄ : (1 : ℕ) < m := by omega
                    exact Nat.mod_eq_of_lt h₁₄ (by omega)
                  simp_all [h₁₃]
                  <;> norm_num at *
                  <;> omega
                })
            })
          })
        })
      · -- MAJ gate
        intro h₉
        have h₁₀ := h₇ [true, true] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
        norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₁₀
        <;>
        (try {
          simp_all [List.getD_cons_zero, List.getD_cons_succ, GateOp.eval]
          <;>
          (try {
            -- MAJ on [true,true]: count = 2, len = 2, 2 ≥ 1, MAJ = true, XOR = false
            norm_num at *
            <;> omega
          })
        })
    · -- output ≥ 4: circuit returns false (getD out of bounds)
      intro h₇
      have h₈ := h₇ [true, false] (by norm_num) (by simp [List.cons_val_zero, List.cons_val_one])
      norm_num [Circuit.eval, h₄, List.getD_nil, h₅] at h₈
      <;> simp_all [List.getD_nil]
      <;> omega

end PEqualNP.Outside.L_diag_size1_aux

theorem PEqualNP.Outside.L_diag_size1 :
    ∀ (C : Circuit), C.size = 1 → ¬C.Decides ({x : List Bool | x.length = 2 ∧ x.0 ≠ x.1}) 2 := by
  intro C hsize
  exact PEqualNP.Outside.L_diag_size1_aux.size1_not_xor2 C hsize
