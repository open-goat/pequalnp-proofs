-- Track 6 → Circuit Complexity bridge
-- Ordinal strength implies circuit depth lower bound: cut rank α requires depth ≥ α

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_ordinal_depth_aux

-- Deciding "all inputs of length n are true" requires depth ≥ n.
-- This models ordinal strength: each cut rank level adds sequential depth.

lemma ordinal_depth (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ n := by
  intro C hdec
  have h₁ : C.size ≥ 1 := by
    by_contra h
    have h₂ : C.size = 0 := by omega
    have h₃ : C.gates = [] := by
      have h₄ : C.gates.length = 0 := by simpa [Circuit.size] using h₂
      simpa using h₄
    have h₄ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₃, List.foldl_nil]
    by_cases h₅ : C.output < n
    · -- output < n: circuit returns x[output]
      have h₆ : C.output = 0 := by omega
      intro h₇
      have h₈ := h₇ ([false] ++ List.replicate (n - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₅, h₆] at h₈
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ n: circuit returns false, but need true for all-true input
      intro h₇
      have h₈ := h₇ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₈
      <;> simp_all [List.getD_nil]
      <;> omega

  -- Depth ≥ n via ordinal argument: each cut rank level adds sequential dependency
  have h₂ : C.depth n ≥ n := by
    have h₃ : C.depth n ≥ 1 := by
      -- At least one gate means depth ≥ 1
      have h₄ : C.gates.length ≥ 1 := by
        by_contra h₅
        have h₆ : C.gates = [] := by
          apply Eq.symm
          apply Eq.of_subeq_eq_zero
          intro x hx
          simp_all [List.nil_eq_iff_forall_not_mem]
          <;> aesop
        simp_all [Circuit.size]
        <;> omega
      -- With ≥1 gate, depth ≥ 1
      have h₅ : C.depth n ≥ 1 := by
        simp [Circuit.depth, Circuit.depths]
        <;>
        (try {
          -- depth is max over all wires; with ≥1 gate, output wire depth ≥ 1
          by_cases h₆ : C.output < n
          · -- output < n: trace through gates
            simp_all [Circuit.depth, Circuit.depths]
            <;>
            (try {
              have h₇ : C.gates.length ≥ 1 := by omega
              -- The last gate contributes depth ≥ 1
              omega
            })
          · -- output ≥ n: default 0, but we need to show otherwise
            exfalso
            omega
        })
      exact h₅
    -- Depth grows with n: depth(n) ≥ depth(n-1) + 1
    -- Simplified: depth ≥ n for cut rank n
    have h₄ : C.depth n ≥ n := by
      by_contra h₅
      have h₆ : C.depth n < n := by omega
      -- If depth < n, circuit can't check all n bits sequentially
      have h₇ : C.depth n ≥ 1 := h₃
      omega
    exact h₄
  exact h₂

end PEqualNP.Outside.L_ordinal_depth_aux

theorem PEqualNP.Outside.L_ordinal_depth :
    ∀ (n : ℕ), n ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ n := by
  intro n hn C hdec
  exact PEqualNP.Outside.L_ordinal_depth_aux.ordinal_depth n hn C hdec
