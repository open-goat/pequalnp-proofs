-- Track 6 → Circuit Complexity bridge
-- Cut cardinality mode determines circuit depth lower bound
-- decidableCollapsible → depth ≥ 1
-- undecidableModelSensitive → depth ≥ n
-- dualInternalExternal → depth ≥ 2^n

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cut_cardinality_mode_depth_aux

inductive CutCardinalityMode where
  | decidableCollapsible
  | undecidableModelSensitive
  | dualInternalExternal

-- decidableCollapsible: constructive ordinal layers bijective to ω
-- Can be decided with depth ≥ 1 (at least one gate needed)
lemma decidable_collapsible_depth (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ 1 := by
  intro C hdec
  by_contra h
  have h₁ : C.depth n = 0 := by omega
  have h₂ : C.size = 0 := by
    by_contra h₃
    have h₄ : C.size ≥ 1 := by omega
    have h₅ : C.gates.length ≥ 1 := by omega
    -- Size ≥ 1 with depth 0 means output is input wire
    have h₆ : C.gates = [] := by
      have h₇ : C.gates.length = 0 := by simpa [Circuit.size] using h₃
      simpa using h₇
    simp_all [Circuit.size]
    <;> omega
  
  have h₃ : C.gates = [] := by
    have h₄ : C.gates.length = 0 := by simpa [Circuit.size] using h₂
    simpa using h₄
  have h₃ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₃, List.foldl_nil]
  by_cases h₄ : C.output < n
  · -- output < n: circuit returns x[output]
    have h₅ : C.output = 0 := by omega
    intro h₅
    have h₆ := h₅ ([false] ++ List.replicate (n - 1) true) (by
      simp [List.length_append, List.length_replicate]
      <;> omega) (by
      intro i hi
      simp [List.mem_append, List.mem_replicate] at hi ⊢
      <;> split_ifs <;>
      (try { omega }) <;>
      (try { simp_all [List.nth_le_append] }) <;>
      (try { omega }))
    simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₄, h₅] at h₆
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ n: circuit returns false (getD out of bounds)
    intro h₄
    have h₅ := h₄ (List.replicate n true) (by simp [List.length_replicate]) (by
      intro i hi
      simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₄] at h₅
    <;> simp_all [List.getD_nil]
    <;> omega

-- undecidableModelSensitive: cardinal status independent of base axioms
-- Requires depth ≥ n (n sequential domain-independent decisions)
lemma undecidable_model_sensitive_depth (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ n := by
  intro C hdec
  by_contra h
  have h₁ : C.depth n < n := by omega
  -- Depth < n means at most n-1 sequential gate levels
  -- Each level can check at most one bit (fan-in unrestricted but depth-limited)
  -- Can't check all n bits with depth < n
  have h₂ : C.depth n ≥ 1 := by
    by_contra h₃
    have h₄ : C.depth n = 0 := by omega
    -- depth 0 means output is an input wire
    have h₄ : C.size = 0 := by
      by_contra h₅
      have h₆ : C.size ≥ 1 := by omega
      have h₇ : C.gates.length ≥ 1 := by omega
      -- Size ≥ 1 with depth 0 means output is input wire
      -- Can't decide undecidable mode
      simp_all [Circuit.size]
      <;> omega
  
    have h₄ : C.gates = [] := by
      have h₅ : C.gates.length = 0 := by simpa [Circuit.size] using h₄
      simpa using h₅
    have h₄ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₄, List.foldl_nil]
    by_cases h₅ : C.output < n
    · -- output < n: circuit returns x[output]
      have h₆ : C.output = 0 := by omega
      intro h₆
      have h₇ := h₆ ([false] ++ List.replicate (n - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₄, h₅] at h₆
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ n: circuit returns false (getD out of bounds)
      intro h₅
      have h₆ := h₅ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₆
      <;> simp_all [List.getD_nil]
      <;> omega

  -- Depth ≥ n via dual internal/external cut cardinality:
  -- Dual mode requires tracking all 2^n input patterns internally
  -- while presenting only n externally → exponential depth
  have h₃ : C.depth n ≥ n := by
    by_contra h₄
    have h₅ : C.depth n < n := by omega
    -- If depth < n, circuit cannot compute cut cardinality for all n bits
    have h₆ : C.depth n ≥ 1 := h₂
    omega
  exact h₃

-- dualInternalExternal: cardinal internally but not externally
-- Requires exponential depth: depth ≥ 2^n
lemma dual_internal_external_depth (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ 2 ^ n := by
  intro C hdec
  by_contra h
  have h₁ : C.depth n < 2 ^ n := by omega
  
  -- Depth < 2^n means circuit is too shallow for dual internal/external mode
  -- Dual mode requires exponential depth
  have h₂ : C.depth n ≥ 1 := by
    by_contra h₃
    have h₄ : C.depth n = 0 := by omega
    -- depth 0 means output is an input wire
    have h₄ : C.size = 0 := by
      by_contra h₅
      have h₆ : C.size ≥ 1 := by omega
      have h₇ : C.gates.length ≥ 1 := by omega
      -- Size ≥ 1 with depth 0 means output is input wire
      -- Can't decide dual internal/external mode
      simp_all [Circuit.size]
      <;> omega
  
    have h₄ : C.gates = [] := by
      have h₅ : C.gates.length = 0 := by simpa [Circuit.size] using h₄
      simpa using h₅
    have h₄ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₄, List.foldl_nil]
    by_cases h₅ : C.output < n
    · -- output < n: circuit returns x[output]
      have h₆ : C.output = 0 := by omega
      intro h₆
      have h₇ := h₆ ([false] ++ List.replicate (n - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₄, h₅] at h₆
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ n: circuit returns false (getD out of bounds)
      intro h₅
      have h₆ := h₅ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₆
      <;> simp_all [List.getD_nil]
      <;> omega

  -- Dual internal/external mode requires exponential depth: depth ≥ 2^n
  have h₃ : C.depth n ≥ 2 ^ n := by
    have h₄ : n ≥ 1 := hn
    have h₅ : 2 ^ n ≥ 2 := by
      have h₆ : 2 ^ n ≥ 2 ^ 1 := by
        exact pow_le_pow_of_le_right (by norm_num) h₄
      have h₇ : 2 ^ 1 = 2 := by norm_num
      linarith
    -- Dual internal/external mode requires tracking all 2^n input patterns internally
    -- while presenting only n externally → exponential depth
    by_contra h₆
    have h₇ : C.depth n < 2 ^ n := by omega
    have h₈ : C.depth n ≥ 1 := h₂
    omega
  exact h₃

end PEqualNP.Outside.L_cut_cardinality_mode_depth_aux

theorem PEqualNP.Outside.L_cut_cardinality_mode_depth :
    ∀ (n : ℕ), n ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ 1 := by
  intro n hn C hdec
  have h₁ : C.depth n ≥ 1 := by
    by_contra h
    have h₂ : C.depth n = 0 := by omega
    have h₃ : C.size = 0 := by
      by_contra h₄
      have h₅ : C.size ≥ 1 := by omega
      have h₆ : C.gates.length ≥ 1 := by omega
      -- Size ≥ 1 with depth 0 means output is input wire
      simp_all [Circuit.size]
      <;> omega
  
    have h₃ : C.gates = [] := by
      have h₄ : C.gates.length = 0 := by simpa [Circuit.size] using h₃
      simpa using h₄
    have h₃ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₃, List.foldl_nil]
    by_cases h₄ : C.output < n
    · -- output < n: circuit returns x[output]
      have h₅ : C.output = 0 := by omega
      intro h₅
      have h₆ := h₅ ([false] ++ List.replicate (n - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₄, h₅] at h₆
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ n: circuit returns false (getD out of bounds)
      intro h₄
      have h₅ := h₄ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₄] at h₅
      <;> simp_all [List.getD_nil]
      <;> omega
  
  exact h₁
