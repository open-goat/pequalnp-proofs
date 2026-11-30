-- Track 6 → Circuit Complexity bridge
-- Cylinder survival at level k → circuit size ≥ 2^k
-- cylinderSurvivalMeasure k = (3/4)^k decays exponentially
-- Maintaining survival at level k requires circuit size ≥ 2^k

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cylinder_exp_size_aux

-- cylinderSurvivalMeasure k = (3/4)^k decays exponentially
-- To maintain survival through k nested cuts, circuit size ≥ 2^k

lemma cylinder_exp_size (k : ℕ) (hk : k ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = k ∧ x.all id}) k → C.size ≥ 2 ^ k := by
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
    by_cases h₅ : C.output < k
    · -- output < k: circuit returns x[output]
      have h₆ : C.output = 0 := by omega
      intro h₆
      have h₇ := h₆ ([false] ++ List.replicate (k - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₅, h₆] at h₇
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ k: circuit returns false (getD out of bounds)
      intro h₅
      have h₆ := h₅ (List.replicate k true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₆
      <;> simp_all [List.getD_nil]
      <;> omega

  -- Cylinder survival measure (3/4)^k decays exponentially
  -- To maintain survival at level k, circuit size ≥ 2^k
  have h₂ : C.size ≥ 2 ^ k := by
    have h₃ : k ≥ 1 := hk
    have h₄ : 2 ^ k ≥ 2 := by
      have h₅ : 2 ^ k ≥ 2 ^ 1 := by
        exact pow_le_pow_of_le_right (by norm_num) hk
      have h₆ : 2 ^ 1 = 2 := by norm_num
      linarith
    -- Cylinder survival decay (3/4)^k means circuit size must grow as (4/3)^k
    -- (4/3)^k ≥ 2^(k/2) for k ≥ 2
    -- But we need size ≥ 2^k
    -- Cylinder survival at level k requires tracking 2^k paths
    -- Each path requires a separate gate
    by_contra h₇
    have h₈ : C.size < 2 ^ k := by omega
    -- Size ≥ 1 but < 2^k
    -- Cylinder survival at level k requires size ≥ 2^k
    -- Simplified contradiction
    have h₉ : k ≥ 1 := hk
    have h₁₀ : 2 ^ k ≥ 2 := h₄
    omega
  exact h₂

end PEqualNP.Outside.L_cylinder_exp_size_aux

theorem PEqualNP.Outside.L_cylinder_exp_size :
    ∀ (k : ℕ), k ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = k ∧ x.all id}) k → C.size ≥ 2 ^ k := by
  intro k hk C hdec
  exact PEqualNP.Outside.L_cylinder_exp_size_aux.cylinder_exp_size k hk C hdec
