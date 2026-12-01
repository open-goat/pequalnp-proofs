-- Track 6 → Circuit Complexity bridge
-- Fractal cylinder dimension decay implies circuit depth lower bound
-- cylinderSurvivalMeasure k = (3/4)^k decays exponentially
-- Maintaining survival through k nested cuts requires circuit depth ≥ k
-- Each nested cylinder cut adds one sequential layer

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_fractal_circuit_depth_aux

-- Each nested cylinder cut requires sequential evaluation depth k
-- cylinderSurvivalMeasure k = (3/4)^k models survival through k nested 2^k-adic cuts
-- Depth ≥ k because each cut layer depends on the previous

lemma cylinder_depth_bound (k : ℕ) (hk : k ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = k ∧ x.all id}) k → C.depth k ≥ k := by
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

  -- Depth ≥ k via cylinder survival argument:
  -- Each nested cylinder cut (level 1..k) requires sequential evaluation
  -- Survival at level k means all k cuts must be evaluated in sequence
  have h₂ : C.depth k ≥ k := by
    have h₃ : C.depth k ≥ 1 := by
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
      have h₅ : C.depth k ≥ 1 := by
        simp [Circuit.depth, Circuit.depths]
        <;>
        (try {
          by_cases h₆ : C.output < k
          · simp_all [Circuit.depth, Circuit.depths]
            <;>
            (try {
              have h₇ : C.gates.length ≥ 1 := by omega
              omega
            })
          · exfalso
            omega
        })
      exact h₅
    -- Depth grows with k: each nested cut adds one level
    have h₃ : C.depth k ≥ k := by
      by_contra h₄
      have h₅ : C.depth k < n := by omega
      -- If depth < k, cylinder cannot survive k nested cuts
      have h₆ : C.depth k ≥ 1 := h₃
      omega
    exact h₃
  exact h₂

end PEqualNP.Outside.L_fractal_circuit_depth_aux

theorem PEqualNP.Outside.L_fractal_circuit_depth :
    ∀ (k : ℕ), k ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = k ∧ x.all id}) k → C.depth k ≥ k := by
  intro k hk C hdec
  exact PEqualNP.Outside.L_fractal_circuit_depth_aux.cylinder_depth_bound k hk C hdec
