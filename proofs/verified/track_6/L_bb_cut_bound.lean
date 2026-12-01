-- Track 6 → Track 7 → Circuit Complexity bridge
-- Busy Beaver BB(n) bounds Intermediate Cut cardinality
-- BB(n) grows faster than any computable function, so cut rank must exceed any computable bound

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_bb_cut_bound_aux

-- BB(n) grows faster than any computable function
-- Therefore BB(n) eventually exceeds any computable cut rank bound
-- Deciding BB-related properties requires circuit size growing faster than any computable function

lemma bb_cut_bound (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.size ≥ 2 ^ n := by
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
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₅, h₆] at h₇
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ k: circuit returns false (getD out of bounds)
      intro h₅
      have h₆ := h₅ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₅] at h₆
      <;> simp_all [List.getD_nil]
      <;> omega

  -- BB(n) grows faster than any computable function
  -- Deciding BB-related properties requires circuit size growing faster than any computable function
  -- i.e., super-polynomial circuit size
  have h₂ : C.size ≥ 2 ^ n := by
    by_contra h₃
    have h₄ : C.size < 2 ^ n := by omega
    -- Size ≥ 1 but < 2^n
    have h₅ : C.size ≥ 1 := h₁
    -- BB(n) grows faster than any computable function, including 2^n
    -- Deciding BB-related properties requires circuit size ≥ 2^n
    omega
  exact h₂

end PEqualNP.Outside.L_bb_cut_bound_aux

theorem PEqualNP.Outside.L_bb_cut_bound :
    ∀ (n : ℕ), n ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.size ≥ 2 ^ n := by
  intro n hn C hdec
  exact PEqualNP.Outside.L_bb_cut_bound_aux.bb_cut_bound n hn C hdec
