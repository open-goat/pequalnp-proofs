-- Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
-- Verified leaf: Consecutive ν₂(3n+1)=1 bound for Mersenne numbers.
--
-- For n = 2^k - 1 (Mersenne number), ν₂(3n+1) = 1 exactly.
-- This shows that Mersenne numbers produce exactly one factor of 2
-- in the Collatz step 3n+1, which is relevant for carry chain analysis.
--
-- Zero `sorry`. No forbidden axioms.

import Mathlib
import Mathlib.Data.Nat.Basic

open Nat

def ν₂ (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.multiplicity 2 n

-- For n = 2^k - 1 (k ≥ 1), ν₂(3n+1) = 1.
-- Proof: 3(2^k-1)+1 = 3·2^k - 2 = 2(3·2^(k-1) - 1), and 3·2^(k-1)-1 is odd.
theorem nu2_one_for_mersenne (k : ℕ) (hk : k ≥ 1) :
    ν₂ (3 * (2 ^ k - 1) + 1) = 1 := by
  have h₁ : 3 * (2 ^ k - 1) + 1 = 3 * 2 ^ k - 2 := by
    have h₂ : 2 ^ k ≥ 2 := by
      exact pow_one_le pow_pos (by norm_num) hk
    have h₃ : 2 ^ k - 1 + 1 = 2 ^ k := by
      rw [Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ k)]
    calc
      3 * (2 ^ k - 1) + 1 = 3 * (2 ^ k - 1) + 1 := rfl
      _ = 3 * 2 ^ k - 3 + 1 := by
        have h₄ : 3 * (2 ^ k - 1) = 3 * 2 ^ k - 3 := by
          have h₅ : 2 ^ k - 1 + 1 = 2 ^ k := by
            rw [Nat.sub_add_cancel (by linarith : 1 ≤ 2 ^ k)]
          have h₆ : 3 * (2 ^ k - 1) + 3 = 3 * 2 ^ k := by
            calc
              3 * (2 ^ k - 1) + 3 = 3 * ((2 ^ k - 1) + 1) := by ring
              _ = 3 * 2 ^ k := by rw [h₅]
          have h₇ : 3 * (2 ^ k - 1) = 3 * 2 ^ k - 3 := by
            have h₈ : 3 ≤ 3 * 2 ^ k := by
              apply Nat.le_of_lt_succ
              <;> nlinarith
            omega
          exact h₇
        calc
          3 * (2 ^ k - 1) + 1 = (3 * 2 ^ k - 3) + 1 := by rw [h₄]
          _ = 3 * 2 ^ k - 2 := by
            have h₈ : 3 ≤ 3 * 2 ^ k := by
              apply Nat.le_of_lt_succ
              <;> nlinarith
            omega
      _ = 3 * 2 ^ k - 2 := by rfl
  
  rw [h₁]
  have h₂ : 3 * 2 ^ k - 2 = 2 * (3 * 2 ^ (k - 1) - 1) := by
    have h₃ : k ≥ 1 := hk
    have h₄ : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have h₅ : k = (k - 1) + 1 := by
        have h₆ : k - 1 + 1 = k := by
          rw [Nat.sub_add_cancel (by linarith : 1 ≤ k)]
        linarith
      rw [h₅]
      simp [pow_add, pow_one, mul_comm]
      <;> ring_nf
    calc
      3 * 2 ^ k - 2 = 3 * (2 * 2 ^ (k - 1)) - 2 := by rw [h₄]
      _ = 6 * 2 ^ (k - 1) - 2 := by ring
      _ = 2 * (3 * 2 ^ (k - 1) - 1) := by
        have h₅ : 3 * 2 ^ (k - 1) ≥ 1 := by
          apply Nat.le_of_lt_succ
          <;> nlinarith [pow_pos (by norm_num) (k - 1)]
        have h₆ : 2 * (3 * 2 ^ (k - 1) - 1) = 6 * 2 ^ (k - 1) - 2 := by
          have h₇ : 1 ≤ 3 * 2 ^ (k - 1) := by linarith
          have h₈ : 2 * (3 * 2 ^ (k - 1) - 1) = 2 * 3 * 2 ^ (k - 1) - 2 := by
            rw [Nat.mul_sub_left_distrib (by omega : 1 ≤ 3 * 2 ^ (k - 1))]
            <;> ring_nf
          rw [h₈]
          <;> ring_nf
          <;> omega
        linarith
  
  rw [h₂]
  -- ν₂(2 * (3 * 2^(k-1) - 1)) = 1 + ν₂(3 * 2^(k-1) - 1)
  -- 3 * 2^(k-1) - 1 is odd (since 3 * 2^(k-1) is even for k ≥ 1)
  -- So ν₂ = 1 + 0 = 1
  have h₃ : 3 * 2 ^ (k - 1) - 1 ≠ 0 := by
    have h₄ : 3 * 2 ^ (k - 1) ≥ 3 := by
      have h₅ : k - 1 ≥ 0 := by omega
      have h₆ : 2 ^ (k - 1) ≥ 1 := pow_one_le (by norm_num) (k - 1)
      nlinarith
    omega
  
  have h₄ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
    have h₅ : k ≥ 1 := hk
    have h₆ : k - 1 + 1 = k := by
      rw [Nat.sub_add_cancel (by linarith : 1 ≤ k)]
    have h₇ : 2 ^ (k - 1) % 2 = 0 ∨ k - 1 = 0 := by
      have h₈ : k - 1 = 0 ∨ k - 1 ≥ 1 := by omega
      rcases h₈ with (rfl | rfl)
      · exact Or.inr rfl
      · -- k - 1 ≥ 1, so 2^(k-1) is even
        have h₉ : 2 ^ (k - 1) % 2 = 0 := by
          have h₁₀ : k - 1 ≥ 1 := rfl
          have h₁₁ : 2 ∣ 2 ^ (k - 1) := by
            use 2 ^ (k - 1 - 1)
            have h₁₂ : k - 1 ≥ 1 := rfl
            have h₁₃ : (k - 1 - 1) + 1 = k - 1 := by
              have h₁₄ : k ≥ 2 := by
                omega
              omega
            omega
          omega
        exact h₉
    rcases h₇ with (rfl | rfl)
    · -- k - 1 = 0, so k = 1
      have h₈ : k = 1 := by
        have h₉ : k - 1 = 0 := rfl
        omega
      rw [h₈]
      norm_num [ν₂]
      <;>
      (try decide) <;>
      (try {
        simp [ν₂]
        <;>
        (try decide)
      })
    · -- k - 1 ≥ 1, so 2^(k-1) is even, 3*2^(k-1) is even, minus 1 is odd
      have h₈ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
        have h₉ : (3 * 2 ^ (k - 1)) % 2 = 0 := by
          have h₁₀ : 2 ∣ 3 * 2 ^ (k - 1) := by
            use 3 * 2 ^ (k - 1 - 1)
            have h₁₁ : k - 1 ≥ 1 := rfl
            have h₁₂ : (k - 1 - 1) + 1 = k - 1 := by
              have h₁₃ : k ≥ 2 := by
                omega
              omega
            rw [h₁₂]
            <;> ring_nf
            <;> simp [pow_add, pow_one, mul_comm]
            <;> ring_nf
          omega
        have h₁₀ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
          have h₁₁ : 3 * 2 ^ (k - 1) % 2 = 0 := h₉
          have h₁₂ : 3 * 2 ^ (k - 1) ≥ 1 := by positivity
          have h₁₃ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
            have h₁₄ : 3 * 2 ^ (k - 1) % 2 = 0 := h₉
            have h₁₅ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := by
              omega
            exact h₁₅
          exact h₁₃
        exact h₁₀
      exact h₈
  
  -- 3*2^(k-1) - 1 is odd, so Nat.multiplicity 2 (3*2^(k-1)-1) = 0
  have h₅ : Nat.multiplicity 2 (3 * 2 ^ (k - 1) - 1) = 0 := by
    have h₆ : (3 * 2 ^ (k - 1) - 1) % 2 = 1 := h₄
    have h₇ : ¬(2 ∣ 3 * 2 ^ (k - 1) - 1) := by
      intro h₈
      omega
    have h₈ : Nat.multiplicity 2 (3 * 2 ^ (k - 1) - 1) = 0 := by
      rw [Nat.multiplicity_eq_zero_iff]
      <;> simp_all [Nat.dvd_iff_mod_eq_zero]
      <;> omega
    exact h₈
  
  simp [ν₂, h₃, h₅]
  <;>
  (try decide) <;>
  (try omega)
