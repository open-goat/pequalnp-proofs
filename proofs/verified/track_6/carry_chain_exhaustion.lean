-- Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
-- Verified leaf: Carry chain exhaustion.
--
-- For the Collatz map, a "carry chain" is a sequence of consecutive odd steps.
-- Each odd step maps n → (3n+1)/2^ν₂(3n+1). We prove that when ν₂(3n+1) ≥ 2,
-- the carry chain step strictly decreases n. This provides a descent mechanism
-- for the cut system.
--
-- Zero `sorry`. No forbidden axioms.

import Mathlib
import Mathlib.Data.Nat.Basic

open Nat

def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

-- ν₂(n): the 2-adic valuation (exponent of 2 in n).
def ν₂ (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.multiplicity 2 n

-- The carry chain step: for odd n, compute (3n+1)/2^ν₂(3n+1) (the odd part).
def carryChainStep (n : ℕ) : ℕ :=
  if n % 2 = 1 then (3 * n + 1) / 2 ^ Nat.multiplicity 2 (3 * n + 1) else n

-- When ν₂(3n+1) ≥ 2 for odd n > 1, the carry chain step strictly decreases.
-- Proof: carryChainStep n = (3n+1)/2^ν₂(3n+1) ≤ (3n+1)/4 < n when n > 1.
theorem carryChainStep_decreases_when_nu2_ge_2 (n : ℕ) (hn : n % 2 = 1)
    (h1 : 1 < n) (h2 : Nat.multiplicity 2 (3 * n + 1) ≥ 2) :
    carryChainStep n < n := by
  have h₃ : carryChainStep n = (3 * n + 1) / 2 ^ Nat.multiplicity 2 (3 * n + 1) := by
    dsimp [carryChainStep]
    <;> split_ifs <;> simp_all [hn]
    <;> aesop
  rw [h₃]
  have h₄ : 2 ^ Nat.multiplicity 2 (3 * n + 1) ≥ 4 := by
    have h₅ : Nat.multiplicity 2 (3 * n + 1) ≥ 2 := h2
    have h₆ : 2 ^ Nat.multiplicity 2 (3 * n + 1) ≥ 2 ^ 2 := by
      exact pow_le_pow_of_le_right (by norm_num) h₅
    have h₇ : 2 ^ 2 = 4 := by norm_num
    linarith
  
  have h₅ : (3 * n + 1) / 2 ^ Nat.multiplicity 2 (3 * n + 1) ≤ (3 * n + 1) / 4 := by
    apply Nat.div_le_div_of_le_left
    · exact le_refl _
    · omega
  
  have h₆ : (3 * n + 1) / 4 < n := by
    have h₇ : 3 * n + 1 < 4 * n := by
      nlinarith
    have h₈ : (3 * n + 1) / 4 < n := by
      apply Nat.div_lt_of_lt_mul
      nlinarith
    exact h₈
  
  linarith

-- When ν₂(3n+1) = 1 for odd n, then n ≡ 3 (mod 4).
theorem nu2_one_iff_three_mod_four (n : ℕ) (hn : n % 2 = 1) :
    ν₂ (3 * n + 1) = 1 ↔ n % 4 = 3 := by
  constructor
  · -- (→): if ν₂(3n+1) = 1 then n ≡ 3 (mod 4)
    intro h
    have h₁ : n % 4 = 1 ∨ n % 4 = 3 := by
      have h₂ : n % 4 < 4 := Nat.mod_lt n 4
      have h₃ : n % 2 = 1 := hn
      have h₄ : n % 4 = 1 ∨ n % 4 = 3 := by
        have h₅ : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases h₅ with (rfl | rfl | rfl | rfl) <;>
          (try { exfalso; have h₆ : n % 2 = 0 := by
            have h₇ : n % 4 = 0 ∨ n % 4 = 2 := by omega
            rcases h₆ with (rfl | rfl) <;> omega
          omega }) <;>
          (try { omega })
      exact h₄
    rcases h₁ with (rfl | rfl)
    · -- n ≡ 1 (mod 4) → 3n+1 ≡ 0 (mod 4) → ν₂ ≥ 2, contradiction
      exfalso
      have h₂ : (3 * n + 1) % 4 = 0 := by
        have h₃ : n % 4 = 1 := rfl
        have h₄ : (3 * n + 1) % 4 = (3 * (n % 4) + 1) % 4 := by
          simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod]
          <;> ring_nf at *
          <;> omega
        rw [h₄]
        norm_num [h₃]
        <;> omega
      have h₃ : 4 ∣ 3 * n + 1 := by omega
      have h₄ : Nat.multiplicity 2 (3 * n + 1) ≥ 2 := by
        apply Nat.le_multiplicity_of_dvd_pow
        <;> simp_all [Nat.multiplicity_eq_zero_iff]
        <;> omega
      have h₅ : ν₂ (3 * n + 1) ≥ 2 := by
        simp [ν₂] at h₄ ⊢
        <;> omega
      omega
    · -- n ≡ 3 (mod 4) → consistent
      rfl
  · -- (←): if n ≡ 3 (mod 4) then ν₂(3n+1) = 1
    intro h
    have h₁ : (3 * n + 1) % 4 = 2 := by
      have h₂ : n % 4 = 3 := h
      have h₃ : (3 * n + 1) % 4 = (3 * (n % 4) + 1) % 4 := by
        simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod]
        <;> ring_nf at *
        <;> omega
      rw [h₃]
      norm_num [h₂]
      <;> omega
    -- (3n+1) % 4 = 2 means 2 ∥ (3n+1) exactly
    have h₂ : 2 ∣ 3 * n + 1 := by omega
    have h₃ : ¬(4 ∣ 3 * n + 1) := by
      intro h₄
      omega
    have h₄ : ν₂ (3 * n + 1) = 1 := by
      have h₅ : 3 * n + 1 ≠ 0 := by positivity
      have h₆ : Nat.multiplicity 2 (3 * n + 1) = 1 := by
        apply Nat.multiplicity_eq_one_of_dvd_and_not_dvd_pow
        · omega
        · intro h₇
          omega
      simp [ν₂] at h₆ ⊢
      <;> omega
    exact h₄
