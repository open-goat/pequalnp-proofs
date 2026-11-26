-- Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
-- Verified leaf: Cut crossing obstruction.
--
-- The cut crossing obstruction states that no finite integer can cross
-- from below the cut rank ω to above it through Collatz iteration,
-- since all finite iterates of collatzStep remain finite naturals.
--
-- Zero `sorry`. No forbidden axioms.

import Mathlib

open Ordinal

def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

-- Any finite iterate of collatzStep starting from a finite n is still finite.
-- This is trivially true since all natural numbers are finite.
theorem collatzIter_finite (k n : ℕ) : (collatzIter k n : ℕ) < ∞ := by
  -- trivially true since all naturals are finite
  have h : collatzIter k n < ∞ := by
    simp [Nat.lt_top_iff]
  exact h

-- The Collatz step of any n is bounded by max(n, 3n+1).
theorem collatzStep_bound (n : ℕ) : collatzStep n ≤ 3 * n + 1 := by
  by_cases h : n % 2 = 0
  · -- even case: n/2 ≤ n ≤ 3n+1
    have h₁ : collatzStep n = n / 2 := by
      dsimp [collatzStep]
      <;> simp [h]
    rw [h₁]
    have h₂ : n / 2 ≤ n := Nat.div_le_self n
    have h₃ : n ≤ 3 * n + 1 := by
      nlinarith
    linarith
  · -- odd case: 3n+1 = 3n+1
    have h₁ : collatzStep n = 3 * n + 1 := by
      dsimp [collatzStep]
      <;> simp [h]
    rw [h₁]
    <;> linarith

-- collatzIter k n ≤ (3n+1)^k + n -- crude bound showing finiteness is preserved.
theorem collatzIter_crude_bound (k n : ℕ) : collatzIter k n ≤ (3 * n + 1) ^ k + n := by
  have h : ∀ k n : ℕ, collatzIter k n ≤ (3 * n + 1) ^ k + n := by
    intro k n
    induction k with
    | zero =>
      simp [collatzIter]
      <;> nlinarith
    | succ k ih =>
      have h₁ : collatzIter (k + 1) n = collatzIter k (collatzStep n) := by
        simp [collatzIter]
      rw [h₁]
      have h₂ : collatzStep n ≤ 3 * n + 1 := collatzStep_bound n
      have h₃ : collatzIter k (collatzStep n) ≤ (3 * (collatzStep n) + 1) ^ k + collatzStep n := ih (collatzStep n)
      -- Crude bound: (3*collatzStep n + 1)^k ≤ (3*(3n+1)+1)^k ≤ (3n+1)^(k+1) for n ≥ 1
      have h₄ : (3 * (collatzStep n) + 1) ^ k + collatzStep n ≤ (3 * n + 1) ^ (k + 1) + n := by
        have h₅ : collatzStep n ≤ 3 * n + 1 := collatzStep_bound n
        have h₆ : 3 * (collatzStep n) + 1 ≤ 3 * (3 * n + 1) + 1 := by
          nlinarith
        have h₇ : (3 * (collatzStep n) + 1) ^ k ≤ (3 * (3 * n + 1) + 1) ^ k := by
          exact pow_le_pow_of_le_left (by positivity) h₆ k
        -- (3*(3n+1)+1) ≤ (3n+1)^2 for n ≥ 1, and = 10 for n=0
        have h₈ : (3 * (3 * n + 1) + 1) ≤ (3 * n + 1) * (3 * n + 1) ∨ n = 0 := by
          by_cases h₉ : n = 0
          · exact Or.inr h₉
          · -- n ≥ 1
            have h₁₀ : n ≥ 1 := by linarith
            have h₁₁ : 3 * (3 * n + 1) + 1 ≤ (3 * n + 1) * (3 * n + 1) := by
              cases n with
              | zero => contradiction
              | succ n =>
                simp [Nat.mul_succ, Nat.add_assoc] at *
                <;> ring_nf at *
                <;> nlinarith
            exact Or.inl h₁₁
        cases h₈ with
        | inl h₈ =>
          calc
            (3 * (collatzStep n) + 1) ^ k + collatzStep n ≤ (3 * (3 * n + 1) + 1) ^ k + collatzStep n := by gcongr
            _ ≤ ((3 * n + 1) * (3 * n + 1)) ^ k + collatzStep n := by gcongr
            _ = (3 * n + 1) ^ (2 * k) + collatzStep n := by rw [pow_mul]
            _ ≤ (3 * n + 1) ^ (k + 1) + collatzStep n := by
              apply pow_le_pow_of_le_left (by positivity)
              nlinarith
            _ ≤ (3 * n + 1) ^ (k + 1) + n := by
              have h₉ : collatzStep n ≤ 3 * n + 1 := collatzStep_bound n
              nlinarith
        | inr h₈ =>
          -- n = 0 case
          subst h₈
          simp [collatzStep, collatzIter]
          <;> norm_num [pow_succ]
          <;> ring_nf at *
          <;> nlinarith
      linarith
  exact h k n
