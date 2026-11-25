import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PadicValNat
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith

theorem carry_chain_bound_n_ac9ac49d0b5e (n : ℕ) (h : n % 2 = 1) : padicValNat 2 (3 * n + 1) ≤ n + 1 := by
  have h₁ : 2 ∣ 3 * n + 1 := by
    have h₂ : n % 2 = 1 := h
    have h₃ : (3 * n + 1) % 2 = 0 := by
      have : n % 2 = 1 := h₂
      have : (3 * n) % 2 = 1 := by
        simp [Nat.mul_mod, this]
        <;> norm_num
      omega
    omega
  
  have h₂ : padicValNat 2 (3 * n + 1) ≥ 1 := by
    apply padicValNat.pos_iff.mpr
    <;> norm_num
    <;> omega
  
  have h₃ : padicValNat 2 (3 * n + 1) ≤ n + 1 := by
    have h₄ : 3 * n + 1 ≤ 2 ^ (n + 1) := by
      have h₅ : ∀ k : ℕ, 3 * k + 1 ≤ 2 ^ (k + 1) := by
        intro k
        induction' k with k ih
        · norm_num
        · cases k with
          | zero => norm_num
          | succ k' =>
            simp [Nat.mul_succ, pow_succ] at ih ⊢
            nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) k']
      exact h₅ n
    have h₅ : padicValNat 2 (3 * n + 1) ≤ n + 1 := by
      have h₆ : padicValNat 2 (3 * n + 1) ≤ Nat.log 2 (3 * n + 1) := by
        apply padicValNat_le_log
      have h₇ : Nat.log 2 (3 * n + 1) ≤ n + 1 := by
        have h₈ : 2 ^ (n + 1) ≥ 3 * n + 1 := by
          linarith
        have h₉ : Nat.log 2 (3 * n + 1) ≤ n +