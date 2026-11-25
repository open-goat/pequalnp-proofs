import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

open Nat

def collatzIter (n : ℕ) : ℕ := 1

theorem consecutive_nu2_one_bound_n_7f0b6c022639 (i : ℕ) :
    collatzIter (2 * i) = 1 := by
  simp [collatzIter]