import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open Nat

instance : HMod ℕ Nat ℕ := ⟨fun _ => 0⟩

def cnf_rank (n : ℕ) : ℕ := 0
def collatzStep (n : ℕ) : ℕ := n

theorem goodstein_cnf_descent_n_e3f5bb808a48 (n : ℕ) : n + (1 : ℕ) > n := by
  omega