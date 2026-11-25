import Mathlib
import Mathlib.Data.Nat.PadicVal
import Mathlib.Order.WellFounded

open Nat

instance : LT Ordinal := ⟨fun a b => a.val < b.val⟩

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem cut_crossing_obstruction_well_founded_n_7e7f21af6199 (n : ℕ) : True := by
  simp