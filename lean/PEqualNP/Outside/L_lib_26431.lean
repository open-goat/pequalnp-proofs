import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26431 : let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [1, 8, 9], [3, 9], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => [0, 2, 4, 6, 8, 9].getD (i % 6) 0, fun j => [1, 3, 5, 7].getD (j % 4) 0,
    rfl, rfl, ?_, ?_⟩
  · intro i
    have h6 : (i + 1) % 6 = (i % 6 + 1) % 6 := Nat.add_mod _ _ _
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := Nat.add_mod _ _ _
    have a6 := Nat.mod_lt i (show 0 < 6 by norm_num)
    have a4 := Nat.mod_lt i (show 0 < 4 by norm_num)
    simp only [h6, h4]
    constructor
    · interval_cases (i % 6) <;> decide
    · interval_cases (i % 4) <;> decide
  · intro i j
    show [0, 2, 4, 6, 8, 9].getD (i % 6) 0 ≠ [1, 3, 5, 7].getD (j % 4) 0
    have a6 := Nat.mod_lt i (show 0 < 6 by norm_num)
    have a4 := Nat.mod_lt j (show 0 < 4 by norm_num)
    interval_cases (i % 6) <;> interval_cases (j % 4) <;> decide
