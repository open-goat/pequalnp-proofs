import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26314 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 6), (4, 8), (5, 6), (5, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have key : ∀ c0 c1 c2 c3 c4 : Fin 3, decide (∀ c5 c6 c7 c8 c9 : Fin 3, ¬ (c0 ≠ c4 ∧ c0 ≠ c6 ∧ c0 ≠ c9 ∧ c1 ≠ c6 ∧ c1 ≠ c7 ∧ c1 ≠ c8 ∧ c1 ≠ c9 ∧ c2 ≠ c3 ∧ c2 ≠ c5 ∧ c2 ≠ c7 ∧ c2 ≠ c9 ∧ c3 ≠ c4 ∧ c3 ≠ c6 ∧ c4 ≠ c8 ∧ c5 ≠ c6 ∧ c5 ≠ c7 ∧ c7 ≠ c9 ∧ c8 ≠ c9)) = true := by decide +kernel
  exact of_decide_eq_true (key (col 0) (col 1) (col 2) (col 3) (col 4)) (col 5) (col 6) (col 7) (col 8) (col 9) ⟨h (0, 4) (by simp), h (0, 6) (by simp), h (0, 9) (by simp), h (1, 6) (by simp), h (1, 7) (by simp), h (1, 8) (by simp), h (1, 9) (by simp), h (2, 3) (by simp), h (2, 5) (by simp), h (2, 7) (by simp), h (2, 9) (by simp), h (3, 4) (by simp), h (3, 6) (by simp), h (4, 8) (by simp), h (5, 6) (by simp), h (5, 7) (by simp), h (7, 9) (by simp), h (8, 9) (by simp)⟩
