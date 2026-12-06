import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26304 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 7), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 5), (3, 8), (3, 9), (4, 6), (4, 7), (5, 7), (6, 7), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c0 c1 : Fin 3, c0 ≠ c1 → ∀ c7 : Fin 3, c0 ≠ c7 → c1 ≠ c7 →
      ∀ c8 : Fin 3, c0 ≠ c8 → c1 ≠ c8 → ∀ c2 : Fin 3, c1 ≠ c2 → c2 ≠ c8 →
      ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c7 → ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c7 →
      ∀ c3 : Fin 3, c3 ≠ c5 → c3 ≠ c8 → ∀ c6 : Fin 3, c4 ≠ c6 → c6 ≠ c7 →
      ∀ c9 : Fin 3, c3 ≠ c9 → c6 ≠ c9 → c7 ≠ c9 → False := by decide
  exact key (col 0) (col 1) (h (0, 1) (by simp)) (col 7) (h (0, 7) (by simp)) (h (1, 7) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp)) (col 2) (h (1, 2) (by simp)) (h (2, 8) (by simp))
    (col 5) (h (1, 5) (by simp)) (h (5, 7) (by simp)) (col 4) (h (2, 4) (by simp)) (h (4, 7) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 8) (by simp)) (col 6) (h (4, 6) (by simp)) (h (6, 7) (by simp))
    (col 9) (h (3, 9) (by simp)) (h (6, 9) (by simp)) (h (7, 9) (by simp))
