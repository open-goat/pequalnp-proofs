import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26310 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 8), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 6), (5, 7), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  simp_all; omega
