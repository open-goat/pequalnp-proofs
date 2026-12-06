import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26315_aux

theorem key : ∀ a5 a0 : Fin 3, a0 ≠ a5 → ∀ a1 : Fin 3, a0 ≠ a1 → a1 ≠ a5 →
    ∀ a3 : Fin 3, a0 ≠ a3 → a3 ≠ a5 → ∀ a6 : Fin 3, a3 ≠ a6 → a5 ≠ a6 →
    ∀ a2 : Fin 3, a2 ≠ a5 → a2 ≠ a6 → ∀ a4 : Fin 3, a2 ≠ a4 → a4 ≠ a5 →
    ∀ a7 : Fin 3, a4 ≠ a7 → a5 ≠ a7 → ∀ a8 : Fin 3, a1 ≠ a8 → a4 ≠ a8 →
    ∀ a9 : Fin 3, a4 ≠ a9 → a7 ≠ a9 → a8 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26315_aux

theorem PEqualNP.Outside.L_lib_26315 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 5), (1, 5), (1, 8), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26315_aux.key (col 5) (col 0) (h (0, 5) (by simp))
    (col 1) (h (0, 1) (by simp)) (h (1, 5) (by simp))
    (col 3) (h (0, 3) (by simp)) (h (3, 5) (by simp))
    (col 6) (h (3, 6) (by simp)) (h (5, 6) (by simp))
    (col 2) (h (2, 5) (by simp)) (h (2, 6) (by simp))
    (col 4) (h (2, 4) (by simp)) (h (4, 5) (by simp))
    (col 7) (h (4, 7) (by simp)) (h (5, 7) (by simp))
    (col 8) (h (1, 8) (by simp)) (h (4, 8) (by simp))
    (col 9) (h (4, 9) (by simp)) (h (7, 9) (by simp)) (h (8, 9) (by simp))
