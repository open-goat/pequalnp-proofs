import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26302

lemma key : ∀ a0 a6 : Fin 3, a0 ≠ a6 → ∀ a8 : Fin 3, a0 ≠ a8 → ∀ a9 : Fin 3, a0 ≠ a9 →
    ∀ a7 : Fin 3, a6 ≠ a7 → a7 ≠ a9 → ∀ a5 : Fin 3, a5 ≠ a6 →
    ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a7 → a3 ≠ a8 → a3 ≠ a9 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a7 → a2 ≠ a8 →
    ∀ a4 : Fin 3, a4 ≠ a5 → a4 ≠ a9 →
    ∀ a1 : Fin 3, a1 ≠ a4 → a1 ≠ a8 → a1 ≠ a9 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26302

open PEqualNP.Outside.L_lib_26302 in

theorem PEqualNP.Outside.L_lib_26302 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 9), (1, 4), (1, 8), (1, 9), (2, 3), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (3, 9), (4, 5), (4, 9), (5, 6), (6, 7), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h06 := h (0, 6) (by simp)
  have h08 := h (0, 8) (by simp)
  have h09 := h (0, 9) (by simp)
  have h14 := h (1, 4) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h23 := h (2, 3) (by simp)
  have h27 := h (2, 7) (by simp)
  have h28 := h (2, 8) (by simp)
  have h35 := h (3, 5) (by simp)
  have h37 := h (3, 7) (by simp)
  have h38 := h (3, 8) (by simp)
  have h39 := h (3, 9) (by simp)
  have h45 := h (4, 5) (by simp)
  have h49 := h (4, 9) (by simp)
  have h56 := h (5, 6) (by simp)
  have h67 := h (6, 7) (by simp)
  have h79 := h (7, 9) (by simp)
  exact key _ _ h06 _ h08 _ h09 _ h67 h79 _ h56 _ h35 h37 h38 h39 _ h23 h27 h28 _ h45 h49 _ h14 h18 h19
