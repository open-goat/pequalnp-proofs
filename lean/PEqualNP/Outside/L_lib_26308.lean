import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26308

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    ¬ (a0 ≠ a1 ∧ a0 ≠ a6 ∧ a0 ≠ a8 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a6 ∧ a1 ≠ a7 ∧
       a2 ≠ a3 ∧ a2 ≠ a5 ∧ a2 ≠ a7 ∧ a3 ≠ a9 ∧ a4 ≠ a7 ∧ a4 ≠ a8 ∧ a4 ≠ a9 ∧ a5 ≠ a6 ∧
       a5 ≠ a9 ∧ a8 ≠ a9) := by
  decide +kernel

end PEqualNP.Outside.L_lib_26308

open PEqualNP.Outside.L_lib_26308 in

theorem PEqualNP.Outside.L_lib_26308 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 7), (3, 9), (4, 7), (4, 8), (4, 9), (5, 6), (5, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  refine key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) ?_
  exact ⟨h (0,1) (by simp), h (0,6) (by simp), h (0,8) (by simp), h (1,2) (by simp),
    h (1,3) (by simp), h (1,4) (by simp), h (1,6) (by simp), h (1,7) (by simp),
    h (2,3) (by simp), h (2,5) (by simp), h (2,7) (by simp), h (3,9) (by simp),
    h (4,7) (by simp), h (4,8) (by simp), h (4,9) (by simp), h (5,6) (by simp),
    h (5,9) (by simp), h (8,9) (by simp)⟩
