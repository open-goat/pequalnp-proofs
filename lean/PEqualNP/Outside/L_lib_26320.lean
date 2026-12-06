import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26320 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ i j : ℕ, (i, j) ∈ [(0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 9), (7, 9)] → (col i).val ≠ (col j).val := by
    intro i j hij hv
    exact h (i, j) hij (Fin.ext hv)
  have h1 := key 0 3 (by simp)
  have h2 := key 0 5 (by simp)
  have h3 := key 0 6 (by simp)
  have h4 := key 0 8 (by simp)
  have h5 := key 0 9 (by simp)
  have h6 := key 1 2 (by simp)
  have h7 := key 1 5 (by simp)
  have h8 := key 1 8 (by simp)
  have h9 := key 2 3 (by simp)
  have h10 := key 2 4 (by simp)
  have h11 := key 3 5 (by simp)
  have h12 := key 4 6 (by simp)
  have h13 := key 4 7 (by simp)
  have h14 := key 4 8 (by simp)
  have h15 := key 5 6 (by simp)
  have h16 := key 5 7 (by simp)
  have h17 := key 5 9 (by simp)
  have h18 := key 7 9 (by simp)
  have b : ∀ i, (col i).val < 3 := fun i => (col i).isLt
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4
  have := b 5; have := b 6; have := b 7; have := b 8; have := b 9
  omega
