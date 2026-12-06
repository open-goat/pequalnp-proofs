import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27709 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have h1 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have h2 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h3 : col 0 ≠ col 12 := h (0, 12) (by simp)
  have h4 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have h5 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have h6 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have h7 : col 2 ≠ col 3 := h (2, 3) (by simp)
  have h8 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have h9 : col 2 ≠ col 10 := h (2, 10) (by simp)
  have h10 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h11 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have h12 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have h13 : col 4 ≠ col 5 := h (4, 5) (by simp)
  have h14 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have h15 : col 4 ≠ col 12 := h (4, 12) (by simp)
  have h16 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have h17 : col 5 ≠ col 10 := h (5, 10) (by simp)
  have h18 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have h19 : col 6 ≠ col 11 := h (6, 11) (by simp)
  have h20 : col 7 ≠ col 8 := h (7, 8) (by simp)
  have h21 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have h22 : col 8 ≠ col 9 := h (8, 9) (by simp)
  have h23 : col 9 ≠ col 10 := h (9, 10) (by simp)
  have h24 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have h25 : col 11 ≠ col 12 := h (11, 12) (by simp)
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h0 (c0.trans c1.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h14 (c4.trans c9.symm)
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h19 (c6.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h12 (c3.trans c11.symm)
  exact h5 (c1.trans c6.symm)
  exact h18 (c6.trans c7.symm)
  exact h11 (c3.trans c8.symm)
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h18 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h24 (c10.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h9 (c2.trans c10.symm)
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  exact h8 (c2.trans c7.symm)
  exact h5 (c1.trans c6.symm)
  exact h16 (c5.trans c6.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h6 (c1.trans c9.symm)
  exact h14 (c4.trans c9.symm)
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h14 (c4.trans c9.symm)
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h13 (c4.trans c5.symm)
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h19 (c6.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h18 (c6.trans c7.symm)
  exact h5 (c1.trans c6.symm)
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h10 (c3.trans c4.symm)
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h14 (c4.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h18 (c6.trans c7.symm)
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h3 (c0.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h24 (c10.trans c11.symm)
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  exact h20 (c7.trans c8.symm)
  exact h16 (c5.trans c6.symm)
  exact h5 (c1.trans c6.symm)
  exact h13 (c4.trans c5.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h10 (c3.trans c4.symm)
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  exact h11 (c3.trans c8.symm)
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h21 (c7.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h22 (c8.trans c9.symm)
  exact h8 (c2.trans c7.symm)
  exact h20 (c7.trans c8.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h20 (c7.trans c8.symm)
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h5 (c1.trans c6.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h25 (c11.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h19 (c6.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h18 (c6.trans c7.symm)
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h17 (c5.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h5 (c1.trans c6.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h20 (c7.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h24 (c10.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h15 (c4.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h22 (c8.trans c9.symm)
  exact h18 (c6.trans c7.symm)
  exact h8 (c2.trans c7.symm)
  exact h16 (c5.trans c6.symm)
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h17 (c5.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h14 (c4.trans c9.symm)
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  exact h7 (c2.trans c3.symm)
  exact h0 (c0.trans c1.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h6 (c1.trans c9.symm)
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h16 (c5.trans c6.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  exact h18 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h25 (c11.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h12 (c3.trans c11.symm)
  exact h24 (c10.trans c11.symm)
  exact h6 (c1.trans c9.symm)
  exact h2 (c0.trans c8.symm)
  exact h20 (c7.trans c8.symm)
  exact h5 (c1.trans c6.symm)
  exact h1 (c0.trans c5.symm)
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h14 (c4.trans c9.symm)
  exact h10 (c3.trans c4.symm)
  exact h6 (c1.trans c9.symm)
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h18 (c6.trans c7.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h19 (c6.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h21 (c7.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h5 (c1.trans c6.symm)
  exact h8 (c2.trans c7.symm)
  exact h20 (c7.trans c8.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h20 (c7.trans c8.symm)
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h15 (c4.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h14 (c4.trans c9.symm)
  exact h10 (c3.trans c4.symm)
  exact h6 (c1.trans c9.symm)
  exact h2 (c0.trans c8.symm)
  exact h11 (c3.trans c8.symm)
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h17 (c5.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  exact h14 (c4.trans c9.symm)
  exact h2 (c0.trans c8.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h5 (c1.trans c6.symm)
  exact h16 (c5.trans c6.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h24 (c10.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h15 (c4.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h12 (c3.trans c11.symm)
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h2 (c0.trans c8.symm)
  exact h8 (c2.trans c7.symm)
  exact h18 (c6.trans c7.symm)
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  exact h14 (c4.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h17 (c5.trans c10.symm)
  exact h9 (c2.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h6 (c1.trans c9.symm)
  exact h22 (c8.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h10 (c3.trans c4.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h21 (c7.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h14 (c4.trans c9.symm)
  exact h20 (c7.trans c8.symm)
  exact h8 (c2.trans c7.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h5 (c1.trans c6.symm)
  exact h18 (c6.trans c7.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h25 (c11.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h12 (c3.trans c11.symm)
  exact h19 (c6.trans c11.symm)
  exact h8 (c2.trans c7.symm)
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h7 (c2.trans c3.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h1 (c0.trans c5.symm)
  exact h10 (c3.trans c4.symm)
  exact h14 (c4.trans c9.symm)
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h13 (c4.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h14 (c4.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  exact h17 (c5.trans c10.symm)
  exact h23 (c9.trans c10.symm)
  exact h1 (c0.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h16 (c5.trans c6.symm)
  exact h5 (c1.trans c6.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h8 (c2.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h9 (c2.trans c10.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h25 (c11.trans c12.symm)
  exact h15 (c4.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h24 (c10.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h23 (c9.trans c10.symm)
  exact h20 (c7.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  exact h18 (c6.trans c7.symm)
  exact h13 (c4.trans c5.symm)
  exact h1 (c0.trans c5.symm)
  exact h10 (c3.trans c4.symm)
  exact h4 (c1.trans c2.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h11 (c3.trans c8.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h18 (c6.trans c7.symm)
  exact h5 (c1.trans c6.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h21 (c7.trans c12.symm)
  exact h25 (c11.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h19 (c6.trans c11.symm)
  exact h20 (c7.trans c8.symm)
  exact h8 (c2.trans c7.symm)
  exact h2 (c0.trans c8.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h20 (c7.trans c8.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h22 (c8.trans c9.symm)
  exact h6 (c1.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h15 (c4.trans c12.symm)
  exact h21 (c7.trans c12.symm)
  exact h3 (c0.trans c12.symm)
  exact h10 (c3.trans c4.symm)
  exact h14 (c4.trans c9.symm)
  exact h8 (c2.trans c7.symm)
  exact h11 (c3.trans c8.symm)
  exact h2 (c0.trans c8.symm)
  exact h7 (c2.trans c3.symm)
  exact h0 (c0.trans c1.symm)
