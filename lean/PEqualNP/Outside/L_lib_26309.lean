import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26309_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

end PEqualNP.Outside.L_lib_26309_aux

open PEqualNP.Outside.L_lib_26309_aux in
theorem PEqualNP.Outside.L_lib_26309 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 8), (0, 9), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (4, 8), (4, 9), (5, 6), (5, 7), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_1 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have e0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e0_8 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e0_9 : col 0 ≠ col 9 := h (0, 9) (by simp)
  have e1_5 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e1_6 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have e2_5 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have e2_7 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have e3_4 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have e3_6 : col 3 ≠ col 6 := h (3, 6) (by simp)
  have e3_7 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have e4_8 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have e4_9 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e5_6 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have e5_7 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have e6_7 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have e8_9 : col 8 ≠ col 9 := h (8, 9) (by simp)
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  generalize col 9 = a9 at *
  clear h
  rcases fin3 a0 with rfl | rfl | rfl
  · rcases fin3 a1 with rfl | rfl | rfl
    · exact e0_1 rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e5_6 rfl
        · exact e1_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e5_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e0_2 rfl
            · exact e2_7 rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · exact e3_4 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e0_8 rfl
                  · exact e4_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e0_9 rfl
                    · exact e4_9 rfl
                    · exact e8_9 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e0_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e0_9 rfl
                    · exact e8_9 rfl
                    · exact e4_9 rfl
                  · exact e4_8 rfl
              · exact e3_7 rfl
              · exact e3_6 rfl
          · exact e6_7 rfl
      · exact e1_5 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e6_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e0_2 rfl
            · exact e2_7 rfl
            · exact e2_5 rfl
          · exact e5_7 rfl
        · exact e1_6 rfl
        · exact e5_6 rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e5_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e5_7 rfl
          · exact e6_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e0_2 rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · exact e3_4 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e0_8 rfl
                  · exact e4_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e0_9 rfl
                    · exact e4_9 rfl
                    · exact e8_9 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e0_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e0_9 rfl
                    · exact e8_9 rfl
                    · exact e4_9 rfl
                  · exact e4_8 rfl
              · exact e3_6 rfl
              · exact e3_7 rfl
            · exact e2_7 rfl
        · exact e1_6 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e6_7 rfl
          · exact e5_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e0_2 rfl
            · exact e2_5 rfl
            · exact e2_7 rfl
        · exact e5_6 rfl
        · exact e1_6 rfl
      · exact e1_5 rfl
  · rcases fin3 a1 with rfl | rfl | rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · exact e1_5 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e1_6 rfl
        · exact e5_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_7 rfl
            · exact e0_2 rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · exact e3_7 rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e0_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e4_9 rfl
                    · exact e0_9 rfl
                    · exact e8_9 rfl
                · exact e3_4 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e8_9 rfl
                    · exact e0_9 rfl
                    · exact e4_9 rfl
                  · exact e0_8 rfl
                  · exact e4_8 rfl
              · exact e3_6 rfl
          · exact e5_7 rfl
          · exact e6_7 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e1_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_7 rfl
            · exact e0_2 rfl
            · exact e2_5 rfl
          · exact e6_7 rfl
          · exact e5_7 rfl
        · exact e5_6 rfl
    · exact e0_1 rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e5_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e5_7 rfl
          · exact e6_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_5 rfl
            · exact e0_2 rfl
            · exact e2_7 rfl
        · exact e1_6 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e6_7 rfl
          · exact e5_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · exact e3_6 rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e0_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e4_9 rfl
                    · exact e0_9 rfl
                    · exact e8_9 rfl
                · exact e3_4 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e8_9 rfl
                    · exact e0_9 rfl
                    · exact e4_9 rfl
                  · exact e0_8 rfl
                  · exact e4_8 rfl
              · exact e3_7 rfl
            · exact e0_2 rfl
            · exact e2_7 rfl
        · exact e5_6 rfl
        · exact e1_6 rfl
      · exact e1_5 rfl
  · rcases fin3 a1 with rfl | rfl | rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · exact e1_5 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e1_6 rfl
        · exact e5_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_7 rfl
            · exact e2_5 rfl
            · exact e0_2 rfl
          · exact e5_7 rfl
          · exact e6_7 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e1_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_7 rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · exact e3_7 rfl
              · exact e3_6 rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e4_9 rfl
                    · exact e8_9 rfl
                    · exact e0_9 rfl
                  · exact e0_8 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e8_9 rfl
                    · exact e4_9 rfl
                    · exact e0_9 rfl
                  · exact e4_8 rfl
                  · exact e0_8 rfl
                · exact e3_4 rfl
            · exact e0_2 rfl
          · exact e6_7 rfl
          · exact e5_7 rfl
        · exact e5_6 rfl
    · rcases fin3 a5 with rfl | rfl | rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · exact e5_6 rfl
        · exact e1_6 rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e5_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · exact e2_5 rfl
            · exact e2_7 rfl
            · exact e0_2 rfl
          · exact e6_7 rfl
      · exact e1_5 rfl
      · rcases fin3 a6 with rfl | rfl | rfl
        · rcases fin3 a7 with rfl | rfl | rfl
          · exact e6_7 rfl
          · rcases fin3 a2 with rfl | rfl | rfl
            · rcases fin3 a3 with rfl | rfl | rfl
              · exact e3_6 rfl
              · exact e3_7 rfl
              · rcases fin3 a4 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e4_9 rfl
                    · exact e8_9 rfl
                    · exact e0_9 rfl
                  · exact e0_8 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · rcases fin3 a9 with rfl | rfl | rfl
                    · exact e8_9 rfl
                    · exact e4_9 rfl
                    · exact e0_9 rfl
                  · exact e4_8 rfl
                  · exact e0_8 rfl
                · exact e3_4 rfl
            · exact e2_7 rfl
            · exact e0_2 rfl
          · exact e5_7 rfl
        · exact e1_6 rfl
        · exact e5_6 rfl
    · exact e0_1 rfl
