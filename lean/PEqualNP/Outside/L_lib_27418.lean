import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27418_aux

def edges : List (Nat × Nat) := [(0, 19), (0, 21), (0, 30), (1, 7), (1, 18), (1, 26), (2, 3), (2, 5), (2, 8), (2, 22), (3, 10), (3, 17), (3, 23), (4, 11), (4, 15), (4, 21), (4, 29), (5, 14), (5, 23), (5, 33), (6, 17), (6, 20), (6, 22), (6, 23), (7, 12), (7, 20), (7, 28), (8, 11), (8, 19), (9, 16), (9, 27), (9, 30), (9, 34), (10, 12), (10, 20), (10, 22), (11, 16), (11, 34), (12, 17), (12, 18), (13, 18), (13, 21), (13, 26), (14, 25), (14, 26), (15, 19), (15, 34), (16, 19), (17, 24), (18, 24), (19, 27), (19, 29), (19, 31), (20, 25), (21, 24), (21, 32), (21, 33), (22, 24), (23, 25), (25, 28), (26, 28), (26, 33), (27, 32), (29, 32), (30, 31), (30, 32), (31, 34)]
def good (col : Nat → Fin 3) : Prop := ∀ e ∈ edges, col e.1 ≠ col e.2

theorem coverThird : ∀ a b : Fin 3, a ≠ b → ∀ x : Fin 3, x = a ∨ x = b ∨ x = (if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2) := by decide

theorem cover : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  intro a b hab
  exact ⟨(if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2), coverThird a b hab⟩

theorem e0 {col : Nat → Fin 3} (h : good col) : col 0 ≠ col 19 := h (0, 19) (by decide)

theorem e1 {col : Nat → Fin 3} (h : good col) : col 0 ≠ col 21 := h (0, 21) (by decide)

theorem e2 {col : Nat → Fin 3} (h : good col) : col 0 ≠ col 30 := h (0, 30) (by decide)

theorem e3 {col : Nat → Fin 3} (h : good col) : col 1 ≠ col 7 := h (1, 7) (by decide)

theorem e4 {col : Nat → Fin 3} (h : good col) : col 1 ≠ col 18 := h (1, 18) (by decide)

theorem e5 {col : Nat → Fin 3} (h : good col) : col 1 ≠ col 26 := h (1, 26) (by decide)

theorem e6 {col : Nat → Fin 3} (h : good col) : col 2 ≠ col 3 := h (2, 3) (by decide)

theorem e7 {col : Nat → Fin 3} (h : good col) : col 2 ≠ col 5 := h (2, 5) (by decide)

theorem e8 {col : Nat → Fin 3} (h : good col) : col 2 ≠ col 8 := h (2, 8) (by decide)

theorem e9 {col : Nat → Fin 3} (h : good col) : col 2 ≠ col 22 := h (2, 22) (by decide)

theorem e10 {col : Nat → Fin 3} (h : good col) : col 3 ≠ col 10 := h (3, 10) (by decide)

theorem e11 {col : Nat → Fin 3} (h : good col) : col 3 ≠ col 17 := h (3, 17) (by decide)

theorem e12 {col : Nat → Fin 3} (h : good col) : col 3 ≠ col 23 := h (3, 23) (by decide)

theorem e13 {col : Nat → Fin 3} (h : good col) : col 4 ≠ col 11 := h (4, 11) (by decide)

theorem e14 {col : Nat → Fin 3} (h : good col) : col 4 ≠ col 15 := h (4, 15) (by decide)

theorem e15 {col : Nat → Fin 3} (h : good col) : col 4 ≠ col 21 := h (4, 21) (by decide)

theorem e16 {col : Nat → Fin 3} (h : good col) : col 4 ≠ col 29 := h (4, 29) (by decide)

theorem e17 {col : Nat → Fin 3} (h : good col) : col 5 ≠ col 14 := h (5, 14) (by decide)

theorem e18 {col : Nat → Fin 3} (h : good col) : col 5 ≠ col 23 := h (5, 23) (by decide)

theorem e19 {col : Nat → Fin 3} (h : good col) : col 5 ≠ col 33 := h (5, 33) (by decide)

theorem e20 {col : Nat → Fin 3} (h : good col) : col 6 ≠ col 17 := h (6, 17) (by decide)

theorem e21 {col : Nat → Fin 3} (h : good col) : col 6 ≠ col 20 := h (6, 20) (by decide)

theorem e22 {col : Nat → Fin 3} (h : good col) : col 6 ≠ col 22 := h (6, 22) (by decide)

theorem e23 {col : Nat → Fin 3} (h : good col) : col 6 ≠ col 23 := h (6, 23) (by decide)

theorem e24 {col : Nat → Fin 3} (h : good col) : col 7 ≠ col 12 := h (7, 12) (by decide)

theorem e25 {col : Nat → Fin 3} (h : good col) : col 7 ≠ col 20 := h (7, 20) (by decide)

theorem e26 {col : Nat → Fin 3} (h : good col) : col 7 ≠ col 28 := h (7, 28) (by decide)

theorem e27 {col : Nat → Fin 3} (h : good col) : col 8 ≠ col 11 := h (8, 11) (by decide)

theorem e28 {col : Nat → Fin 3} (h : good col) : col 8 ≠ col 19 := h (8, 19) (by decide)

theorem e29 {col : Nat → Fin 3} (h : good col) : col 9 ≠ col 16 := h (9, 16) (by decide)

theorem e30 {col : Nat → Fin 3} (h : good col) : col 9 ≠ col 27 := h (9, 27) (by decide)

theorem e31 {col : Nat → Fin 3} (h : good col) : col 9 ≠ col 30 := h (9, 30) (by decide)

theorem e32 {col : Nat → Fin 3} (h : good col) : col 9 ≠ col 34 := h (9, 34) (by decide)

theorem e33 {col : Nat → Fin 3} (h : good col) : col 10 ≠ col 12 := h (10, 12) (by decide)

theorem e34 {col : Nat → Fin 3} (h : good col) : col 10 ≠ col 20 := h (10, 20) (by decide)

theorem e35 {col : Nat → Fin 3} (h : good col) : col 10 ≠ col 22 := h (10, 22) (by decide)

theorem e36 {col : Nat → Fin 3} (h : good col) : col 11 ≠ col 16 := h (11, 16) (by decide)

theorem e37 {col : Nat → Fin 3} (h : good col) : col 11 ≠ col 34 := h (11, 34) (by decide)

theorem e38 {col : Nat → Fin 3} (h : good col) : col 12 ≠ col 17 := h (12, 17) (by decide)

theorem e39 {col : Nat → Fin 3} (h : good col) : col 12 ≠ col 18 := h (12, 18) (by decide)

theorem e40 {col : Nat → Fin 3} (h : good col) : col 13 ≠ col 18 := h (13, 18) (by decide)

theorem e41 {col : Nat → Fin 3} (h : good col) : col 13 ≠ col 21 := h (13, 21) (by decide)

theorem e42 {col : Nat → Fin 3} (h : good col) : col 13 ≠ col 26 := h (13, 26) (by decide)

theorem e43 {col : Nat → Fin 3} (h : good col) : col 14 ≠ col 25 := h (14, 25) (by decide)

theorem e44 {col : Nat → Fin 3} (h : good col) : col 14 ≠ col 26 := h (14, 26) (by decide)

theorem e45 {col : Nat → Fin 3} (h : good col) : col 15 ≠ col 19 := h (15, 19) (by decide)

theorem e46 {col : Nat → Fin 3} (h : good col) : col 15 ≠ col 34 := h (15, 34) (by decide)

theorem e47 {col : Nat → Fin 3} (h : good col) : col 16 ≠ col 19 := h (16, 19) (by decide)

theorem e48 {col : Nat → Fin 3} (h : good col) : col 17 ≠ col 24 := h (17, 24) (by decide)

theorem e49 {col : Nat → Fin 3} (h : good col) : col 18 ≠ col 24 := h (18, 24) (by decide)

theorem e50 {col : Nat → Fin 3} (h : good col) : col 19 ≠ col 27 := h (19, 27) (by decide)

theorem e51 {col : Nat → Fin 3} (h : good col) : col 19 ≠ col 29 := h (19, 29) (by decide)

theorem e52 {col : Nat → Fin 3} (h : good col) : col 19 ≠ col 31 := h (19, 31) (by decide)

theorem e53 {col : Nat → Fin 3} (h : good col) : col 20 ≠ col 25 := h (20, 25) (by decide)

theorem e54 {col : Nat → Fin 3} (h : good col) : col 21 ≠ col 24 := h (21, 24) (by decide)

theorem e55 {col : Nat → Fin 3} (h : good col) : col 21 ≠ col 32 := h (21, 32) (by decide)

theorem e56 {col : Nat → Fin 3} (h : good col) : col 21 ≠ col 33 := h (21, 33) (by decide)

theorem e57 {col : Nat → Fin 3} (h : good col) : col 22 ≠ col 24 := h (22, 24) (by decide)

theorem e58 {col : Nat → Fin 3} (h : good col) : col 23 ≠ col 25 := h (23, 25) (by decide)

theorem e59 {col : Nat → Fin 3} (h : good col) : col 25 ≠ col 28 := h (25, 28) (by decide)

theorem e60 {col : Nat → Fin 3} (h : good col) : col 26 ≠ col 28 := h (26, 28) (by decide)

theorem e61 {col : Nat → Fin 3} (h : good col) : col 26 ≠ col 33 := h (26, 33) (by decide)

theorem e62 {col : Nat → Fin 3} (h : good col) : col 27 ≠ col 32 := h (27, 32) (by decide)

theorem e63 {col : Nat → Fin 3} (h : good col) : col 29 ≠ col 32 := h (29, 32) (by decide)

theorem e64 {col : Nat → Fin 3} (h : good col) : col 30 ≠ col 31 := h (30, 31) (by decide)

theorem e65 {col : Nat → Fin 3} (h : good col) : col 30 ≠ col 32 := h (30, 32) (by decide)

theorem e66 {col : Nat → Fin 3} (h : good col) : col 31 ≠ col 34 := h (31, 34) (by decide)

set_option maxHeartbeats 8000000 in
theorem force2 {col : Nat → Fin 3} (h : good col) : col 2 = col 21 := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨c, casesC⟩ := cover (col 2) (col 21) ne
  have h2 : col 2 = col 2 := rfl
  have h21 : col 21 = col 21 := rfl
  rcases casesC (col 24) with h24 | h24 | h24
  · rcases casesC (col 18) with h18 | h18 | h18
    · exact e49 h (h18.trans h24.symm)
    · rcases casesC (col 17) with h17 | h17 | h17
      · exact e48 h (h17.trans h24.symm)
      · rcases casesC (col 3) with h3 | h3 | h3
        · exact e6 h (h2.trans h3.symm)
        · exact e11 h (h3.trans h17.symm)
        · rcases casesC (col 23) with h23 | h23 | h23
          · rcases casesC (col 6) with h6 | h6 | h6
            · exact e23 h (h6.trans h23.symm)
            · exact e20 h (h6.trans h17.symm)
            · rcases casesC (col 22) with h22 | h22 | h22
              · exact e9 h (h2.trans h22.symm)
              · rcases casesC (col 10) with h10 | h10 | h10
                · rcases casesC (col 20) with h20 | h20 | h20
                  · exact e34 h (h10.trans h20.symm)
                  · rcases casesC (col 25) with h25 | h25 | h25
                    · exact e58 h (h23.trans h25.symm)
                    · exact e53 h (h20.trans h25.symm)
                    · rcases casesC (col 12) with h12 | h12 | h12
                      · exact e33 h (h10.trans h12.symm)
                      · exact e38 h (h12.trans h17.symm)
                      · rcases casesC (col 7) with h7 | h7 | h7
                        · rcases casesC (col 28) with h28 | h28 | h28
                          · exact e26 h (h7.trans h28.symm)
                          · rcases casesC (col 1) with h1 | h1 | h1
                            · exact e3 h (h1.trans h7.symm)
                            · exact e4 h (h1.trans h18.symm)
                            · rcases casesC (col 26) with h26 | h26 | h26
                              · rcases casesC (col 33) with h33 | h33 | h33
                                · exact e61 h (h26.trans h33.symm)
                                · exact e56 h (h21.trans h33.symm)
                                · rcases casesC (col 14) with h14 | h14 | h14
                                  · exact e44 h (h14.trans h26.symm)
                                  · rcases casesC (col 5) with h5 | h5 | h5
                                    · exact e7 h (h2.trans h5.symm)
                                    · exact e17 h (h5.trans h14.symm)
                                    · exact e19 h (h5.trans h33.symm)
                                  · exact e43 h (h14.trans h25.symm)
                              · exact e60 h (h26.trans h28.symm)
                              · exact e5 h (h1.trans h26.symm)
                          · exact e59 h (h25.trans h28.symm)
                        · exact e25 h (h7.trans h20.symm)
                        · exact e24 h (h7.trans h12.symm)
                  · exact e21 h (h6.trans h20.symm)
                · exact e35 h (h10.trans h22.symm)
                · exact e10 h (h3.trans h10.symm)
              · exact e22 h (h6.trans h22.symm)
          · rcases casesC (col 5) with h5 | h5 | h5
            · exact e7 h (h2.trans h5.symm)
            · exact e18 h (h5.trans h23.symm)
            · rcases casesC (col 33) with h33 | h33 | h33
              · rcases casesC (col 26) with h26 | h26 | h26
                · exact e61 h (h26.trans h33.symm)
                · rcases casesC (col 14) with h14 | h14 | h14
                  · rcases casesC (col 25) with h25 | h25 | h25
                    · exact e43 h (h14.trans h25.symm)
                    · exact e58 h (h23.trans h25.symm)
                    · rcases casesC (col 28) with h28 | h28 | h28
                      · rcases casesC (col 20) with h20 | h20 | h20
                        · rcases casesC (col 10) with h10 | h10 | h10
                          · exact e34 h (h10.trans h20.symm)
                          · rcases casesC (col 22) with h22 | h22 | h22
                            · exact e9 h (h2.trans h22.symm)
                            · exact e35 h (h10.trans h22.symm)
                            · rcases casesC (col 6) with h6 | h6 | h6
                              · exact e21 h (h6.trans h20.symm)
                              · exact e20 h (h6.trans h17.symm)
                              · exact e22 h (h6.trans h22.symm)
                          · exact e10 h (h3.trans h10.symm)
                        · rcases casesC (col 10) with h10 | h10 | h10
                          · rcases casesC (col 7) with h7 | h7 | h7
                            · exact e26 h (h7.trans h28.symm)
                            · exact e25 h (h7.trans h20.symm)
                            · rcases casesC (col 12) with h12 | h12 | h12
                              · exact e33 h (h10.trans h12.symm)
                              · exact e38 h (h12.trans h17.symm)
                              · exact e24 h (h7.trans h12.symm)
                          · exact e34 h (h10.trans h20.symm)
                          · exact e10 h (h3.trans h10.symm)
                        · exact e53 h (h20.trans h25.symm)
                      · exact e60 h (h26.trans h28.symm)
                      · exact e59 h (h25.trans h28.symm)
                  · exact e44 h (h14.trans h26.symm)
                  · exact e17 h (h5.trans h14.symm)
                · rcases casesC (col 1) with h1 | h1 | h1
                  · rcases casesC (col 13) with h13 | h13 | h13
                    · rcases casesC (col 25) with h25 | h25 | h25
                      · rcases casesC (col 28) with h28 | h28 | h28
                        · exact e59 h (h25.trans h28.symm)
                        · rcases casesC (col 7) with h7 | h7 | h7
                          · exact e3 h (h1.trans h7.symm)
                          · exact e26 h (h7.trans h28.symm)
                          · rcases casesC (col 20) with h20 | h20 | h20
                            · exact e53 h (h20.trans h25.symm)
                            · rcases casesC (col 10) with h10 | h10 | h10
                              · rcases casesC (col 12) with h12 | h12 | h12
                                · exact e33 h (h10.trans h12.symm)
                                · exact e38 h (h12.trans h17.symm)
                                · exact e24 h (h7.trans h12.symm)
                              · exact e34 h (h10.trans h20.symm)
                              · exact e10 h (h3.trans h10.symm)
                            · exact e25 h (h7.trans h20.symm)
                        · exact e60 h (h26.trans h28.symm)
                      · exact e58 h (h23.trans h25.symm)
                      · rcases casesC (col 20) with h20 | h20 | h20
                        · rcases casesC (col 10) with h10 | h10 | h10
                          · exact e34 h (h10.trans h20.symm)
                          · rcases casesC (col 22) with h22 | h22 | h22
                            · exact e9 h (h2.trans h22.symm)
                            · exact e35 h (h10.trans h22.symm)
                            · rcases casesC (col 6) with h6 | h6 | h6
                              · exact e21 h (h6.trans h20.symm)
                              · exact e20 h (h6.trans h17.symm)
                              · exact e22 h (h6.trans h22.symm)
                          · exact e10 h (h3.trans h10.symm)
                        · rcases casesC (col 10) with h10 | h10 | h10
                          · rcases casesC (col 7) with h7 | h7 | h7
                            · exact e3 h (h1.trans h7.symm)
                            · exact e25 h (h7.trans h20.symm)
                            · rcases casesC (col 12) with h12 | h12 | h12
                              · exact e33 h (h10.trans h12.symm)
                              · exact e38 h (h12.trans h17.symm)
                              · exact e24 h (h7.trans h12.symm)
                          · exact e34 h (h10.trans h20.symm)
                          · exact e10 h (h3.trans h10.symm)
                        · exact e53 h (h20.trans h25.symm)
                    · exact e40 h (h13.trans h18.symm)
                    · exact e42 h (h13.trans h26.symm)
                  · exact e4 h (h1.trans h18.symm)
                  · exact e5 h (h1.trans h26.symm)
              · exact e56 h (h21.trans h33.symm)
              · exact e19 h (h5.trans h33.symm)
          · exact e12 h (h3.trans h23.symm)
      · rcases casesC (col 12) with h12 | h12 | h12
        · rcases casesC (col 3) with h3 | h3 | h3
          · exact e6 h (h2.trans h3.symm)
          · rcases casesC (col 10) with h10 | h10 | h10
            · exact e33 h (h10.trans h12.symm)
            · exact e10 h (h3.trans h10.symm)
            · rcases casesC (col 22) with h22 | h22 | h22
              · exact e9 h (h2.trans h22.symm)
              · rcases casesC (col 6) with h6 | h6 | h6
                · rcases casesC (col 23) with h23 | h23 | h23
                  · exact e23 h (h6.trans h23.symm)
                  · exact e12 h (h3.trans h23.symm)
                  · rcases casesC (col 20) with h20 | h20 | h20
                    · exact e21 h (h6.trans h20.symm)
                    · rcases casesC (col 25) with h25 | h25 | h25
                      · rcases casesC (col 7) with h7 | h7 | h7
                        · exact e24 h (h7.trans h12.symm)
                        · exact e25 h (h7.trans h20.symm)
                        · rcases casesC (col 5) with h5 | h5 | h5
                          · exact e7 h (h2.trans h5.symm)
                          · rcases casesC (col 28) with h28 | h28 | h28
                            · exact e59 h (h25.trans h28.symm)
                            · rcases casesC (col 14) with h14 | h14 | h14
                              · exact e43 h (h14.trans h25.symm)
                              · exact e17 h (h5.trans h14.symm)
                              · rcases casesC (col 26) with h26 | h26 | h26
                                · rcases casesC (col 1) with h1 | h1 | h1
                                  · exact e5 h (h1.trans h26.symm)
                                  · exact e4 h (h1.trans h18.symm)
                                  · exact e3 h (h1.trans h7.symm)
                                · exact e60 h (h26.trans h28.symm)
                                · exact e44 h (h14.trans h26.symm)
                            · exact e26 h (h7.trans h28.symm)
                          · exact e18 h (h5.trans h23.symm)
                      · exact e53 h (h20.trans h25.symm)
                      · exact e58 h (h23.trans h25.symm)
                    · exact e34 h (h10.trans h20.symm)
                · exact e22 h (h6.trans h22.symm)
                · exact e20 h (h6.trans h17.symm)
              · exact e35 h (h10.trans h22.symm)
          · exact e11 h (h3.trans h17.symm)
        · exact e39 h (h12.trans h18.symm)
        · exact e38 h (h12.trans h17.symm)
    · rcases casesC (col 13) with h13 | h13 | h13
      · rcases casesC (col 26) with h26 | h26 | h26
        · exact e42 h (h13.trans h26.symm)
        · rcases casesC (col 1) with h1 | h1 | h1
          · rcases casesC (col 17) with h17 | h17 | h17
            · exact e48 h (h17.trans h24.symm)
            · rcases casesC (col 12) with h12 | h12 | h12
              · rcases casesC (col 3) with h3 | h3 | h3
                · exact e6 h (h2.trans h3.symm)
                · exact e11 h (h3.trans h17.symm)
                · rcases casesC (col 10) with h10 | h10 | h10
                  · exact e33 h (h10.trans h12.symm)
                  · rcases casesC (col 22) with h22 | h22 | h22
                    · exact e9 h (h2.trans h22.symm)
                    · exact e35 h (h10.trans h22.symm)
                    · rcases casesC (col 6) with h6 | h6 | h6
                      · rcases casesC (col 23) with h23 | h23 | h23
                        · exact e23 h (h6.trans h23.symm)
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · exact e21 h (h6.trans h20.symm)
                          · exact e34 h (h10.trans h20.symm)
                          · rcases casesC (col 25) with h25 | h25 | h25
                            · rcases casesC (col 5) with h5 | h5 | h5
                              · exact e7 h (h2.trans h5.symm)
                              · exact e18 h (h5.trans h23.symm)
                              · rcases casesC (col 14) with h14 | h14 | h14
                                · exact e43 h (h14.trans h25.symm)
                                · exact e44 h (h14.trans h26.symm)
                                · exact e17 h (h5.trans h14.symm)
                            · exact e58 h (h23.trans h25.symm)
                            · exact e53 h (h20.trans h25.symm)
                        · exact e12 h (h3.trans h23.symm)
                      · exact e20 h (h6.trans h17.symm)
                      · exact e22 h (h6.trans h22.symm)
                  · exact e10 h (h3.trans h10.symm)
              · exact e38 h (h12.trans h17.symm)
              · exact e39 h (h12.trans h18.symm)
            · rcases casesC (col 3) with h3 | h3 | h3
              · exact e6 h (h2.trans h3.symm)
              · rcases casesC (col 23) with h23 | h23 | h23
                · rcases casesC (col 6) with h6 | h6 | h6
                  · exact e23 h (h6.trans h23.symm)
                  · rcases casesC (col 22) with h22 | h22 | h22
                    · exact e9 h (h2.trans h22.symm)
                    · exact e22 h (h6.trans h22.symm)
                    · rcases casesC (col 10) with h10 | h10 | h10
                      · rcases casesC (col 20) with h20 | h20 | h20
                        · exact e34 h (h10.trans h20.symm)
                        · exact e21 h (h6.trans h20.symm)
                        · rcases casesC (col 25) with h25 | h25 | h25
                          · exact e58 h (h23.trans h25.symm)
                          · rcases casesC (col 7) with h7 | h7 | h7
                            · exact e3 h (h1.trans h7.symm)
                            · rcases casesC (col 12) with h12 | h12 | h12
                              · exact e33 h (h10.trans h12.symm)
                              · exact e24 h (h7.trans h12.symm)
                              · exact e38 h (h12.trans h17.symm)
                            · exact e25 h (h7.trans h20.symm)
                          · exact e53 h (h20.trans h25.symm)
                      · exact e10 h (h3.trans h10.symm)
                      · exact e35 h (h10.trans h22.symm)
                  · exact e20 h (h6.trans h17.symm)
                · exact e12 h (h3.trans h23.symm)
                · rcases casesC (col 5) with h5 | h5 | h5
                  · exact e7 h (h2.trans h5.symm)
                  · rcases casesC (col 25) with h25 | h25 | h25
                    · rcases casesC (col 28) with h28 | h28 | h28
                      · exact e59 h (h25.trans h28.symm)
                      · exact e60 h (h26.trans h28.symm)
                      · rcases casesC (col 7) with h7 | h7 | h7
                        · exact e3 h (h1.trans h7.symm)
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · exact e53 h (h20.trans h25.symm)
                          · exact e25 h (h7.trans h20.symm)
                          · rcases casesC (col 10) with h10 | h10 | h10
                            · rcases casesC (col 12) with h12 | h12 | h12
                              · exact e33 h (h10.trans h12.symm)
                              · exact e24 h (h7.trans h12.symm)
                              · exact e38 h (h12.trans h17.symm)
                            · exact e10 h (h3.trans h10.symm)
                            · exact e34 h (h10.trans h20.symm)
                        · exact e26 h (h7.trans h28.symm)
                    · rcases casesC (col 20) with h20 | h20 | h20
                      · rcases casesC (col 10) with h10 | h10 | h10
                        · exact e34 h (h10.trans h20.symm)
                        · exact e10 h (h3.trans h10.symm)
                        · rcases casesC (col 22) with h22 | h22 | h22
                          · exact e9 h (h2.trans h22.symm)
                          · rcases casesC (col 6) with h6 | h6 | h6
                            · exact e21 h (h6.trans h20.symm)
                            · exact e22 h (h6.trans h22.symm)
                            · exact e20 h (h6.trans h17.symm)
                          · exact e35 h (h10.trans h22.symm)
                      · exact e53 h (h20.trans h25.symm)
                      · rcases casesC (col 10) with h10 | h10 | h10
                        · rcases casesC (col 7) with h7 | h7 | h7
                          · exact e3 h (h1.trans h7.symm)
                          · rcases casesC (col 12) with h12 | h12 | h12
                            · exact e33 h (h10.trans h12.symm)
                            · exact e24 h (h7.trans h12.symm)
                            · exact e38 h (h12.trans h17.symm)
                          · exact e25 h (h7.trans h20.symm)
                        · exact e10 h (h3.trans h10.symm)
                        · exact e34 h (h10.trans h20.symm)
                    · exact e58 h (h23.trans h25.symm)
                  · exact e18 h (h5.trans h23.symm)
              · exact e11 h (h3.trans h17.symm)
          · exact e5 h (h1.trans h26.symm)
          · exact e4 h (h1.trans h18.symm)
        · rcases casesC (col 33) with h33 | h33 | h33
          · rcases casesC (col 17) with h17 | h17 | h17
            · exact e48 h (h17.trans h24.symm)
            · rcases casesC (col 12) with h12 | h12 | h12
              · rcases casesC (col 3) with h3 | h3 | h3
                · exact e6 h (h2.trans h3.symm)
                · exact e11 h (h3.trans h17.symm)
                · rcases casesC (col 10) with h10 | h10 | h10
                  · exact e33 h (h10.trans h12.symm)
                  · rcases casesC (col 22) with h22 | h22 | h22
                    · exact e9 h (h2.trans h22.symm)
                    · exact e35 h (h10.trans h22.symm)
                    · rcases casesC (col 6) with h6 | h6 | h6
                      · rcases casesC (col 23) with h23 | h23 | h23
                        · exact e23 h (h6.trans h23.symm)
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · exact e21 h (h6.trans h20.symm)
                          · exact e34 h (h10.trans h20.symm)
                          · rcases casesC (col 25) with h25 | h25 | h25
                            · rcases casesC (col 7) with h7 | h7 | h7
                              · exact e24 h (h7.trans h12.symm)
                              · rcases casesC (col 28) with h28 | h28 | h28
                                · exact e59 h (h25.trans h28.symm)
                                · exact e26 h (h7.trans h28.symm)
                                · exact e60 h (h26.trans h28.symm)
                              · exact e25 h (h7.trans h20.symm)
                            · exact e58 h (h23.trans h25.symm)
                            · exact e53 h (h20.trans h25.symm)
                        · exact e12 h (h3.trans h23.symm)
                      · exact e20 h (h6.trans h17.symm)
                      · exact e22 h (h6.trans h22.symm)
                  · exact e10 h (h3.trans h10.symm)
              · exact e38 h (h12.trans h17.symm)
              · exact e39 h (h12.trans h18.symm)
            · rcases casesC (col 3) with h3 | h3 | h3
              · exact e6 h (h2.trans h3.symm)
              · rcases casesC (col 23) with h23 | h23 | h23
                · rcases casesC (col 6) with h6 | h6 | h6
                  · exact e23 h (h6.trans h23.symm)
                  · rcases casesC (col 22) with h22 | h22 | h22
                    · exact e9 h (h2.trans h22.symm)
                    · exact e22 h (h6.trans h22.symm)
                    · rcases casesC (col 10) with h10 | h10 | h10
                      · rcases casesC (col 20) with h20 | h20 | h20
                        · exact e34 h (h10.trans h20.symm)
                        · exact e21 h (h6.trans h20.symm)
                        · rcases casesC (col 25) with h25 | h25 | h25
                          · exact e58 h (h23.trans h25.symm)
                          · rcases casesC (col 28) with h28 | h28 | h28
                            · rcases casesC (col 7) with h7 | h7 | h7
                              · exact e26 h (h7.trans h28.symm)
                              · rcases casesC (col 12) with h12 | h12 | h12
                                · exact e33 h (h10.trans h12.symm)
                                · exact e24 h (h7.trans h12.symm)
                                · exact e38 h (h12.trans h17.symm)
                              · exact e25 h (h7.trans h20.symm)
                            · exact e59 h (h25.trans h28.symm)
                            · exact e60 h (h26.trans h28.symm)
                          · exact e53 h (h20.trans h25.symm)
                      · exact e10 h (h3.trans h10.symm)
                      · exact e35 h (h10.trans h22.symm)
                  · exact e20 h (h6.trans h17.symm)
                · exact e12 h (h3.trans h23.symm)
                · rcases casesC (col 5) with h5 | h5 | h5
                  · exact e7 h (h2.trans h5.symm)
                  · rcases casesC (col 14) with h14 | h14 | h14
                    · rcases casesC (col 25) with h25 | h25 | h25
                      · exact e43 h (h14.trans h25.symm)
                      · rcases casesC (col 28) with h28 | h28 | h28
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · rcases casesC (col 10) with h10 | h10 | h10
                            · exact e34 h (h10.trans h20.symm)
                            · exact e10 h (h3.trans h10.symm)
                            · rcases casesC (col 22) with h22 | h22 | h22
                              · exact e9 h (h2.trans h22.symm)
                              · rcases casesC (col 6) with h6 | h6 | h6
                                · exact e21 h (h6.trans h20.symm)
                                · exact e22 h (h6.trans h22.symm)
                                · exact e20 h (h6.trans h17.symm)
                              · exact e35 h (h10.trans h22.symm)
                          · exact e53 h (h20.trans h25.symm)
                          · rcases casesC (col 10) with h10 | h10 | h10
                            · rcases casesC (col 7) with h7 | h7 | h7
                              · exact e26 h (h7.trans h28.symm)
                              · rcases casesC (col 12) with h12 | h12 | h12
                                · exact e33 h (h10.trans h12.symm)
                                · exact e24 h (h7.trans h12.symm)
                                · exact e38 h (h12.trans h17.symm)
                              · exact e25 h (h7.trans h20.symm)
                            · exact e10 h (h3.trans h10.symm)
                            · exact e34 h (h10.trans h20.symm)
                        · exact e59 h (h25.trans h28.symm)
                        · exact e60 h (h26.trans h28.symm)
                      · exact e58 h (h23.trans h25.symm)
                    · exact e17 h (h5.trans h14.symm)
                    · exact e44 h (h14.trans h26.symm)
                  · exact e18 h (h5.trans h23.symm)
              · exact e11 h (h3.trans h17.symm)
          · exact e56 h (h21.trans h33.symm)
          · exact e61 h (h26.trans h33.symm)
      · exact e41 h (h13.trans h21.symm)
      · exact e40 h (h13.trans h18.symm)
  · exact e54 h (h21.trans h24.symm)
  · rcases casesC (col 22) with h22 | h22 | h22
    · exact e9 h (h2.trans h22.symm)
    · rcases casesC (col 18) with h18 | h18 | h18
      · rcases casesC (col 13) with h13 | h13 | h13
        · exact e40 h (h13.trans h18.symm)
        · exact e41 h (h13.trans h21.symm)
        · rcases casesC (col 26) with h26 | h26 | h26
          · rcases casesC (col 33) with h33 | h33 | h33
            · exact e61 h (h26.trans h33.symm)
            · exact e56 h (h21.trans h33.symm)
            · rcases casesC (col 5) with h5 | h5 | h5
              · exact e7 h (h2.trans h5.symm)
              · rcases casesC (col 14) with h14 | h14 | h14
                · exact e44 h (h14.trans h26.symm)
                · exact e17 h (h5.trans h14.symm)
                · rcases casesC (col 25) with h25 | h25 | h25
                  · rcases casesC (col 23) with h23 | h23 | h23
                    · exact e58 h (h23.trans h25.symm)
                    · exact e18 h (h5.trans h23.symm)
                    · rcases casesC (col 6) with h6 | h6 | h6
                      · rcases casesC (col 17) with h17 | h17 | h17
                        · exact e20 h (h6.trans h17.symm)
                        · rcases casesC (col 3) with h3 | h3 | h3
                          · exact e6 h (h2.trans h3.symm)
                          · exact e11 h (h3.trans h17.symm)
                          · exact e12 h (h3.trans h23.symm)
                        · exact e48 h (h17.trans h24.symm)
                      · exact e22 h (h6.trans h22.symm)
                      · exact e23 h (h6.trans h23.symm)
                  · rcases casesC (col 28) with h28 | h28 | h28
                    · exact e60 h (h26.trans h28.symm)
                    · exact e59 h (h25.trans h28.symm)
                    · rcases casesC (col 20) with h20 | h20 | h20
                      · rcases casesC (col 10) with h10 | h10 | h10
                        · exact e34 h (h10.trans h20.symm)
                        · exact e35 h (h10.trans h22.symm)
                        · rcases casesC (col 12) with h12 | h12 | h12
                          · exact e39 h (h12.trans h18.symm)
                          · rcases casesC (col 7) with h7 | h7 | h7
                            · exact e25 h (h7.trans h20.symm)
                            · exact e24 h (h7.trans h12.symm)
                            · exact e26 h (h7.trans h28.symm)
                          · exact e33 h (h10.trans h12.symm)
                      · exact e53 h (h20.trans h25.symm)
                      · rcases casesC (col 10) with h10 | h10 | h10
                        · rcases casesC (col 6) with h6 | h6 | h6
                          · rcases casesC (col 17) with h17 | h17 | h17
                            · exact e20 h (h6.trans h17.symm)
                            · rcases casesC (col 23) with h23 | h23 | h23
                              · exact e23 h (h6.trans h23.symm)
                              · exact e18 h (h5.trans h23.symm)
                              · rcases casesC (col 3) with h3 | h3 | h3
                                · exact e6 h (h2.trans h3.symm)
                                · exact e11 h (h3.trans h17.symm)
                                · exact e12 h (h3.trans h23.symm)
                            · exact e48 h (h17.trans h24.symm)
                          · exact e22 h (h6.trans h22.symm)
                          · exact e21 h (h6.trans h20.symm)
                        · exact e35 h (h10.trans h22.symm)
                        · exact e34 h (h10.trans h20.symm)
                  · exact e43 h (h14.trans h25.symm)
              · exact e19 h (h5.trans h33.symm)
          · rcases casesC (col 1) with h1 | h1 | h1
            · exact e4 h (h1.trans h18.symm)
            · exact e5 h (h1.trans h26.symm)
            · rcases casesC (col 17) with h17 | h17 | h17
              · rcases casesC (col 6) with h6 | h6 | h6
                · exact e20 h (h6.trans h17.symm)
                · exact e22 h (h6.trans h22.symm)
                · rcases casesC (col 23) with h23 | h23 | h23
                  · rcases casesC (col 25) with h25 | h25 | h25
                    · exact e58 h (h23.trans h25.symm)
                    · rcases casesC (col 20) with h20 | h20 | h20
                      · rcases casesC (col 10) with h10 | h10 | h10
                        · exact e34 h (h10.trans h20.symm)
                        · exact e35 h (h10.trans h22.symm)
                        · rcases casesC (col 7) with h7 | h7 | h7
                          · exact e25 h (h7.trans h20.symm)
                          · rcases casesC (col 12) with h12 | h12 | h12
                            · exact e38 h (h12.trans h17.symm)
                            · exact e24 h (h7.trans h12.symm)
                            · exact e33 h (h10.trans h12.symm)
                          · exact e3 h (h1.trans h7.symm)
                      · exact e53 h (h20.trans h25.symm)
                      · exact e21 h (h6.trans h20.symm)
                    · rcases casesC (col 28) with h28 | h28 | h28
                      · rcases casesC (col 7) with h7 | h7 | h7
                        · exact e26 h (h7.trans h28.symm)
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · rcases casesC (col 10) with h10 | h10 | h10
                            · exact e34 h (h10.trans h20.symm)
                            · exact e35 h (h10.trans h22.symm)
                            · rcases casesC (col 12) with h12 | h12 | h12
                              · exact e38 h (h12.trans h17.symm)
                              · exact e24 h (h7.trans h12.symm)
                              · exact e33 h (h10.trans h12.symm)
                          · exact e25 h (h7.trans h20.symm)
                          · exact e21 h (h6.trans h20.symm)
                        · exact e3 h (h1.trans h7.symm)
                      · exact e60 h (h26.trans h28.symm)
                      · exact e59 h (h25.trans h28.symm)
                  · rcases casesC (col 5) with h5 | h5 | h5
                    · exact e7 h (h2.trans h5.symm)
                    · exact e18 h (h5.trans h23.symm)
                    · rcases casesC (col 14) with h14 | h14 | h14
                      · rcases casesC (col 25) with h25 | h25 | h25
                        · exact e43 h (h14.trans h25.symm)
                        · exact e58 h (h23.trans h25.symm)
                        · rcases casesC (col 28) with h28 | h28 | h28
                          · rcases casesC (col 7) with h7 | h7 | h7
                            · exact e26 h (h7.trans h28.symm)
                            · rcases casesC (col 20) with h20 | h20 | h20
                              · rcases casesC (col 10) with h10 | h10 | h10
                                · exact e34 h (h10.trans h20.symm)
                                · exact e35 h (h10.trans h22.symm)
                                · rcases casesC (col 12) with h12 | h12 | h12
                                  · exact e38 h (h12.trans h17.symm)
                                  · exact e24 h (h7.trans h12.symm)
                                  · exact e33 h (h10.trans h12.symm)
                              · exact e25 h (h7.trans h20.symm)
                              · exact e21 h (h6.trans h20.symm)
                            · exact e3 h (h1.trans h7.symm)
                          · exact e60 h (h26.trans h28.symm)
                          · exact e59 h (h25.trans h28.symm)
                      · exact e44 h (h14.trans h26.symm)
                      · exact e17 h (h5.trans h14.symm)
                  · exact e23 h (h6.trans h23.symm)
              · rcases casesC (col 12) with h12 | h12 | h12
                · exact e39 h (h12.trans h18.symm)
                · exact e38 h (h12.trans h17.symm)
                · rcases casesC (col 10) with h10 | h10 | h10
                  · rcases casesC (col 3) with h3 | h3 | h3
                    · exact e6 h (h2.trans h3.symm)
                    · exact e11 h (h3.trans h17.symm)
                    · rcases casesC (col 23) with h23 | h23 | h23
                      · rcases casesC (col 6) with h6 | h6 | h6
                        · exact e23 h (h6.trans h23.symm)
                        · exact e20 h (h6.trans h17.symm)
                        · rcases casesC (col 20) with h20 | h20 | h20
                          · exact e34 h (h10.trans h20.symm)
                          · rcases casesC (col 25) with h25 | h25 | h25
                            · exact e58 h (h23.trans h25.symm)
                            · exact e53 h (h20.trans h25.symm)
                            · rcases casesC (col 28) with h28 | h28 | h28
                              · rcases casesC (col 7) with h7 | h7 | h7
                                · exact e26 h (h7.trans h28.symm)
                                · exact e25 h (h7.trans h20.symm)
                                · exact e3 h (h1.trans h7.symm)
                              · exact e60 h (h26.trans h28.symm)
                              · exact e59 h (h25.trans h28.symm)
                          · exact e21 h (h6.trans h20.symm)
                      · rcases casesC (col 5) with h5 | h5 | h5
                        · exact e7 h (h2.trans h5.symm)
                        · exact e18 h (h5.trans h23.symm)
                        · rcases casesC (col 14) with h14 | h14 | h14
                          · rcases casesC (col 25) with h25 | h25 | h25
                            · exact e43 h (h14.trans h25.symm)
                            · exact e58 h (h23.trans h25.symm)
                            · rcases casesC (col 20) with h20 | h20 | h20
                              · exact e34 h (h10.trans h20.symm)
                              · rcases casesC (col 28) with h28 | h28 | h28
                                · rcases casesC (col 7) with h7 | h7 | h7
                                  · exact e26 h (h7.trans h28.symm)
                                  · exact e25 h (h7.trans h20.symm)
                                  · exact e3 h (h1.trans h7.symm)
                                · exact e60 h (h26.trans h28.symm)
                                · exact e59 h (h25.trans h28.symm)
                              · exact e53 h (h20.trans h25.symm)
                          · exact e44 h (h14.trans h26.symm)
                          · exact e17 h (h5.trans h14.symm)
                      · exact e12 h (h3.trans h23.symm)
                  · exact e35 h (h10.trans h22.symm)
                  · exact e33 h (h10.trans h12.symm)
              · exact e48 h (h17.trans h24.symm)
          · exact e42 h (h13.trans h26.symm)
      · rcases casesC (col 17) with h17 | h17 | h17
        · rcases casesC (col 12) with h12 | h12 | h12
          · exact e38 h (h12.trans h17.symm)
          · exact e39 h (h12.trans h18.symm)
          · rcases casesC (col 10) with h10 | h10 | h10
            · rcases casesC (col 6) with h6 | h6 | h6
              · exact e20 h (h6.trans h17.symm)
              · exact e22 h (h6.trans h22.symm)
              · rcases casesC (col 20) with h20 | h20 | h20
                · exact e34 h (h10.trans h20.symm)
                · rcases casesC (col 7) with h7 | h7 | h7
                  · rcases casesC (col 1) with h1 | h1 | h1
                    · exact e3 h (h1.trans h7.symm)
                    · exact e4 h (h1.trans h18.symm)
                    · rcases casesC (col 26) with h26 | h26 | h26
                      · rcases casesC (col 33) with h33 | h33 | h33
                        · exact e61 h (h26.trans h33.symm)
                        · exact e56 h (h21.trans h33.symm)
                        · rcases casesC (col 5) with h5 | h5 | h5
                          · exact e7 h (h2.trans h5.symm)
                          · rcases casesC (col 23) with h23 | h23 | h23
                            · rcases casesC (col 25) with h25 | h25 | h25
                              · exact e58 h (h23.trans h25.symm)
                              · exact e53 h (h20.trans h25.symm)
                              · rcases casesC (col 14) with h14 | h14 | h14
                                · exact e44 h (h14.trans h26.symm)
                                · exact e17 h (h5.trans h14.symm)
                                · exact e43 h (h14.trans h25.symm)
                            · exact e18 h (h5.trans h23.symm)
                            · exact e23 h (h6.trans h23.symm)
                          · exact e19 h (h5.trans h33.symm)
                      · rcases casesC (col 28) with h28 | h28 | h28
                        · exact e26 h (h7.trans h28.symm)
                        · exact e60 h (h26.trans h28.symm)
                        · rcases casesC (col 25) with h25 | h25 | h25
                          · rcases casesC (col 23) with h23 | h23 | h23
                            · exact e58 h (h23.trans h25.symm)
                            · rcases casesC (col 5) with h5 | h5 | h5
                              · exact e7 h (h2.trans h5.symm)
                              · exact e18 h (h5.trans h23.symm)
                              · rcases casesC (col 14) with h14 | h14 | h14
                                · exact e43 h (h14.trans h25.symm)
                                · exact e44 h (h14.trans h26.symm)
                                · exact e17 h (h5.trans h14.symm)
                            · exact e23 h (h6.trans h23.symm)
                          · exact e53 h (h20.trans h25.symm)
                          · exact e59 h (h25.trans h28.symm)
                      · exact e5 h (h1.trans h26.symm)
                  · exact e25 h (h7.trans h20.symm)
                  · exact e24 h (h7.trans h12.symm)
                · exact e21 h (h6.trans h20.symm)
            · exact e35 h (h10.trans h22.symm)
            · exact e33 h (h10.trans h12.symm)
        · rcases casesC (col 3) with h3 | h3 | h3
          · exact e6 h (h2.trans h3.symm)
          · exact e11 h (h3.trans h17.symm)
          · rcases casesC (col 10) with h10 | h10 | h10
            · rcases casesC (col 12) with h12 | h12 | h12
              · exact e33 h (h10.trans h12.symm)
              · exact e38 h (h12.trans h17.symm)
              · rcases casesC (col 23) with h23 | h23 | h23
                · rcases casesC (col 6) with h6 | h6 | h6
                  · exact e23 h (h6.trans h23.symm)
                  · exact e20 h (h6.trans h17.symm)
                  · rcases casesC (col 20) with h20 | h20 | h20
                    · exact e34 h (h10.trans h20.symm)
                    · rcases casesC (col 25) with h25 | h25 | h25
                      · exact e58 h (h23.trans h25.symm)
                      · exact e53 h (h20.trans h25.symm)
                      · rcases casesC (col 7) with h7 | h7 | h7
                        · rcases casesC (col 28) with h28 | h28 | h28
                          · exact e26 h (h7.trans h28.symm)
                          · rcases casesC (col 1) with h1 | h1 | h1
                            · exact e3 h (h1.trans h7.symm)
                            · exact e4 h (h1.trans h18.symm)
                            · rcases casesC (col 26) with h26 | h26 | h26
                              · rcases casesC (col 33) with h33 | h33 | h33
                                · exact e61 h (h26.trans h33.symm)
                                · exact e56 h (h21.trans h33.symm)
                                · rcases casesC (col 14) with h14 | h14 | h14
                                  · exact e44 h (h14.trans h26.symm)
                                  · rcases casesC (col 5) with h5 | h5 | h5
                                    · exact e7 h (h2.trans h5.symm)
                                    · exact e17 h (h5.trans h14.symm)
                                    · exact e19 h (h5.trans h33.symm)
                                  · exact e43 h (h14.trans h25.symm)
                              · exact e60 h (h26.trans h28.symm)
                              · exact e5 h (h1.trans h26.symm)
                          · exact e59 h (h25.trans h28.symm)
                        · exact e25 h (h7.trans h20.symm)
                        · exact e24 h (h7.trans h12.symm)
                    · exact e21 h (h6.trans h20.symm)
                · rcases casesC (col 5) with h5 | h5 | h5
                  · exact e7 h (h2.trans h5.symm)
                  · exact e18 h (h5.trans h23.symm)
                  · rcases casesC (col 33) with h33 | h33 | h33
                    · rcases casesC (col 26) with h26 | h26 | h26
                      · exact e61 h (h26.trans h33.symm)
                      · rcases casesC (col 14) with h14 | h14 | h14
                        · rcases casesC (col 25) with h25 | h25 | h25
                          · exact e43 h (h14.trans h25.symm)
                          · exact e58 h (h23.trans h25.symm)
                          · rcases casesC (col 20) with h20 | h20 | h20
                            · exact e34 h (h10.trans h20.symm)
                            · rcases casesC (col 7) with h7 | h7 | h7
                              · rcases casesC (col 28) with h28 | h28 | h28
                                · exact e26 h (h7.trans h28.symm)
                                · exact e60 h (h26.trans h28.symm)
                                · exact e59 h (h25.trans h28.symm)
                              · exact e25 h (h7.trans h20.symm)
                              · exact e24 h (h7.trans h12.symm)
                            · exact e53 h (h20.trans h25.symm)
                        · exact e44 h (h14.trans h26.symm)
                        · exact e17 h (h5.trans h14.symm)
                      · rcases casesC (col 1) with h1 | h1 | h1
                        · rcases casesC (col 7) with h7 | h7 | h7
                          · exact e3 h (h1.trans h7.symm)
                          · rcases casesC (col 20) with h20 | h20 | h20
                            · exact e34 h (h10.trans h20.symm)
                            · exact e25 h (h7.trans h20.symm)
                            · rcases casesC (col 25) with h25 | h25 | h25
                              · rcases casesC (col 28) with h28 | h28 | h28
                                · exact e59 h (h25.trans h28.symm)
                                · exact e26 h (h7.trans h28.symm)
                                · exact e60 h (h26.trans h28.symm)
                              · exact e58 h (h23.trans h25.symm)
                              · exact e53 h (h20.trans h25.symm)
                          · exact e24 h (h7.trans h12.symm)
                        · exact e4 h (h1.trans h18.symm)
                        · exact e5 h (h1.trans h26.symm)
                    · exact e56 h (h21.trans h33.symm)
                    · exact e19 h (h5.trans h33.symm)
                · exact e12 h (h3.trans h23.symm)
            · exact e35 h (h10.trans h22.symm)
            · exact e10 h (h3.trans h10.symm)
        · exact e48 h (h17.trans h24.symm)
      · exact e49 h (h18.trans h24.symm)
    · exact e57 h (h22.trans h24.symm)

set_option maxHeartbeats 8000000 in
theorem force8 {col : Nat → Fin 3} (h : good col) : col 8 = col 21 := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨c, casesC⟩ := cover (col 8) (col 21) ne
  have h8 : col 8 = col 8 := rfl
  have h21 : col 21 = col 21 := rfl
  rcases casesC (col 19) with h19 | h19 | h19
  · exact e28 h (h8.trans h19.symm)
  · rcases casesC (col 32) with h32 | h32 | h32
    · rcases casesC (col 29) with h29 | h29 | h29
      · exact e63 h (h29.trans h32.symm)
      · exact e51 h (h19.trans h29.symm)
      · rcases casesC (col 4) with h4 | h4 | h4
        · rcases casesC (col 27) with h27 | h27 | h27
          · exact e62 h (h27.trans h32.symm)
          · exact e50 h (h19.trans h27.symm)
          · rcases casesC (col 15) with h15 | h15 | h15
            · exact e14 h (h4.trans h15.symm)
            · exact e45 h (h15.trans h19.symm)
            · rcases casesC (col 34) with h34 | h34 | h34
              · rcases casesC (col 9) with h9 | h9 | h9
                · exact e32 h (h9.trans h34.symm)
                · rcases casesC (col 30) with h30 | h30 | h30
                  · exact e65 h (h30.trans h32.symm)
                  · exact e31 h (h9.trans h30.symm)
                  · rcases casesC (col 31) with h31 | h31 | h31
                    · exact e66 h (h31.trans h34.symm)
                    · exact e52 h (h19.trans h31.symm)
                    · exact e64 h (h30.trans h31.symm)
                · exact e30 h (h9.trans h27.symm)
              · rcases casesC (col 9) with h9 | h9 | h9
                · rcases casesC (col 16) with h16 | h16 | h16
                  · exact e29 h (h9.trans h16.symm)
                  · exact e47 h (h16.trans h19.symm)
                  · rcases casesC (col 11) with h11 | h11 | h11
                    · exact e13 h (h4.trans h11.symm)
                    · exact e37 h (h11.trans h34.symm)
                    · exact e36 h (h11.trans h16.symm)
                · exact e32 h (h9.trans h34.symm)
                · exact e30 h (h9.trans h27.symm)
              · exact e46 h (h15.trans h34.symm)
        · exact e15 h (h4.trans h21.symm)
        · exact e16 h (h4.trans h29.symm)
    · exact e55 h (h21.trans h32.symm)
    · rcases casesC (col 29) with h29 | h29 | h29
      · rcases casesC (col 4) with h4 | h4 | h4
        · exact e16 h (h4.trans h29.symm)
        · exact e15 h (h4.trans h21.symm)
        · rcases casesC (col 11) with h11 | h11 | h11
          · exact e27 h (h8.trans h11.symm)
          · rcases casesC (col 27) with h27 | h27 | h27
            · rcases casesC (col 15) with h15 | h15 | h15
              · rcases casesC (col 34) with h34 | h34 | h34
                · exact e46 h (h15.trans h34.symm)
                · exact e37 h (h11.trans h34.symm)
                · rcases casesC (col 9) with h9 | h9 | h9
                  · exact e30 h (h9.trans h27.symm)
                  · rcases casesC (col 30) with h30 | h30 | h30
                    · rcases casesC (col 31) with h31 | h31 | h31
                      · exact e64 h (h30.trans h31.symm)
                      · exact e52 h (h19.trans h31.symm)
                      · exact e66 h (h31.trans h34.symm)
                    · exact e31 h (h9.trans h30.symm)
                    · exact e65 h (h30.trans h32.symm)
                  · exact e32 h (h9.trans h34.symm)
              · exact e45 h (h15.trans h19.symm)
              · exact e14 h (h4.trans h15.symm)
            · exact e50 h (h19.trans h27.symm)
            · exact e62 h (h27.trans h32.symm)
          · exact e13 h (h4.trans h11.symm)
      · exact e51 h (h19.trans h29.symm)
      · exact e63 h (h29.trans h32.symm)
  · rcases casesC (col 0) with h0 | h0 | h0
    · rcases casesC (col 32) with h32 | h32 | h32
      · rcases casesC (col 29) with h29 | h29 | h29
        · exact e63 h (h29.trans h32.symm)
        · rcases casesC (col 27) with h27 | h27 | h27
          · exact e62 h (h27.trans h32.symm)
          · rcases casesC (col 11) with h11 | h11 | h11
            · exact e27 h (h8.trans h11.symm)
            · rcases casesC (col 16) with h16 | h16 | h16
              · rcases casesC (col 9) with h9 | h9 | h9
                · exact e29 h (h9.trans h16.symm)
                · exact e30 h (h9.trans h27.symm)
                · rcases casesC (col 34) with h34 | h34 | h34
                  · rcases casesC (col 31) with h31 | h31 | h31
                    · exact e66 h (h31.trans h34.symm)
                    · rcases casesC (col 30) with h30 | h30 | h30
                      · exact e2 h (h0.trans h30.symm)
                      · exact e64 h (h30.trans h31.symm)
                      · exact e31 h (h9.trans h30.symm)
                    · exact e52 h (h19.trans h31.symm)
                  · exact e37 h (h11.trans h34.symm)
                  · exact e32 h (h9.trans h34.symm)
              · exact e36 h (h11.trans h16.symm)
              · exact e47 h (h16.trans h19.symm)
            · rcases casesC (col 4) with h4 | h4 | h4
              · rcases casesC (col 15) with h15 | h15 | h15
                · exact e14 h (h4.trans h15.symm)
                · rcases casesC (col 34) with h34 | h34 | h34
                  · rcases casesC (col 9) with h9 | h9 | h9
                    · exact e32 h (h9.trans h34.symm)
                    · exact e30 h (h9.trans h27.symm)
                    · rcases casesC (col 31) with h31 | h31 | h31
                      · exact e66 h (h31.trans h34.symm)
                      · rcases casesC (col 30) with h30 | h30 | h30
                        · exact e2 h (h0.trans h30.symm)
                        · exact e64 h (h30.trans h31.symm)
                        · exact e31 h (h9.trans h30.symm)
                      · exact e52 h (h19.trans h31.symm)
                  · exact e46 h (h15.trans h34.symm)
                  · exact e37 h (h11.trans h34.symm)
                · exact e45 h (h15.trans h19.symm)
              · exact e15 h (h4.trans h21.symm)
              · exact e13 h (h4.trans h11.symm)
          · exact e50 h (h19.trans h27.symm)
        · exact e51 h (h19.trans h29.symm)
      · exact e55 h (h21.trans h32.symm)
      · rcases casesC (col 30) with h30 | h30 | h30
        · exact e2 h (h0.trans h30.symm)
        · rcases casesC (col 31) with h31 | h31 | h31
          · rcases casesC (col 34) with h34 | h34 | h34
            · exact e66 h (h31.trans h34.symm)
            · rcases casesC (col 11) with h11 | h11 | h11
              · exact e27 h (h8.trans h11.symm)
              · exact e37 h (h11.trans h34.symm)
              · rcases casesC (col 4) with h4 | h4 | h4
                · rcases casesC (col 15) with h15 | h15 | h15
                  · exact e14 h (h4.trans h15.symm)
                  · exact e46 h (h15.trans h34.symm)
                  · exact e45 h (h15.trans h19.symm)
                · exact e15 h (h4.trans h21.symm)
                · exact e13 h (h4.trans h11.symm)
            · rcases casesC (col 11) with h11 | h11 | h11
              · exact e27 h (h8.trans h11.symm)
              · rcases casesC (col 9) with h9 | h9 | h9
                · rcases casesC (col 16) with h16 | h16 | h16
                  · exact e29 h (h9.trans h16.symm)
                  · exact e36 h (h11.trans h16.symm)
                  · exact e47 h (h16.trans h19.symm)
                · exact e31 h (h9.trans h30.symm)
                · exact e32 h (h9.trans h34.symm)
              · exact e37 h (h11.trans h34.symm)
          · exact e64 h (h30.trans h31.symm)
          · exact e52 h (h19.trans h31.symm)
        · exact e65 h (h30.trans h32.symm)
    · exact e1 h (h0.trans h21.symm)
    · exact e0 h (h0.trans h19.symm)

end PEqualNP.Outside.L_lib_27418_aux

theorem PEqualNP.Outside.L_lib_27418 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 19), (0, 21), (0, 30), (1, 7), (1, 18), (1, 26), (2, 3), (2, 5), (2, 8), (2, 22), (3, 10), (3, 17), (3, 23), (4, 11), (4, 15), (4, 21), (4, 29), (5, 14), (5, 23), (5, 33), (6, 17), (6, 20), (6, 22), (6, 23), (7, 12), (7, 20), (7, 28), (8, 11), (8, 19), (9, 16), (9, 27), (9, 30), (9, 34), (10, 12), (10, 20), (10, 22), (11, 16), (11, 34), (12, 17), (12, 18), (13, 18), (13, 21), (13, 26), (14, 25), (14, 26), (15, 19), (15, 34), (16, 19), (17, 24), (18, 24), (19, 27), (19, 29), (19, 31), (20, 25), (21, 24), (21, 32), (21, 33), (22, 24), (23, 25), (25, 28), (26, 28), (26, 33), (27, 32), (29, 32), (30, 31), (30, 32), (31, 34)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  intro bad
  obtain ⟨col, hg⟩ := bad
  have h : PEqualNP.Outside.L_lib_27418_aux.good col := hg
  exact PEqualNP.Outside.L_lib_27418_aux.e8 h ((PEqualNP.Outside.L_lib_27418_aux.force2 h).trans (PEqualNP.Outside.L_lib_27418_aux.force8 h).symm)
