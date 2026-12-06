import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27667 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 20), (0, 37), (0, 45), (1, 2), (1, 11), (1, 35), (1, 43), (1, 52), (2, 20), (2, 41), (3, 31), (3, 38), (3, 42), (3, 50), (4, 20), (4, 46), (4, 48), (5, 12), (5, 25), (5, 50), (6, 32), (6, 39), (6, 51), (6, 55), (7, 10), (7, 20), (7, 41), (8, 9), (8, 19), (8, 26), (8, 42), (9, 20), (9, 24), (10, 26), (10, 38), (10, 52), (11, 20), (11, 37), (12, 13), (12, 15), (12, 16), (12, 42), (13, 19), (13, 21), (13, 39), (13, 47), (14, 17), (14, 27), (14, 30), (14, 34), (15, 16), (15, 25), (16, 38), (16, 50), (17, 42), (17, 44), (17, 52), (18, 35), (18, 44), (18, 46), (18, 52), (19, 24), (19, 27), (20, 22), (20, 26), (20, 29), (20, 30), (20, 32), (20, 34), (20, 36), (20, 40), (20, 55), (21, 27), (21, 29), (21, 34), (22, 45), (22, 47), (23, 37), (23, 45), (23, 51), (23, 53), (24, 32), (24, 39), (25, 31), (27, 42), (28, 43), (28, 52), (29, 32), (29, 47), (30, 44), (31, 42), (33, 35), (33, 43), (33, 46), (33, 48), (35, 41), (36, 44), (36, 46), (37, 43), (38, 50), (39, 54), (40, 48), (40, 49), (41, 52), (43, 53), (45, 54), (47, 54), (48, 53), (49, 51), (49, 53), (49, 55), (51, 54)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e1 : col 0 ≠ col 37 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e2 : col 0 ≠ col 45 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e3 : col 1 ≠ col 2 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e4 : col 1 ≠ col 11 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e5 : col 1 ≠ col 35 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e6 : col 1 ≠ col 43 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e7 : col 1 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e8 : col 2 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e9 : col 2 ≠ col 41 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e10 : col 3 ≠ col 31 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e11 : col 3 ≠ col 38 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e12 : col 3 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e13 : col 3 ≠ col 50 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e14 : col 4 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e15 : col 4 ≠ col 46 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e16 : col 4 ≠ col 48 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e17 : col 5 ≠ col 12 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e18 : col 5 ≠ col 25 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e19 : col 5 ≠ col 50 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e20 : col 6 ≠ col 32 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e21 : col 6 ≠ col 39 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e22 : col 6 ≠ col 51 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e23 : col 6 ≠ col 55 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e24 : col 7 ≠ col 10 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e25 : col 7 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e26 : col 7 ≠ col 41 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e27 : col 8 ≠ col 9 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e28 : col 8 ≠ col 19 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e29 : col 8 ≠ col 26 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e30 : col 8 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e31 : col 9 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e32 : col 9 ≠ col 24 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e33 : col 10 ≠ col 26 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e34 : col 10 ≠ col 38 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e35 : col 10 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e36 : col 11 ≠ col 20 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e37 : col 11 ≠ col 37 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e38 : col 12 ≠ col 13 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e39 : col 12 ≠ col 15 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e40 : col 12 ≠ col 16 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e41 : col 12 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e42 : col 13 ≠ col 19 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e43 : col 13 ≠ col 21 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e44 : col 13 ≠ col 39 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e45 : col 13 ≠ col 47 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e46 : col 14 ≠ col 17 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e47 : col 14 ≠ col 27 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e48 : col 14 ≠ col 30 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e49 : col 14 ≠ col 34 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e50 : col 15 ≠ col 16 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e51 : col 15 ≠ col 25 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e52 : col 16 ≠ col 38 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e53 : col 16 ≠ col 50 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e54 : col 17 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e55 : col 17 ≠ col 44 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e56 : col 17 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e57 : col 18 ≠ col 35 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e58 : col 18 ≠ col 44 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e59 : col 18 ≠ col 46 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e60 : col 18 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e61 : col 19 ≠ col 24 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e62 : col 19 ≠ col 27 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e63 : col 20 ≠ col 22 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e64 : col 20 ≠ col 26 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e65 : col 20 ≠ col 29 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e66 : col 20 ≠ col 30 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e67 : col 20 ≠ col 32 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e68 : col 20 ≠ col 34 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e69 : col 20 ≠ col 36 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e70 : col 20 ≠ col 40 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e71 : col 20 ≠ col 55 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e72 : col 21 ≠ col 27 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e73 : col 21 ≠ col 29 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e74 : col 21 ≠ col 34 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e75 : col 22 ≠ col 45 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e76 : col 22 ≠ col 47 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e77 : col 23 ≠ col 37 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e78 : col 23 ≠ col 45 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e79 : col 23 ≠ col 51 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e80 : col 23 ≠ col 53 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e81 : col 24 ≠ col 32 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e82 : col 24 ≠ col 39 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e83 : col 25 ≠ col 31 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e84 : col 27 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e85 : col 28 ≠ col 43 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e86 : col 28 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e87 : col 29 ≠ col 32 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e88 : col 29 ≠ col 47 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e89 : col 30 ≠ col 44 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e90 : col 31 ≠ col 42 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e91 : col 33 ≠ col 35 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e92 : col 33 ≠ col 43 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e93 : col 33 ≠ col 46 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e94 : col 33 ≠ col 48 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e95 : col 35 ≠ col 41 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e96 : col 36 ≠ col 44 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e97 : col 36 ≠ col 46 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e98 : col 37 ≠ col 43 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e99 : col 38 ≠ col 50 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e100 : col 39 ≠ col 54 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e101 : col 40 ≠ col 48 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e102 : col 40 ≠ col 49 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e103 : col 41 ≠ col 52 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e104 : col 43 ≠ col 53 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e105 : col 45 ≠ col 54 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e106 : col 47 ≠ col 54 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e107 : col 48 ≠ col 53 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e108 : col 49 ≠ col 51 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e109 : col 49 ≠ col 53 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e110 : col 49 ≠ col 55 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  have e111 : col 51 ≠ col 54 := (List.forall_mem_cons.mp h).1
  replace h := (List.forall_mem_cons.mp h).2
  clear h
  by_cases hA : col 10 = col 42
  · have nb : ∀ {x y a : Fin 3}, x ≠ y → y = a → x ≠ a := fun h e q => h (q.trans e.symm)
    have nb' : ∀ {x y a : Fin 3}, y ≠ x → y = a → x ≠ a := fun h e q => h (e.trans q.symm)
    have t01 : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2 := by decide
    have t02 : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1 := by decide
    have t12 : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0 := by decide
    have s0 : ∀ z : Fin 3, z ≠ 0 → z = 1 ∨ z = 2 := by decide
    have s1 : ∀ z : Fin 3, z ≠ 1 → z = 0 ∨ z = 2 := by decide
    have s2 : ∀ z : Fin 3, z ≠ 2 → z = 0 ∨ z = 1 := by decide
    have all3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have e112 : col 42 ≠ col 38 := fun q => e34 (hA.trans q)
    rcases all3 (col 3) with c3 | c3 | c3
    · rcases s0 (col 50) (nb' e13 c3) with c50 | c50
      · have c38 := t01 _ (nb' e11 c3) (nb e99 c50)
        have c42 := t02 _ (nb' e12 c3) (nb e112 c38)
        have c16 := t12 _ (nb e53 c50) (nb e52 c38)
        have c31 := t01 _ (nb' e10 c3) (nb e90 c42)
        have c12 := t01 _ (nb e40 c16) (nb e41 c42)
        have c15 := t02 _ (nb e50 c16) (nb' e39 c12)
        have c25 := t12 _ (nb' e51 c15) (nb e83 c31)
        have c5 := t01 _ (nb e18 c25) (nb e19 c50)
        exact e17 (c5.trans c12.symm)
      · have c38 := t02 _ (nb' e11 c3) (nb e99 c50)
        have c42 := t01 _ (nb' e12 c3) (nb e112 c38)
        have c16 := t12 _ (nb e52 c38) (nb e53 c50)
        have c31 := t02 _ (nb' e10 c3) (nb e90 c42)
        have c12 := t02 _ (nb e40 c16) (nb e41 c42)
        have c15 := t01 _ (nb e50 c16) (nb' e39 c12)
        have c25 := t12 _ (nb e83 c31) (nb' e51 c15)
        have c5 := t01 _ (nb e18 c25) (nb e17 c12)
        exact e19 (c5.trans c50.symm)
    · rcases s1 (col 42) (nb' e12 c3) with c42 | c42
      · have c31 := t01 _ (nb e90 c42) (nb' e10 c3)
        have c38 := t01 _ (nb' e112 c42) (nb' e11 c3)
        have c50 := t12 _ (nb' e13 c3) (nb' e99 c38)
        have c16 := t02 _ (nb e53 c50) (nb e52 c38)
        have c12 := t01 _ (nb e41 c42) (nb e40 c16)
        have c15 := t12 _ (nb e50 c16) (nb' e39 c12)
        have c25 := t02 _ (nb' e51 c15) (nb e83 c31)
        have c5 := t01 _ (nb e19 c50) (nb e18 c25)
        exact e17 (c5.trans c12.symm)
      · have c31 := t12 _ (nb' e10 c3) (nb e90 c42)
        have c38 := t12 _ (nb' e11 c3) (nb' e112 c42)
        have c50 := t01 _ (nb' e99 c38) (nb' e13 c3)
        have c16 := t02 _ (nb e52 c38) (nb e53 c50)
        have c12 := t12 _ (nb e40 c16) (nb e41 c42)
        have c15 := t01 _ (nb' e39 c12) (nb e50 c16)
        have c25 := t02 _ (nb e83 c31) (nb' e51 c15)
        have c5 := t01 _ (nb e17 c12) (nb e18 c25)
        exact e19 (c5.trans c50.symm)
    · rcases s2 (col 38) (nb' e11 c3) with c38 | c38
      · have c42 := t02 _ (nb e112 c38) (nb' e12 c3)
        have c50 := t02 _ (nb' e99 c38) (nb' e13 c3)
        have c16 := t01 _ (nb e52 c38) (nb e53 c50)
        have c31 := t12 _ (nb e90 c42) (nb' e10 c3)
        have c12 := t12 _ (nb e41 c42) (nb e40 c16)
        have c15 := t02 _ (nb' e39 c12) (nb e50 c16)
        have c25 := t01 _ (nb e83 c31) (nb' e51 c15)
        have c5 := t01 _ (nb e17 c12) (nb e19 c50)
        exact e18 (c5.trans c25.symm)
      · have c42 := t12 _ (nb e112 c38) (nb' e12 c3)
        have c50 := t12 _ (nb' e99 c38) (nb' e13 c3)
        have c16 := t01 _ (nb e53 c50) (nb e52 c38)
        have c31 := t02 _ (nb e90 c42) (nb' e10 c3)
        have c12 := t02 _ (nb e41 c42) (nb e40 c16)
        have c15 := t12 _ (nb' e39 c12) (nb e50 c16)
        have c25 := t01 _ (nb' e51 c15) (nb e83 c31)
        have c5 := t01 _ (nb e19 c50) (nb e17 c12)
        exact e18 (c5.trans c25.symm)
  · have key : ∀ a p q r P Q R : Fin 3, r ≠ a → R ≠ a → p ≠ P → q ≠ P → p ≠ Q → r ≠ Q → q ≠ R →
        ([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] : List ℕ).getD (27 * a.val + 9 * P.val + 3 * Q.val + R.val) 0 + ([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] : List ℕ).getD (27 * a.val + 9 * p.val + 3 * q.val + r.val) 0 = 1 := by
      set_option maxRecDepth 100000 in set_option synthInstance.maxHeartbeats 0 in set_option synthInstance.maxSize 1000000 in decide +kernel
    obtain ⟨phi, hphi⟩ : ∃ phi : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ, ∀ a p q r P Q R : Fin 3,
        r ≠ a → R ≠ a → p ≠ P → q ≠ P → p ≠ Q → r ≠ Q → q ≠ R → phi a P Q R + phi a p q r = 1 :=
      ⟨fun a p q r => ([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] : List ℕ).getD (27 * a.val + 9 * p.val + 3 * q.val + r.val) 0, key⟩
    clear key
    have p0 := hphi (col 20) (col 19) (col 21) (col 9) (col 13) (col 24) (col 29) e31 (Ne.symm e65) (Ne.symm e42) (Ne.symm e43) e61 e32 e73
    have p1 := hphi (col 20) (col 13) (col 24) (col 29) (col 39) (col 47) (col 32) (Ne.symm e65) (Ne.symm e67) e44 e82 e45 e88 e81
    have p2 := hphi (col 20) (col 39) (col 47) (col 32) (col 54) (col 6) (col 22) (Ne.symm e67) (Ne.symm e63) e100 e106 (Ne.symm e21) (Ne.symm e20) (Ne.symm e76)
    have p3 := hphi (col 20) (col 54) (col 6) (col 22) (col 51) (col 45) (col 55) (Ne.symm e63) (Ne.symm e71) (Ne.symm e111) e22 (Ne.symm e105) e75 e23
    have p4 := hphi (col 20) (col 51) (col 45) (col 55) (col 23) (col 49) (col 0) (Ne.symm e71) e0 (Ne.symm e79) (Ne.symm e78) (Ne.symm e108) (Ne.symm e110) (Ne.symm e2)
    have p5 := hphi (col 20) (col 23) (col 49) (col 0) (col 53) (col 37) (col 40) e0 (Ne.symm e70) e80 e109 e77 e1 (Ne.symm e102)
    have p6 := hphi (col 20) (col 53) (col 37) (col 40) (col 43) (col 48) (col 11) (Ne.symm e70) e36 (Ne.symm e104) e98 (Ne.symm e107) e101 (Ne.symm e37)
    have p7 := hphi (col 20) (col 43) (col 48) (col 11) (col 33) (col 1) (col 4) e36 e14 (Ne.symm e92) (Ne.symm e94) (Ne.symm e6) (Ne.symm e4) (Ne.symm e16)
    have p8 := hphi (col 20) (col 33) (col 1) (col 4) (col 35) (col 46) (col 2) e14 e8 e91 e5 e93 e15 e3
    have p9 := hphi (col 20) (col 35) (col 46) (col 2) (col 18) (col 41) (col 36) e8 (Ne.symm e69) (Ne.symm e57) (Ne.symm e59) e95 e9 (Ne.symm e97)
    have p10 := hphi (col 20) (col 18) (col 41) (col 36) (col 52) (col 44) (col 7) (Ne.symm e69) e25 e60 e103 e58 e96 (Ne.symm e26)
    have p11 := hphi (col 20) (col 52) (col 44) (col 7) (col 17) (col 10) (col 30) e25 (Ne.symm e66) (Ne.symm e56) (Ne.symm e55) (Ne.symm e35) e24 (Ne.symm e89)
    have p12 := hphi (col 20) (col 17) (col 10) (col 30) (col 42) (col 14) (col 26) (Ne.symm e66) (Ne.symm e64) e54 hA (Ne.symm e46) (Ne.symm e48) e33
    have p13 := hphi (col 20) (col 42) (col 14) (col 26) (col 27) (col 8) (col 34) (Ne.symm e64) (Ne.symm e68) (Ne.symm e84) e47 (Ne.symm e30) (Ne.symm e29) e49
    have p14 := hphi (col 20) (col 27) (col 8) (col 34) (col 19) (col 21) (col 9) (Ne.symm e68) e31 (Ne.symm e62) e28 (Ne.symm e72) (Ne.symm e74) e27
    omega
