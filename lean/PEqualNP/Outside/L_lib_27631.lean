import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27631

def d (u v : Fin 3) : ℤ := if v = u + 1 then 1 else -1

def pot (a u : Fin 3) : ℤ := if u = a + 1 then 1 else 0

theorem pm : ∀ u v : Fin 3, d u v % 2 = 1 := by decide

theorem swap : ∀ u v m m' : Fin 3, u ≠ m → m ≠ v → u ≠ m' → m' ≠ v →
    d u m + d m v = d u m' + d m' v := by decide

theorem top : ∀ a u v m : Fin 3, u ≠ a → v ≠ a → u ≠ m → m ≠ v →
    d u m + d m v = 2 * (pot a v - pot a u) := by decide

end PEqualNP.Outside.L_lib_27631

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27631 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 13), (0, 32), (0, 34), (0, 39), (1, 14), (1, 19), (1, 24), (2, 9), (2, 24), (2, 33), (3, 15), (3, 21), (3, 29), (3, 48), (4, 7), (4, 44), (4, 46), (4, 52), (5, 15), (5, 22), (5, 46), (5, 48), (6, 12), (6, 36), (6, 43), (6, 49), (7, 20), (7, 24), (8, 34), (8, 35), (8, 39), (8, 45), (9, 12), (9, 41), (9, 43), (10, 17), (10, 23), (10, 31), (10, 38), (11, 19), (11, 37), (11, 45), (11, 51), (12, 24), (13, 24), (13, 31), (14, 16), (14, 44), (14, 52), (15, 36), (15, 43), (16, 19), (16, 35), (16, 45), (17, 21), (17, 29), (17, 37), (18, 22), (18, 28), (18, 44), (18, 46), (19, 30), (20, 26), (20, 46), (20, 48), (21, 36), (21, 40), (22, 41), (22, 43), (23, 27), (23, 29), (23, 50), (24, 26), (24, 27), (24, 30), (24, 32), (24, 47), (24, 49), (24, 50), (24, 52), (25, 26), (25, 27), (25, 29), (25, 48), (28, 35), (28, 39), (28, 41), (30, 51), (31, 34), (31, 50), (32, 33), (33, 39), (33, 41), (34, 38), (35, 44), (36, 42), (37, 38), (37, 40), (38, 45), (40, 42), (40, 51), (42, 47), (42, 49), (47, 51)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have n0_13 : col 0 ≠ col 13 := h (0, 13) (by decide)
  have n0_32 : col 0 ≠ col 32 := h (0, 32) (by decide)
  have n0_34 : col 0 ≠ col 34 := h (0, 34) (by decide)
  have n0_39 : col 0 ≠ col 39 := h (0, 39) (by decide)
  have n1_14 : col 1 ≠ col 14 := h (1, 14) (by decide)
  have n1_19 : col 1 ≠ col 19 := h (1, 19) (by decide)
  have n1_24 : col 1 ≠ col 24 := h (1, 24) (by decide)
  have n2_9 : col 2 ≠ col 9 := h (2, 9) (by decide)
  have n2_24 : col 2 ≠ col 24 := h (2, 24) (by decide)
  have n2_33 : col 2 ≠ col 33 := h (2, 33) (by decide)
  have n3_15 : col 3 ≠ col 15 := h (3, 15) (by decide)
  have n3_21 : col 3 ≠ col 21 := h (3, 21) (by decide)
  have n3_29 : col 3 ≠ col 29 := h (3, 29) (by decide)
  have n3_48 : col 3 ≠ col 48 := h (3, 48) (by decide)
  have n4_7 : col 4 ≠ col 7 := h (4, 7) (by decide)
  have n4_44 : col 4 ≠ col 44 := h (4, 44) (by decide)
  have n4_46 : col 4 ≠ col 46 := h (4, 46) (by decide)
  have n4_52 : col 4 ≠ col 52 := h (4, 52) (by decide)
  have n5_15 : col 5 ≠ col 15 := h (5, 15) (by decide)
  have n5_22 : col 5 ≠ col 22 := h (5, 22) (by decide)
  have n5_46 : col 5 ≠ col 46 := h (5, 46) (by decide)
  have n5_48 : col 5 ≠ col 48 := h (5, 48) (by decide)
  have n6_12 : col 6 ≠ col 12 := h (6, 12) (by decide)
  have n6_36 : col 6 ≠ col 36 := h (6, 36) (by decide)
  have n6_43 : col 6 ≠ col 43 := h (6, 43) (by decide)
  have n6_49 : col 6 ≠ col 49 := h (6, 49) (by decide)
  have n7_20 : col 7 ≠ col 20 := h (7, 20) (by decide)
  have n7_24 : col 7 ≠ col 24 := h (7, 24) (by decide)
  have n8_34 : col 8 ≠ col 34 := h (8, 34) (by decide)
  have n8_35 : col 8 ≠ col 35 := h (8, 35) (by decide)
  have n8_39 : col 8 ≠ col 39 := h (8, 39) (by decide)
  have n8_45 : col 8 ≠ col 45 := h (8, 45) (by decide)
  have n9_12 : col 9 ≠ col 12 := h (9, 12) (by decide)
  have n9_41 : col 9 ≠ col 41 := h (9, 41) (by decide)
  have n9_43 : col 9 ≠ col 43 := h (9, 43) (by decide)
  have n10_17 : col 10 ≠ col 17 := h (10, 17) (by decide)
  have n10_23 : col 10 ≠ col 23 := h (10, 23) (by decide)
  have n10_31 : col 10 ≠ col 31 := h (10, 31) (by decide)
  have n10_38 : col 10 ≠ col 38 := h (10, 38) (by decide)
  have n11_19 : col 11 ≠ col 19 := h (11, 19) (by decide)
  have n11_37 : col 11 ≠ col 37 := h (11, 37) (by decide)
  have n11_45 : col 11 ≠ col 45 := h (11, 45) (by decide)
  have n11_51 : col 11 ≠ col 51 := h (11, 51) (by decide)
  have n12_24 : col 12 ≠ col 24 := h (12, 24) (by decide)
  have n13_24 : col 13 ≠ col 24 := h (13, 24) (by decide)
  have n13_31 : col 13 ≠ col 31 := h (13, 31) (by decide)
  have n14_16 : col 14 ≠ col 16 := h (14, 16) (by decide)
  have n14_44 : col 14 ≠ col 44 := h (14, 44) (by decide)
  have n14_52 : col 14 ≠ col 52 := h (14, 52) (by decide)
  have n15_36 : col 15 ≠ col 36 := h (15, 36) (by decide)
  have n15_43 : col 15 ≠ col 43 := h (15, 43) (by decide)
  have n16_19 : col 16 ≠ col 19 := h (16, 19) (by decide)
  have n16_35 : col 16 ≠ col 35 := h (16, 35) (by decide)
  have n16_45 : col 16 ≠ col 45 := h (16, 45) (by decide)
  have n17_21 : col 17 ≠ col 21 := h (17, 21) (by decide)
  have n17_29 : col 17 ≠ col 29 := h (17, 29) (by decide)
  have n17_37 : col 17 ≠ col 37 := h (17, 37) (by decide)
  have n18_22 : col 18 ≠ col 22 := h (18, 22) (by decide)
  have n18_28 : col 18 ≠ col 28 := h (18, 28) (by decide)
  have n18_44 : col 18 ≠ col 44 := h (18, 44) (by decide)
  have n18_46 : col 18 ≠ col 46 := h (18, 46) (by decide)
  have n19_30 : col 19 ≠ col 30 := h (19, 30) (by decide)
  have n20_26 : col 20 ≠ col 26 := h (20, 26) (by decide)
  have n20_46 : col 20 ≠ col 46 := h (20, 46) (by decide)
  have n20_48 : col 20 ≠ col 48 := h (20, 48) (by decide)
  have n21_36 : col 21 ≠ col 36 := h (21, 36) (by decide)
  have n21_40 : col 21 ≠ col 40 := h (21, 40) (by decide)
  have n22_41 : col 22 ≠ col 41 := h (22, 41) (by decide)
  have n22_43 : col 22 ≠ col 43 := h (22, 43) (by decide)
  have n23_27 : col 23 ≠ col 27 := h (23, 27) (by decide)
  have n23_29 : col 23 ≠ col 29 := h (23, 29) (by decide)
  have n23_50 : col 23 ≠ col 50 := h (23, 50) (by decide)
  have n24_26 : col 24 ≠ col 26 := h (24, 26) (by decide)
  have n24_27 : col 24 ≠ col 27 := h (24, 27) (by decide)
  have n24_30 : col 24 ≠ col 30 := h (24, 30) (by decide)
  have n24_32 : col 24 ≠ col 32 := h (24, 32) (by decide)
  have n24_47 : col 24 ≠ col 47 := h (24, 47) (by decide)
  have n24_49 : col 24 ≠ col 49 := h (24, 49) (by decide)
  have n24_50 : col 24 ≠ col 50 := h (24, 50) (by decide)
  have n24_52 : col 24 ≠ col 52 := h (24, 52) (by decide)
  have n25_26 : col 25 ≠ col 26 := h (25, 26) (by decide)
  have n25_27 : col 25 ≠ col 27 := h (25, 27) (by decide)
  have n25_29 : col 25 ≠ col 29 := h (25, 29) (by decide)
  have n25_48 : col 25 ≠ col 48 := h (25, 48) (by decide)
  have n28_35 : col 28 ≠ col 35 := h (28, 35) (by decide)
  have n28_39 : col 28 ≠ col 39 := h (28, 39) (by decide)
  have n28_41 : col 28 ≠ col 41 := h (28, 41) (by decide)
  have n30_51 : col 30 ≠ col 51 := h (30, 51) (by decide)
  have n31_34 : col 31 ≠ col 34 := h (31, 34) (by decide)
  have n31_50 : col 31 ≠ col 50 := h (31, 50) (by decide)
  have n32_33 : col 32 ≠ col 33 := h (32, 33) (by decide)
  have n33_39 : col 33 ≠ col 39 := h (33, 39) (by decide)
  have n33_41 : col 33 ≠ col 41 := h (33, 41) (by decide)
  have n34_38 : col 34 ≠ col 38 := h (34, 38) (by decide)
  have n35_44 : col 35 ≠ col 44 := h (35, 44) (by decide)
  have n36_42 : col 36 ≠ col 42 := h (36, 42) (by decide)
  have n37_38 : col 37 ≠ col 38 := h (37, 38) (by decide)
  have n37_40 : col 37 ≠ col 40 := h (37, 40) (by decide)
  have n38_45 : col 38 ≠ col 45 := h (38, 45) (by decide)
  have n40_42 : col 40 ≠ col 42 := h (40, 42) (by decide)
  have n40_51 : col 40 ≠ col 51 := h (40, 51) (by decide)
  have n42_47 : col 42 ≠ col 47 := h (42, 47) (by decide)
  have n42_49 : col 42 ≠ col 49 := h (42, 49) (by decide)
  have n47_51 : col 47 ≠ col 51 := h (47, 51) (by decide)
  have q1 := PEqualNP.Outside.L_lib_27631.swap (col 21) (col 15) (col 36) (col 3) n21_36 n15_36.symm n3_21.symm n3_15
  have q2 := PEqualNP.Outside.L_lib_27631.pm (col 3) (col 15)
  have q3 := PEqualNP.Outside.L_lib_27631.swap (col 3) (col 5) (col 48) (col 15) n3_48 n5_48.symm n3_15 n5_15.symm
  have q4 := PEqualNP.Outside.L_lib_27631.pm (col 15) (col 5)
  have q5 := PEqualNP.Outside.L_lib_27631.swap (col 15) (col 22) (col 43) (col 5) n15_43 n22_43.symm n5_15.symm n5_22
  have q6 := PEqualNP.Outside.L_lib_27631.pm (col 5) (col 22)
  have q7 := PEqualNP.Outside.L_lib_27631.swap (col 5) (col 18) (col 46) (col 22) n5_46 n18_46.symm n5_22 n18_22.symm
  have q8 := PEqualNP.Outside.L_lib_27631.pm (col 22) (col 18)
  have q9 := PEqualNP.Outside.L_lib_27631.swap (col 22) (col 28) (col 41) (col 18) n22_41 n28_41.symm n18_22.symm n18_28
  have q10 := PEqualNP.Outside.L_lib_27631.pm (col 18) (col 28)
  have q11 := PEqualNP.Outside.L_lib_27631.swap (col 18) (col 35) (col 44) (col 28) n18_44 n35_44.symm n18_28 n28_35
  have q12 := PEqualNP.Outside.L_lib_27631.pm (col 28) (col 35)
  have q13 := PEqualNP.Outside.L_lib_27631.swap (col 28) (col 8) (col 39) (col 35) n28_39 n8_39.symm n28_35 n8_35.symm
  have q14 := PEqualNP.Outside.L_lib_27631.pm (col 35) (col 8)
  have q15 := PEqualNP.Outside.L_lib_27631.swap (col 35) (col 45) (col 16) (col 8) n16_35.symm n16_45 n8_35.symm n8_45
  have q16 := PEqualNP.Outside.L_lib_27631.pm (col 8) (col 45)
  have q17 := PEqualNP.Outside.L_lib_27631.swap (col 8) (col 38) (col 34) (col 45) n8_34 n34_38 n8_45 n38_45.symm
  have q18 := PEqualNP.Outside.L_lib_27631.pm (col 45) (col 38)
  have q19 := PEqualNP.Outside.L_lib_27631.swap (col 45) (col 37) (col 11) (col 38) n11_45.symm n11_37 n38_45.symm n37_38.symm
  have q20 := PEqualNP.Outside.L_lib_27631.pm (col 38) (col 37)
  have q21 := PEqualNP.Outside.L_lib_27631.swap (col 38) (col 17) (col 10) (col 37) n10_38.symm n10_17 n37_38.symm n17_37.symm
  have q22 := PEqualNP.Outside.L_lib_27631.pm (col 37) (col 17)
  have q23 := PEqualNP.Outside.L_lib_27631.swap (col 37) (col 21) (col 40) (col 17) n37_40 n21_40.symm n17_37.symm n17_21
  have q24 := PEqualNP.Outside.L_lib_27631.pm (col 17) (col 21)
  have q25 := PEqualNP.Outside.L_lib_27631.swap (col 17) (col 3) (col 29) (col 21) n17_29 n3_29.symm n17_21 n3_21.symm
  have q26 := PEqualNP.Outside.L_lib_27631.pm (col 21) (col 3)
  have q27 := PEqualNP.Outside.L_lib_27631.swap (col 29) (col 48) (col 25) (col 3) n25_29.symm n25_48 n3_29.symm n3_48
  have q28 := PEqualNP.Outside.L_lib_27631.swap (col 36) (col 43) (col 6) (col 15) n6_36.symm n6_43 n15_36.symm n15_43
  have q29 := PEqualNP.Outside.L_lib_27631.swap (col 48) (col 46) (col 20) (col 5) n20_48.symm n20_46 n5_48.symm n5_46
  have q30 := PEqualNP.Outside.L_lib_27631.swap (col 43) (col 41) (col 9) (col 22) n9_43.symm n9_41 n22_43.symm n22_41
  have q31 := PEqualNP.Outside.L_lib_27631.swap (col 46) (col 44) (col 4) (col 18) n4_46.symm n4_44 n18_46.symm n18_44
  have q32 := PEqualNP.Outside.L_lib_27631.swap (col 41) (col 39) (col 33) (col 28) n33_41.symm n33_39 n28_41.symm n28_39
  have q33 := PEqualNP.Outside.L_lib_27631.swap (col 44) (col 16) (col 14) (col 35) n14_44.symm n14_16 n35_44.symm n16_35.symm
  have q34 := PEqualNP.Outside.L_lib_27631.swap (col 39) (col 34) (col 0) (col 8) n0_39.symm n0_34 n8_39.symm n8_34
  have q35 := PEqualNP.Outside.L_lib_27631.swap (col 16) (col 11) (col 19) (col 45) n16_19 n11_19.symm n16_45 n11_45.symm
  have q36 := PEqualNP.Outside.L_lib_27631.swap (col 34) (col 10) (col 31) (col 38) n31_34.symm n10_31.symm n34_38 n10_38.symm
  have q37 := PEqualNP.Outside.L_lib_27631.swap (col 11) (col 40) (col 51) (col 37) n11_51 n40_51.symm n11_37 n37_40
  have q38 := PEqualNP.Outside.L_lib_27631.swap (col 10) (col 29) (col 23) (col 17) n10_23 n23_29 n10_17 n17_29
  have q39 := PEqualNP.Outside.L_lib_27631.swap (col 40) (col 36) (col 42) (col 21) n40_42 n36_42.symm n21_40.symm n21_36
  have q40 := PEqualNP.Outside.L_lib_27631.swap (col 42) (col 6) (col 49) (col 36) n42_49 n6_49.symm n36_42.symm n6_36.symm
  have q41 := PEqualNP.Outside.L_lib_27631.swap (col 25) (col 20) (col 26) (col 48) n25_26 n20_26.symm n25_48 n20_48.symm
  have q42 := PEqualNP.Outside.L_lib_27631.swap (col 6) (col 9) (col 12) (col 43) n6_12 n9_12.symm n6_43 n9_43.symm
  have q43 := PEqualNP.Outside.L_lib_27631.swap (col 20) (col 4) (col 7) (col 46) n7_20.symm n4_7.symm n20_46 n4_46.symm
  have q44 := PEqualNP.Outside.L_lib_27631.swap (col 9) (col 33) (col 2) (col 41) n2_9.symm n2_33 n9_41 n33_41.symm
  have q45 := PEqualNP.Outside.L_lib_27631.swap (col 4) (col 14) (col 52) (col 44) n4_52 n14_52.symm n4_44 n14_44.symm
  have q46 := PEqualNP.Outside.L_lib_27631.swap (col 33) (col 0) (col 32) (col 39) n32_33.symm n0_32.symm n33_39 n0_39.symm
  have q47 := PEqualNP.Outside.L_lib_27631.swap (col 14) (col 19) (col 1) (col 16) n1_14.symm n1_19 n14_16 n16_19
  have q48 := PEqualNP.Outside.L_lib_27631.swap (col 0) (col 31) (col 13) (col 34) n0_13 n13_31 n0_34 n31_34.symm
  have q49 := PEqualNP.Outside.L_lib_27631.swap (col 19) (col 51) (col 30) (col 11) n19_30 n30_51 n11_19.symm n11_51
  have q50 := PEqualNP.Outside.L_lib_27631.swap (col 31) (col 23) (col 50) (col 10) n31_50 n23_50.symm n10_31.symm n10_23
  have q51 := PEqualNP.Outside.L_lib_27631.swap (col 51) (col 42) (col 47) (col 40) n47_51.symm n42_47.symm n40_51.symm n40_42
  have q52 := PEqualNP.Outside.L_lib_27631.swap (col 23) (col 25) (col 27) (col 29) n23_27 n25_27.symm n23_29 n25_29.symm
  have q53 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 27) (col 26) (col 25) n24_27.symm n24_26.symm n25_27.symm n25_26
  have q54 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 49) (col 12) (col 6) n24_49.symm n12_24 n6_49.symm n6_12
  have q55 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 26) (col 7) (col 20) n24_26.symm n7_24 n20_26.symm n7_20.symm
  have q56 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 12) (col 2) (col 9) n12_24 n2_24 n9_12.symm n2_9.symm
  have q57 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 7) (col 52) (col 4) n7_24 n24_52.symm n4_7.symm n4_52
  have q58 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 2) (col 32) (col 33) n2_24 n24_32.symm n2_33 n32_33.symm
  have q59 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 52) (col 1) (col 14) n24_52.symm n1_24 n14_52.symm n1_14.symm
  have q60 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 32) (col 13) (col 0) n24_32.symm n13_24 n0_32.symm n0_13
  have q61 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 1) (col 30) (col 19) n1_24 n24_30.symm n1_19 n19_30
  have q62 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 13) (col 50) (col 31) n13_24 n24_50.symm n13_31 n31_50
  have q63 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 30) (col 47) (col 51) n24_30.symm n24_47.symm n30_51 n47_51.symm
  have q64 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 50) (col 27) (col 23) n24_50.symm n24_27.symm n23_50.symm n23_27
  have q65 := PEqualNP.Outside.L_lib_27631.top (col 24) (col 47) (col 49) (col 42) n24_47.symm n24_49.symm n42_47.symm n42_49
  omega
