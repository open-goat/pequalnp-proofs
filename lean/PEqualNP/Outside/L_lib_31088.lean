import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31088

theorem walk (M : List (List ℕ)) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
  (hS : ∀ v, v ∈ S → ∃ w, w ∈ M.getD v [] ∧ w ∈ S) :
  ∃ p : ℕ → ℕ, p 0 = s ∧ ∀ i, p (i + 1) ∈ M.getD (p i) [] ∧ p i ∈ S := by
 choose! f hf using hS
 have key : ∀ i, f^[i] s ∈ S := by
  intro i
  induction i with
  | zero => exact hs
  | succ k ih =>
   rw [Function.iterate_succ_apply']
   exact (hf _ ih).2
 refine ⟨fun i => f^[i] s, rfl, ?_⟩
 intro i
 refine ⟨?_, key i⟩
 show f^[i + 1] s ∈ M.getD (f^[i] s) []
 rw [Function.iterate_succ_apply']
 exact (hf _ (key i)).1

theorem extra (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) :
  ∃ w, w ∈ l ∧ w ≠ a ∧ w ≠ b := by
 by_contra hc
 push_neg at hc
 have hsub : l.toFinset ⊆ {a, b} := by
  intro x hx
  rw [List.mem_toFinset] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hxa : x = a
  · exact Or.inl hxa
  · exact Or.inr (hc x hx hxa)
 have h2 := Finset.card_le_card hsub
 have h3 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
 omega

end PEqualNP.Outside.L_lib_31088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_31088 : (
 let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [35, 36], [0, 36], [0, 1]]
 ∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
   (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
   (∀ i j : ℕ, p i ≠ q j)
 ) := by
 intro N M hlen hM
 have b0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by decide)
 have b0_2 : 2 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 2 (by decide)
 have b1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by decide)
 have b1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by decide)
 have b2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by decide)
 have b2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by decide)
 have b3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by decide)
 have b3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by decide)
 have b4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by decide)
 have b4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by decide)
 have b5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by decide)
 have b5_7 : 7 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 7 (by decide)
 have b6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by decide)
 have b6_8 : 8 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 8 (by decide)
 have b7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by decide)
 have b7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by decide)
 have b8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by decide)
 have b8_10 : 10 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 10 (by decide)
 have b9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by decide)
 have b9_11 : 11 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 11 (by decide)
 have b10_11 : 11 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 11 (by decide)
 have b10_12 : 12 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 12 (by decide)
 have b11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by decide)
 have b11_13 : 13 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 13 (by decide)
 have b12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by decide)
 have b12_14 : 14 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 14 (by decide)
 have b13_14 : 14 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 14 (by decide)
 have b13_15 : 15 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 15 (by decide)
 have b14_15 : 15 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 15 (by decide)
 have b14_16 : 16 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 16 (by decide)
 have b15_16 : 16 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 16 (by decide)
 have b15_17 : 17 ∈ M.getD 15 [] := (hM 15 (by norm_num)).1 17 (by decide)
 have b16_17 : 17 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 17 (by decide)
 have b16_18 : 18 ∈ M.getD 16 [] := (hM 16 (by norm_num)).1 18 (by decide)
 have b17_18 : 18 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 18 (by decide)
 have b17_19 : 19 ∈ M.getD 17 [] := (hM 17 (by norm_num)).1 19 (by decide)
 have b18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 19 (by decide)
 have b18_20 : 20 ∈ M.getD 18 [] := (hM 18 (by norm_num)).1 20 (by decide)
 have b19_20 : 20 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 20 (by decide)
 have b19_21 : 21 ∈ M.getD 19 [] := (hM 19 (by norm_num)).1 21 (by decide)
 have b20_21 : 21 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 21 (by decide)
 have b20_22 : 22 ∈ M.getD 20 [] := (hM 20 (by norm_num)).1 22 (by decide)
 have b21_22 : 22 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 22 (by decide)
 have b21_23 : 23 ∈ M.getD 21 [] := (hM 21 (by norm_num)).1 23 (by decide)
 have b22_23 : 23 ∈ M.getD 22 [] := (hM 22 (by norm_num)).1 23 (by decide)
 have b22_24 : 24 ∈ M.getD 22 [] := (hM 22 (by norm_num)).1 24 (by decide)
 have b23_24 : 24 ∈ M.getD 23 [] := (hM 23 (by norm_num)).1 24 (by decide)
 have b23_25 : 25 ∈ M.getD 23 [] := (hM 23 (by norm_num)).1 25 (by decide)
 have b24_25 : 25 ∈ M.getD 24 [] := (hM 24 (by norm_num)).1 25 (by decide)
 have b24_26 : 26 ∈ M.getD 24 [] := (hM 24 (by norm_num)).1 26 (by decide)
 have b25_26 : 26 ∈ M.getD 25 [] := (hM 25 (by norm_num)).1 26 (by decide)
 have b25_27 : 27 ∈ M.getD 25 [] := (hM 25 (by norm_num)).1 27 (by decide)
 have b26_27 : 27 ∈ M.getD 26 [] := (hM 26 (by norm_num)).1 27 (by decide)
 have b26_28 : 28 ∈ M.getD 26 [] := (hM 26 (by norm_num)).1 28 (by decide)
 have b27_28 : 28 ∈ M.getD 27 [] := (hM 27 (by norm_num)).1 28 (by decide)
 have b27_29 : 29 ∈ M.getD 27 [] := (hM 27 (by norm_num)).1 29 (by decide)
 have b28_29 : 29 ∈ M.getD 28 [] := (hM 28 (by norm_num)).1 29 (by decide)
 have b28_30 : 30 ∈ M.getD 28 [] := (hM 28 (by norm_num)).1 30 (by decide)
 have b29_30 : 30 ∈ M.getD 29 [] := (hM 29 (by norm_num)).1 30 (by decide)
 have b29_31 : 31 ∈ M.getD 29 [] := (hM 29 (by norm_num)).1 31 (by decide)
 have b30_31 : 31 ∈ M.getD 30 [] := (hM 30 (by norm_num)).1 31 (by decide)
 have b30_32 : 32 ∈ M.getD 30 [] := (hM 30 (by norm_num)).1 32 (by decide)
 have b31_32 : 32 ∈ M.getD 31 [] := (hM 31 (by norm_num)).1 32 (by decide)
 have b31_33 : 33 ∈ M.getD 31 [] := (hM 31 (by norm_num)).1 33 (by decide)
 have b32_33 : 33 ∈ M.getD 32 [] := (hM 32 (by norm_num)).1 33 (by decide)
 have b32_34 : 34 ∈ M.getD 32 [] := (hM 32 (by norm_num)).1 34 (by decide)
 have b33_34 : 34 ∈ M.getD 33 [] := (hM 33 (by norm_num)).1 34 (by decide)
 have b33_35 : 35 ∈ M.getD 33 [] := (hM 33 (by norm_num)).1 35 (by decide)
 have b34_35 : 35 ∈ M.getD 34 [] := (hM 34 (by norm_num)).1 35 (by decide)
 have b34_36 : 36 ∈ M.getD 34 [] := (hM 34 (by norm_num)).1 36 (by decide)
 have b35_0 : 0 ∈ M.getD 35 [] := (hM 35 (by norm_num)).1 0 (by decide)
 have b35_36 : 36 ∈ M.getD 35 [] := (hM 35 (by norm_num)).1 36 (by decide)
 have b36_0 : 0 ∈ M.getD 36 [] := (hM 36 (by norm_num)).1 0 (by decide)
 have b36_1 : 1 ∈ M.getD 36 [] := (hM 36 (by norm_num)).1 1 (by decide)
 obtain ⟨w0, m0, ha0, hb0⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 0 []) 1 2 (hM 0 (by norm_num)).2.2
 obtain ⟨hl0, hn0⟩ := (hM 0 (by norm_num)).2.1 w0 m0
 have h0 : w0 ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha0 hb0 hl0 hn0
 obtain ⟨w1, m1, ha1, hb1⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 1 []) 2 3 (hM 1 (by norm_num)).2.2
 obtain ⟨hl1, hn1⟩ := (hM 1 (by norm_num)).2.1 w1 m1
 have h1 : w1 ∈ [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha1 hb1 hl1 hn1
 obtain ⟨w2, m2, ha2, hb2⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 2 []) 3 4 (hM 2 (by norm_num)).2.2
 obtain ⟨hl2, hn2⟩ := (hM 2 (by norm_num)).2.1 w2 m2
 have h2 : w2 ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha2 hb2 hl2 hn2
 obtain ⟨w3, m3, ha3, hb3⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 3 []) 4 5 (hM 3 (by norm_num)).2.2
 obtain ⟨hl3, hn3⟩ := (hM 3 (by norm_num)).2.1 w3 m3
 have h3 : w3 ∈ [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha3 hb3 hl3 hn3
 obtain ⟨w4, m4, ha4, hb4⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 4 []) 5 6 (hM 4 (by norm_num)).2.2
 obtain ⟨hl4, hn4⟩ := (hM 4 (by norm_num)).2.1 w4 m4
 have h4 : w4 ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha4 hb4 hl4 hn4
 obtain ⟨w5, m5, ha5, hb5⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 5 []) 6 7 (hM 5 (by norm_num)).2.2
 obtain ⟨hl5, hn5⟩ := (hM 5 (by norm_num)).2.1 w5 m5
 have h5 : w5 ∈ [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha5 hb5 hl5 hn5
 obtain ⟨w6, m6, ha6, hb6⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 6 []) 7 8 (hM 6 (by norm_num)).2.2
 obtain ⟨hl6, hn6⟩ := (hM 6 (by norm_num)).2.1 w6 m6
 have h6 : w6 ∈ [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha6 hb6 hl6 hn6
 obtain ⟨w7, m7, ha7, hb7⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 7 []) 8 9 (hM 7 (by norm_num)).2.2
 obtain ⟨hl7, hn7⟩ := (hM 7 (by norm_num)).2.1 w7 m7
 have h7 : w7 ∈ [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha7 hb7 hl7 hn7
 obtain ⟨w9, m9, ha9, hb9⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 9 []) 10 11 (hM 9 (by norm_num)).2.2
 obtain ⟨hl9, hn9⟩ := (hM 9 (by norm_num)).2.1 w9 m9
 have h9 : w9 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha9 hb9 hl9 hn9
 obtain ⟨w10, m10, ha10, hb10⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 10 []) 11 12 (hM 10 (by norm_num)).2.2
 obtain ⟨hl10, hn10⟩ := (hM 10 (by norm_num)).2.1 w10 m10
 have h10 : w10 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha10 hb10 hl10 hn10
 obtain ⟨w11, m11, ha11, hb11⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 11 []) 12 13 (hM 11 (by norm_num)).2.2
 obtain ⟨hl11, hn11⟩ := (hM 11 (by norm_num)).2.1 w11 m11
 have h11 : w11 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha11 hb11 hl11 hn11
 obtain ⟨w12, m12, ha12, hb12⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 12 []) 13 14 (hM 12 (by norm_num)).2.2
 obtain ⟨hl12, hn12⟩ := (hM 12 (by norm_num)).2.1 w12 m12
 have h12 : w12 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha12 hb12 hl12 hn12
 obtain ⟨w13, m13, ha13, hb13⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 13 []) 14 15 (hM 13 (by norm_num)).2.2
 obtain ⟨hl13, hn13⟩ := (hM 13 (by norm_num)).2.1 w13 m13
 have h13 : w13 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha13 hb13 hl13 hn13
 obtain ⟨w15, m15, ha15, hb15⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 15 []) 16 17 (hM 15 (by norm_num)).2.2
 obtain ⟨hl15, hn15⟩ := (hM 15 (by norm_num)).2.1 w15 m15
 have h15 : w15 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha15 hb15 hl15 hn15
 obtain ⟨w16, m16, ha16, hb16⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 16 []) 17 18 (hM 16 (by norm_num)).2.2
 obtain ⟨hl16, hn16⟩ := (hM 16 (by norm_num)).2.1 w16 m16
 have h16 : w16 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha16 hb16 hl16 hn16
 obtain ⟨w17, m17, ha17, hb17⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 17 []) 18 19 (hM 17 (by norm_num)).2.2
 obtain ⟨hl17, hn17⟩ := (hM 17 (by norm_num)).2.1 w17 m17
 have h17 : w17 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha17 hb17 hl17 hn17
 obtain ⟨w18, m18, ha18, hb18⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 18 []) 19 20 (hM 18 (by norm_num)).2.2
 obtain ⟨hl18, hn18⟩ := (hM 18 (by norm_num)).2.1 w18 m18
 have h18 : w18 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha18 hb18 hl18 hn18
 obtain ⟨w19, m19, ha19, hb19⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 19 []) 20 21 (hM 19 (by norm_num)).2.2
 obtain ⟨hl19, hn19⟩ := (hM 19 (by norm_num)).2.1 w19 m19
 have h19 : w19 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha19 hb19 hl19 hn19
 obtain ⟨w20, m20, ha20, hb20⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 20 []) 21 22 (hM 20 (by norm_num)).2.2
 obtain ⟨hl20, hn20⟩ := (hM 20 (by norm_num)).2.1 w20 m20
 have h20 : w20 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha20 hb20 hl20 hn20
 obtain ⟨w21, m21, ha21, hb21⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 21 []) 22 23 (hM 21 (by norm_num)).2.2
 obtain ⟨hl21, hn21⟩ := (hM 21 (by norm_num)).2.1 w21 m21
 have h21 : w21 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha21 hb21 hl21 hn21
 obtain ⟨w22, m22, ha22, hb22⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 22 []) 23 24 (hM 22 (by norm_num)).2.2
 obtain ⟨hl22, hn22⟩ := (hM 22 (by norm_num)).2.1 w22 m22
 have h22 : w22 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha22 hb22 hl22 hn22
 obtain ⟨w23, m23, ha23, hb23⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 23 []) 24 25 (hM 23 (by norm_num)).2.2
 obtain ⟨hl23, hn23⟩ := (hM 23 (by norm_num)).2.1 w23 m23
 have h23 : w23 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha23 hb23 hl23 hn23
 obtain ⟨w24, m24, ha24, hb24⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 24 []) 25 26 (hM 24 (by norm_num)).2.2
 obtain ⟨hl24, hn24⟩ := (hM 24 (by norm_num)).2.1 w24 m24
 have h24 : w24 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha24 hb24 hl24 hn24
 obtain ⟨w25, m25, ha25, hb25⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 25 []) 26 27 (hM 25 (by norm_num)).2.2
 obtain ⟨hl25, hn25⟩ := (hM 25 (by norm_num)).2.1 w25 m25
 have h25 : w25 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha25 hb25 hl25 hn25
 obtain ⟨w26, m26, ha26, hb26⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 26 []) 27 28 (hM 26 (by norm_num)).2.2
 obtain ⟨hl26, hn26⟩ := (hM 26 (by norm_num)).2.1 w26 m26
 have h26 : w26 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha26 hb26 hl26 hn26
 obtain ⟨w27, m27, ha27, hb27⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 27 []) 28 29 (hM 27 (by norm_num)).2.2
 obtain ⟨hl27, hn27⟩ := (hM 27 (by norm_num)).2.1 w27 m27
 have h27 : w27 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha27 hb27 hl27 hn27
 obtain ⟨w28, m28, ha28, hb28⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 28 []) 29 30 (hM 28 (by norm_num)).2.2
 obtain ⟨hl28, hn28⟩ := (hM 28 (by norm_num)).2.1 w28 m28
 have h28 : w28 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha28 hb28 hl28 hn28
 obtain ⟨w29, m29, ha29, hb29⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 29 []) 30 31 (hM 29 (by norm_num)).2.2
 obtain ⟨hl29, hn29⟩ := (hM 29 (by norm_num)).2.1 w29 m29
 have h29 : w29 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha29 hb29 hl29 hn29
 obtain ⟨w30, m30, ha30, hb30⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 30 []) 31 32 (hM 30 (by norm_num)).2.2
 obtain ⟨hl30, hn30⟩ := (hM 30 (by norm_num)).2.1 w30 m30
 have h30 : w30 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha30 hb30 hl30 hn30
 obtain ⟨w31, m31, ha31, hb31⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 31 []) 32 33 (hM 31 (by norm_num)).2.2
 obtain ⟨hl31, hn31⟩ := (hM 31 (by norm_num)).2.1 w31 m31
 have h31 : w31 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha31 hb31 hl31 hn31
 obtain ⟨w32, m32, ha32, hb32⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 32 []) 33 34 (hM 32 (by norm_num)).2.2
 obtain ⟨hl32, hn32⟩ := (hM 32 (by norm_num)).2.1 w32 m32
 have h32 : w32 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha32 hb32 hl32 hn32
 obtain ⟨w33, m33, ha33, hb33⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 33 []) 34 35 (hM 33 (by norm_num)).2.2
 obtain ⟨hl33, hn33⟩ := (hM 33 (by norm_num)).2.1 w33 m33
 have h33 : w33 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha33 hb33 hl33 hn33
 obtain ⟨w34, m34, ha34, hb34⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 34 []) 35 36 (hM 34 (by norm_num)).2.2
 obtain ⟨hl34, hn34⟩ := (hM 34 (by norm_num)).2.1 w34 m34
 have h34 : w34 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha34 hb34 hl34 hn34
 obtain ⟨w35, m35, ha35, hb35⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 35 []) 0 36 (hM 35 (by norm_num)).2.2
 obtain ⟨hl35, hn35⟩ := (hM 35 (by norm_num)).2.1 w35 m35
 have h35 : w35 ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha35 hb35 hl35 hn35
 obtain ⟨w36, m36, ha36, hb36⟩ := PEqualNP.Outside.L_lib_31088.extra (M.getD 36 []) 0 1 (hM 36 (by norm_num)).2.2
 obtain ⟨hl36, hn36⟩ := (hM 36 (by norm_num)).2.1 w36 m36
 have h36 : w36 ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega
 clear ha36 hb36 hl36 hn36
 have fin : ∀ X Y : List ℕ, 0 ∈ X → 8 ∈ Y →
   (∀ v, v ∈ X → ∃ w, w ∈ M.getD v [] ∧ w ∈ X) → (∀ v, v ∈ Y → ∃ w, w ∈ M.getD v [] ∧ w ∈ Y) →
   (∀ z ∈ X, z ∉ Y) → ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
   (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
   (∀ i j : ℕ, p i ≠ q j) := by
  intro X Y hsX htY hX hY hd
  obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_31088.walk M X 0 hsX hX
  obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_31088.walk M Y 8 htY hY
  exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩, fun i j h => hd (p i) (hp i).2 (h ▸ (hq j).2)⟩
 clear hM hlen
 rcases (by decide : ∀ z ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w0 h0 with h0 | h0
 ·
  exact fin [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
   (by
    intro v hv
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨w0, m0, (by decide : ∀ z ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w0 h0⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
   (by
    intro v hv
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨2, b1_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
   (by decide)
 ·
  rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [36] ∨ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w0 h0 with h0 | h0
  ·
   exact fin [0, 36] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
    (by
     intro v hv
     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
     rcases hv with rfl | rfl
     exacts [⟨w0, m0, (by decide : ∀ z ∈ [36], z ∈ [0, 36]) w0 h0⟩, ⟨0, b36_0, by decide⟩])
    (by
     intro v hv
     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
    (by decide)
  ·
   rcases (by decide : ∀ z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] ∨ z ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w36 h36 with h36 | h36
   ·
    exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
     (by
      intro v hv
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
     (by
      intro v hv
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w36 h36⟩])
     (by decide)
   ·
    rcases (by decide : ∀ z ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w2 h2 with h2 | h2
    ·
     exact fin [0, 2, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
      (by
       intro v hv
       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       exacts [⟨2, b0_2, by decide⟩, ⟨w2, m2, (by decide : ∀ z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w2 h2⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
      (by
       intro v hv
       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       exacts [⟨3, b1_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
      (by decide)
    ·
     rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] ∨ z ∈ [0, 2, 4, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5 with h5 | h5
     ·
      exact fin [0, 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
       (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
       (by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3, 5, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
       (by decide)
     ·
      rcases (by decide : ∀ z ∈ [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] ∨ z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1 with h1 | h1
      ·
       exact fin [0, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
        (by
         intro v hv
         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
        (by
         intro v hv
         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         exacts [⟨w1, m1, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w1 h1⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
        (by decide)
      ·
       rcases (by decide : ∀ z ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [3] ∨ z ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w36 h36 with h36 | h36
       ·
        exact fin [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
         (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
         (by
          intro v hv
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [3], z ∈ [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w36 h36⟩])
         (by decide)
       ·
        rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w4 h4 with h4 | h4
        ·
         exact fin [0, 2, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
          (by
           intro v hv
           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
           exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨w4, m4, (by decide : ∀ z ∈ [0, 2, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w4 h4⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
          (by
           intro v hv
           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
           exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
          (by decide)
        ·
         rcases (by decide : ∀ z ∈ [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [1, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] ∨ z ∈ [0, 2, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w3 h3 with h3 | h3
         ·
          exact fin [0, 2, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
           (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
           (by
            intro v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [1, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
           (by decide)
         ·
          rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 4, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6 with h6 | h6
          ·
           exact fin [0, 2, 4, 6, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
            (by
             intro v hv
             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
             exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [0, 2, 4, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 6, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w6 h6⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
            (by
             intro v hv
             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
             exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
            (by decide)
          ·
           rcases (by decide : ∀ z ∈ [1, 3, 5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3] ∨ z ∈ [5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6 with h6 | h6
           ·
            exact fin [0, 1, 2, 3, 4, 6] [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
             (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
              exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [1, 3], z ∈ [0, 1, 2, 3, 4, 6]) w6 h6⟩])
             (by
              intro v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              exacts [⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w36 h36⟩])
             (by decide)
           ·
            rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]) w34 h34 with h34 | h34
            ·
             exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide) (by decide)
              (by
               intro v hv
               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
               exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
              (by
               intro v hv
               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
               exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨w34, m34, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w34 h34⟩])
              (by decide)
            ·
             rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36]) w32 h32 with h32 | h32
             ·
              exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide) (by decide)
               (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
               (by
                intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨w32, m32, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]) w32 h32⟩])
               (by decide)
             ·
              rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36]) w28 h28 with h28 | h28
              ·
               exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide) (by decide)
                (by
                 intro v hv
                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                 exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                (by
                 intro v hv
                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                 exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨w28, m28, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]) w28 h28⟩])
                (by decide)
              ·
               rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] ∨ z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36]) w26 h26 with h26 | h26
               ·
                exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide) (by decide)
                 (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                 (by
                  intro v hv
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨w26, m26, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]) w26 h26⟩])
                 (by decide)
               ·
                rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w24 h24 with h24 | h24
                ·
                 exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] (by decide) (by decide)
                  (by
                   intro v hv
                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                   exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                  (by
                   intro v hv
                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                   exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨w24, m24, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]) w24 h24⟩])
                  (by decide)
                ·
                 rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w22 h22 with h22 | h22
                 ·
                  exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] (by decide) (by decide)
                   (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                   (by
                    intro v hv
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨w22, m22, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]) w22 h22⟩])
                   (by decide)
                 ·
                  rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w20 h20 with h20 | h20
                  ·
                   exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] (by decide) (by decide)
                    (by
                     intro v hv
                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                     exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                    (by
                     intro v hv
                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                     exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨w20, m20, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20]) w20 h20⟩])
                    (by decide)
                  ·
                   rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [4, 5, 6, 8, 10, 12, 14, 16] ∨ z ∈ [0, 1, 2, 3, 7, 9, 11, 13, 15, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w18 h18 with h18 | h18
                   ·
                    exact fin [0, 1, 2, 3, 7, 9, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 5, 6, 8, 10, 12, 14, 16, 18] (by decide) (by decide)
                     (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [0, 2, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 1, 2, 3, 7, 9, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w3 h3⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                     (by
                      intro v hv
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      exacts [⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨w18, m18, (by decide : ∀ z ∈ [4, 5, 6, 8, 10, 12, 14, 16], z ∈ [4, 5, 6, 8, 10, 12, 14, 16, 18]) w18 h18⟩])
                     (by decide)
                   ·
                    rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 7, 9, 11, 13, 15, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2] ∨ z ∈ [0, 1, 3, 7, 9, 11, 13, 15, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w18 h18 with h18 | h18
                    ·
                     exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18] (by decide) (by decide)
                      (by
                       intro v hv
                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                       exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                      (by
                       intro v hv
                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                       exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨w18, m18, (by decide : ∀ z ∈ [2], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18]) w18 h18⟩])
                      (by decide)
                    ·
                     rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10, 12, 14] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w16 h16 with h16 | h16
                     ·
                      exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16] (by decide) (by decide)
                       (by
                        intro v hv
                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                       (by
                        intro v hv
                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨w16, m16, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [2, 4, 6, 8, 10, 12, 14, 16]) w16 h16⟩])
                       (by decide)
                     ·
                      rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [7, 8, 9, 11, 13, 15, 17] ∨ z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w19 h19 with h19 | h19
                      ·
                       exact fin [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [7, 8, 9, 11, 13, 15, 17, 19] (by decide) (by decide)
                        (by
                         intro v hv
                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                         exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w6 h6⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                        (by
                         intro v hv
                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                         exacts [⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [7, 8, 9, 11, 13, 15, 17], z ∈ [7, 8, 9, 11, 13, 15, 17, 19]) w19 h19⟩])
                        (by decide)
                      ·
                       rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8, 10] ∨ z ∈ [0, 1, 3, 5, 7, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w12 h12 with h12 | h12
                       ·
                        exact fin [0, 1, 3, 5, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12] (by decide) (by decide)
                         (by
                          intro v hv
                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                         (by
                          intro v hv
                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                          exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨w12, m12, (by decide : ∀ z ∈ [2, 4, 6, 8, 10], z ∈ [2, 4, 6, 8, 10, 12]) w12 h12⟩])
                         (by decide)
                       ·
                        rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 4, 6, 8] ∨ z ∈ [0, 1, 3, 5, 7, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w10 h10 with h10 | h10
                        ·
                         exact fin [0, 1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10] (by decide) (by decide)
                          (by
                           intro v hv
                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                           exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                          (by
                           intro v hv
                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                           rcases hv with rfl | rfl | rfl | rfl | rfl
                           exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨w10, m10, (by decide : ∀ z ∈ [2, 4, 6, 8], z ∈ [2, 4, 6, 8, 10]) w10 h10⟩])
                          (by decide)
                        ·
                         rcases (by decide : ∀ z ∈ [0, 2, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [7, 9, 11]) w3 h3 with h3 | h3
                         ·
                          rcases (by decide : ∀ z ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [5, 7, 9, 11] ∨ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w36 h36 with h36 | h36
                          ·
                           exact fin [0, 1, 2, 3, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                            (by
                             intro v hv
                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                             exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [0, 2, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 1, 2, 3, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w3 h3⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                            (by
                             intro v hv
                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                             exacts [⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [5, 7, 9, 11], z ∈ [4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w36 h36⟩])
                            (by decide)
                          ·
                           rcases (by decide : ∀ z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [5, 7, 9, 11] ∨ z ∈ [0, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1 with h1 | h1
                           ·
                            exact fin [0, 2, 3, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                             (by
                              intro v hv
                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [0, 2, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 3, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w3 h3⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                             (by
                              intro v hv
                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              exacts [⟨w1, m1, (by decide : ∀ z ∈ [5, 7, 9, 11], z ∈ [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w1 h1⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                             (by decide)
                           ·
                            rcases (by decide : ∀ z ∈ [5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [5] ∨ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6 with h6 | h6
                            ·
                             exact fin [0, 1, 2, 3, 4, 5, 6] [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
                              (by
                               intro v hv
                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                               exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [5], z ∈ [0, 1, 2, 3, 4, 5, 6]) w6 h6⟩])
                              (by
                               intro v hv
                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                               exacts [⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w36 h36⟩])
                              (by decide)
                            ·
                             rcases (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33], z ∈ [3, 5, 7] ∨ z ∈ [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]) w34 h34 with h34 | h34
                             ·
                              exact fin [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 36] [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide) (by decide)
                               (by
                                intro v hv
                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [0, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 36]) w1 h1⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                               (by
                                intro v hv
                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨w34, m34, (by decide : ∀ z ∈ [3, 5, 7], z ∈ [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w34 h34⟩])
                               (by decide)
                             ·
                              rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] ∨ z ∈ [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36]) w30 h30 with h30 | h30
                              ·
                               exact fin [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide) (by decide)
                                (by
                                 intro v hv
                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                 exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [0, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                (by
                                 intro v hv
                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                 exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨w30, m30, (by decide : ∀ z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]) w30 h30⟩])
                                (by decide)
                              ·
                               rcases (by decide : ∀ z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w35 h35 with h35 | h35
                               ·
                                exact fin [0, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                                 (by
                                  intro v hv
                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                                 (by
                                  intro v hv
                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33], z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                                 (by decide)
                               ·
                                rcases (by decide : ∀ z ∈ [0, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0] ∨ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1 with h1 | h1
                                ·
                                 exact fin [0, 1, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                  (by
                                   intro v hv
                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                   rcases hv with rfl | rfl | rfl
                                   exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [0], z ∈ [0, 1, 36]) w1 h1⟩, ⟨0, b36_0, by decide⟩])
                                  (by
                                   intro v hv
                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                   exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                  (by decide)
                                ·
                                 rcases (by decide : ∀ z ∈ [0, 2, 4, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4] ∨ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5 with h5 | h5
                                 ·
                                  exact fin [0, 2, 3, 4, 5] [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
                                   (by
                                    intro v hv
                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                    rcases hv with rfl | rfl | rfl | rfl | rfl
                                    exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [0, 2, 4], z ∈ [0, 2, 3, 4, 5]) w5 h5⟩])
                                   (by
                                    intro v hv
                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    exacts [⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                   (by decide)
                                 ·
                                  rcases (by decide : ∀ z ∈ [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [3] ∨ z ∈ [1, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w4 h4 with h4 | h4
                                  ·
                                   exact fin [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
                                    (by
                                     intro v hv
                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                     rcases hv with rfl | rfl | rfl | rfl
                                     exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨w4, m4, (by decide : ∀ z ∈ [3], z ∈ [0, 2, 3, 4]) w4 h4⟩])
                                    (by
                                     intro v hv
                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                     exacts [⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                    (by decide)
                                  ·
                                   rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]) w33 h33 with h33 | h33
                                   ·
                                    exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35] (by decide) (by decide)
                                     (by
                                      intro v hv
                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 36]) w33 h33⟩, ⟨0, b36_0, by decide⟩])
                                     (by
                                      intro v hv
                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35]) w35 h35⟩])
                                     (by decide)
                                   ·
                                    rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [8] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]) w33 h33 with h33 | h33
                                    ·
                                     exact fin [0, 1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35, 36] [3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide)
                                      (by
                                       intro v hv
                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                       exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35, 36]) w6 h6⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                      (by
                                       intro v hv
                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                       exacts [⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [8], z ∈ [3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]) w33 h33⟩])
                                      (by decide)
                                    ·
                                     rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]) w31 h31 with h31 | h31
                                     ·
                                      exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33] (by decide) (by decide)
                                       (by
                                        intro v hv
                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36]) w31 h31⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                       (by
                                        intro v hv
                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33]) w33 h33⟩])
                                       (by decide)
                                     ·
                                      rcases (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [33, 35] ∨ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31]) w1 h1 with h1 | h1
                                      ·
                                       exact fin [0, 1, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide)
                                        (by
                                         intro v hv
                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                         exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [33, 35], z ∈ [0, 1, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                        (by
                                         intro v hv
                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                         exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w31 h31⟩])
                                        (by decide)
                                      ·
                                       rcases (by decide : ∀ z ∈ [0, 2, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 35] ∨ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]) w3 h3 with h3 | h3
                                       ·
                                        exact fin [0, 2, 3, 35] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36] (by decide) (by decide)
                                         (by
                                          intro v hv
                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                          rcases hv with rfl | rfl | rfl | rfl
                                          exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [0, 2, 35], z ∈ [0, 2, 3, 35]) w3 h3⟩, ⟨0, b35_0, by decide⟩])
                                         (by
                                          intro v hv
                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          exacts [⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36]) w1 h1⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                         (by decide)
                                       ·
                                        rcases (by decide : ∀ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [33, 35] ∨ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]) w5 h5 with h5 | h5
                                        ·
                                         exact fin [0, 2, 3, 5, 33, 35] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36] (by decide) (by decide)
                                          (by
                                           intro v hv
                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                           exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [33, 35], z ∈ [0, 2, 3, 5, 33, 35]) w5 h5⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                          (by
                                           intro v hv
                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                           exacts [⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36]) w1 h1⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                          (by decide)
                                        ·
                                         rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]) w29 h29 with h29 | h29
                                         ·
                                          exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31] (by decide) (by decide)
                                           (by
                                            intro v hv
                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                            exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36]) w29 h29⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                           (by
                                            intro v hv
                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                            exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31]) w31 h31⟩])
                                           (by decide)
                                         ·
                                          rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]) w27 h27 with h27 | h27
                                          ·
                                           exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29] (by decide) (by decide)
                                            (by
                                             intro v hv
                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                             exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36]) w27 h27⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                            (by
                                             intro v hv
                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                             exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29]) w29 h29⟩])
                                            (by decide)
                                          ·
                                           rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]) w25 h25 with h25 | h25
                                           ·
                                            exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27] (by decide) (by decide)
                                             (by
                                              intro v hv
                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨w25, m25, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w25 h25⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                             (by
                                              intro v hv
                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27]) w27 h27⟩])
                                             (by decide)
                                           ·
                                            rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]) w23 h23 with h23 | h23
                                            ·
                                             exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide) (by decide)
                                              (by
                                               intro v hv
                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                               exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨w23, m23, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w23 h23⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                              (by
                                               intro v hv
                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                               exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨w25, m25, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25]) w25 h25⟩])
                                              (by decide)
                                            ·
                                             rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20]) w21 h21 with h21 | h21
                                             ·
                                              exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23] (by decide) (by decide)
                                               (by
                                                intro v hv
                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨w21, m21, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w21 h21⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                               (by
                                                intro v hv
                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨w23, m23, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23]) w23 h23⟩])
                                               (by decide)
                                             ·
                                              rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18]) w19 h19 with h19 | h19
                                              ·
                                               exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21] (by decide) (by decide)
                                                (by
                                                 intro v hv
                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                 exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [0, 1, 3, 5, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w19 h19⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                (by
                                                 intro v hv
                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                 exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨w21, m21, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21]) w21 h21⟩])
                                                (by decide)
                                              ·
                                               rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16]) w17 h17 with h17 | h17
                                               ·
                                                exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 19] (by decide) (by decide)
                                                 (by
                                                  intro v hv
                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w17 h17⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                 (by
                                                  intro v hv
                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 19]) w19 h19⟩])
                                                 (by decide)
                                               ·
                                                rcases (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33], z ∈ [19, 21, 23, 25, 27, 29, 31, 33] ∨ z ∈ [13, 15, 17]) w3 h3 with h3 | h3
                                                ·
                                                 exact fin [0, 1, 3, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide) (by decide)
                                                  (by
                                                   intro v hv
                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                   exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [19, 21, 23, 25, 27, 29, 31, 33], z ∈ [0, 1, 3, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w3 h3⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                  (by
                                                   intro v hv
                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                   exacts [⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) w17 h17⟩])
                                                  (by decide)
                                                ·
                                                 rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14]) w15 h15 with h15 | h15
                                                 ·
                                                  exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 17] (by decide) (by decide)
                                                   (by
                                                    intro v hv
                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                   (by
                                                    intro v hv
                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 17]) w17 h17⟩])
                                                   (by decide)
                                                 ·
                                                  rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [16, 18, 20, 22, 24, 26, 28, 30] ∨ z ∈ [4, 6, 8, 10, 12, 14, 32, 34]) w0 h0 with h0 | h0
                                                  ·
                                                   exact fin [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 34, 36] (by decide) (by decide)
                                                    (by
                                                     intro v hv
                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                     exacts [⟨w0, m0, (by decide : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30], z ∈ [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35]) w0 h0⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                    (by
                                                     intro v hv
                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                     exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 34, 36]) w15 h15⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                    (by decide)
                                                  ·
                                                   rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 32, 34], z ∈ [32, 34] ∨ z ∈ [4, 6, 8, 10, 12, 14]) w0 h0 with h0 | h0
                                                   ·
                                                    exact fin [0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide)
                                                     (by
                                                      intro v hv
                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                      exacts [⟨w0, m0, (by decide : ∀ z ∈ [32, 34], z ∈ [0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w0 h0⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                     (by
                                                      intro v hv
                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                      exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) w19 h19⟩])
                                                     (by decide)
                                                   ·
                                                    rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 14, 15, 16, 17]) w11 h11 with h11 | h11
                                                    ·
                                                     exact fin [0, 1, 3, 5, 7, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17] (by decide) (by decide)
                                                      (by
                                                       intro v hv
                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                       exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                      (by
                                                       intro v hv
                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                       exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17]) w17 h17⟩])
                                                      (by decide)
                                                    ·
                                                     rcases (by decide : ∀ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [29, 31] ∨ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27]) w5 h5 with h5 | h5
                                                     ·
                                                      exact fin [0, 2, 4, 5, 29, 31, 33, 35] [1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [29, 31], z ∈ [0, 2, 4, 5, 29, 31, 33, 35]) w5 h5⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [13, 15, 17], z ∈ [1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                       (by decide)
                                                     ·
                                                      rcases (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [3, 5, 7, 9, 11] ∨ z ∈ [0, 1, 13, 15, 17, 19, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w24 h24 with h24 | h24
                                                      ·
                                                       exact fin [0, 1, 13, 15, 17, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24] (by decide) (by decide)
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [0, 1, 13, 15, 17, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨w24, m24, (by decide : ∀ z ∈ [3, 5, 7, 9, 11], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24]) w24 h24⟩])
                                                        (by decide)
                                                      ·
                                                       rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [2, 3, 5, 7, 9] ∨ z ∈ [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36]) w26 h26 with h26 | h26
                                                       ·
                                                        exact fin [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide) (by decide)
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨w26, m26, (by decide : ∀ z ∈ [2, 3, 5, 7, 9], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26]) w26 h26⟩])
                                                         (by decide)
                                                       ·
                                                        rcases (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [3, 5, 7, 9, 11] ∨ z ∈ [0, 1, 13, 15, 17, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w22 h22 with h22 | h22
                                                        ·
                                                         exact fin [0, 1, 13, 15, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22] (by decide) (by decide)
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [0, 1, 13, 15, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨w22, m22, (by decide : ∀ z ∈ [3, 5, 7, 9, 11], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22]) w22 h22⟩])
                                                          (by decide)
                                                        ·
                                                         rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w13 h13 with h13 | h13
                                                         ·
                                                          exact fin [0, 1, 3, 5, 7, 9, 11, 13, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide)
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w31 h31⟩])
                                                           (by decide)
                                                         ·
                                                          rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 4, 5, 6, 7, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36]) w9 h9 with h9 | h9
                                                          ·
                                                           exact fin [0, 2, 4, 5, 6, 7, 9, 25, 27, 29, 31, 33, 35] [1, 3, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [0, 2, 4, 5, 6, 7, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 5, 6, 7, 9, 25, 27, 29, 31, 33, 35]) w9 h9⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [13, 15, 17], z ∈ [1, 3, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                            (by decide)
                                                          ·
                                                           rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 4, 5, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36]) w7 h7 with h7 | h7
                                                           ·
                                                            exact fin [0, 2, 4, 5, 7, 25, 27, 29, 31, 33, 35] [1, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                             (by
                                                              intro v hv
                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                              exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [0, 2, 4, 5, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 5, 7, 25, 27, 29, 31, 33, 35]) w7 h7⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                             (by
                                                              intro v hv
                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                              exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [13, 15, 17], z ∈ [1, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                             (by decide)
                                                           ·
                                                            rcases (by decide : ∀ z ∈ [1, 3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3, 36] ∨ z ∈ [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34]) w7 h7 with h7 | h7
                                                            ·
                                                             exact fin [0, 1, 3, 5, 7, 36] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                                              (by
                                                               intro v hv
                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                                               exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [1, 3, 36], z ∈ [0, 1, 3, 5, 7, 36]) w7 h7⟩, ⟨0, b36_0, by decide⟩])
                                                              (by
                                                               intro v hv
                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                               exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                                              (by decide)
                                                            ·
                                                             rcases (by decide : ∀ z ∈ [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34], z ∈ [6] ∨ z ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34]) w7 h7 with h7 | h7
                                                             ·
                                                              exact fin [0, 2, 4, 6, 7, 29, 31, 33, 35] [1, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [6], z ∈ [0, 2, 4, 6, 7, 29, 31, 33, 35]) w7 h7⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27], z ∈ [1, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                               (by decide)
                                                             ·
                                                              rcases (by decide : ∀ z ∈ [1, 3, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36], z ∈ [8] ∨ z ∈ [1, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36]) w9 h9 with h9 | h9
                                                              ·
                                                               exact fin [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [6, 8, 9] (by decide) (by decide)
                                                                (by
                                                                 intro v hv
                                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                 exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34], z ∈ [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w7 h7⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                (by
                                                                 intro v hv
                                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                 rcases hv with rfl | rfl | rfl
                                                                 exacts [⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [8], z ∈ [6, 8, 9]) w9 h9⟩])
                                                                (by decide)
                                                              ·
                                                               rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 14, 15, 16, 17], z ∈ [2, 4, 6, 8, 10] ∨ z ∈ [14, 15, 16, 17]) w11 h11 with h11 | h11
                                                               ·
                                                                exact fin [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 11] (by decide) (by decide)
                                                                 (by
                                                                  intro v hv
                                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                  exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [1, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                 (by
                                                                  intro v hv
                                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                                                  exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [2, 4, 6, 8, 10], z ∈ [2, 4, 6, 8, 10, 11]) w11 h11⟩])
                                                                 (by decide)
                                                               ·
                                                                rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [2, 4, 6, 8, 10, 12] ∨ z ∈ [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w13 h13 with h13 | h13
                                                                ·
                                                                 exact fin [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13] (by decide) (by decide)
                                                                  (by
                                                                   intro v hv
                                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                   exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [14, 15, 16, 17], z ∈ [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                  (by
                                                                   intro v hv
                                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                   exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12], z ∈ [2, 4, 6, 8, 10, 12, 13]) w13 h13⟩])
                                                                  (by decide)
                                                                ·
                                                                 rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [4, 6, 8, 10, 12, 14] ∨ z ∈ [2]) w15 h15 with h15 | h15
                                                                 ·
                                                                  exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 15] (by decide) (by decide)
                                                                   (by
                                                                    intro v hv
                                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                    exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                   (by
                                                                    intro v hv
                                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                    exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14], z ∈ [4, 6, 8, 10, 12, 14, 15]) w15 h15⟩])
                                                                   (by decide)
                                                                 ·
                                                                  rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [4, 6, 8, 10, 12, 14, 16] ∨ z ∈ [2]) w17 h17 with h17 | h17
                                                                  ·
                                                                   exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 17] (by decide) (by decide)
                                                                    (by
                                                                     intro v hv
                                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                     exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                    (by
                                                                     intro v hv
                                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                     exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16], z ∈ [4, 6, 8, 10, 12, 14, 16, 17]) w17 h17⟩])
                                                                    (by decide)
                                                                  ·
                                                                   rcases (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] ∨ z ∈ [2]) w35 h35 with h35 | h35
                                                                   ·
                                                                    exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 36] [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                                                     (by
                                                                      intro v hv
                                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                      exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 36]) w17 h17⟩, ⟨0, b36_0, by decide⟩])
                                                                     (by
                                                                      intro v hv
                                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                      exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                                                     (by decide)
                                                                   ·
                                                                    rcases (by decide : ∀ z ∈ [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] ∨ z ∈ [17]) w13 h13 with h13 | h13
                                                                    ·
                                                                     exact fin [0, 1, 3, 5, 7, 9, 11, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 15, 17] (by decide) (by decide)
                                                                      (by
                                                                       intro v hv
                                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                       exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                      (by
                                                                       intro v hv
                                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                       exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [2, 4, 6, 8, 10, 12, 14, 15, 17]) w17 h17⟩])
                                                                      (by decide)
                                                                    ·
                                                                     rcases (by decide : ∀ z ∈ [14, 15, 16, 17], z ∈ [14, 16, 17] ∨ z ∈ [15]) w11 h11 with h11 | h11
                                                                     ·
                                                                      exact fin [0, 1, 3, 5, 7, 9, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13, 15] (by decide) (by decide)
                                                                       (by
                                                                        intro v hv
                                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                        exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [14, 16, 17], z ∈ [0, 1, 3, 5, 7, 9, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                       (by
                                                                        intro v hv
                                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                        exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [2, 4, 6, 8, 10, 12, 13, 15]) w15 h15⟩])
                                                                       (by decide)
                                                                     ·
                                                                      rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] ∨ z ∈ [2]) w29 h29 with h29 | h29
                                                                      ·
                                                                       exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide) (by decide)
                                                                        (by
                                                                         intro v hv
                                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                         exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 30, 31, 32, 33, 34, 35, 36]) w17 h17⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                        (by
                                                                         intro v hv
                                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                         exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) w29 h29⟩])
                                                                        (by decide)
                                                                      ·
                                                                       rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] ∨ z ∈ [2]) w31 h31 with h31 | h31
                                                                       ·
                                                                        exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31] (by decide) (by decide)
                                                                         (by
                                                                          intro v hv
                                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                          exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36]) w29 h29⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                         (by
                                                                          intro v hv
                                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                          exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31]) w31 h31⟩])
                                                                         (by decide)
                                                                       ·
                                                                        rcases (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] ∨ z ∈ [2]) w33 h33 with h33 | h33
                                                                        ·
                                                                         exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33] (by decide) (by decide)
                                                                          (by
                                                                           intro v hv
                                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                           exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36]) w31 h31⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                          (by
                                                                           intro v hv
                                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                           exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33]) w33 h33⟩])
                                                                          (by decide)
                                                                        ·
                                                                         rcases (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31], z ∈ [17, 19, 21, 23, 25, 27, 29, 31] ∨ z ∈ [13, 15]) w1 h1 with h1 | h1
                                                                         ·
                                                                          exact fin [0, 1, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15] (by decide) (by decide)
                                                                           (by
                                                                            intro v hv
                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                            exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [17, 19, 21, 23, 25, 27, 29, 31], z ∈ [0, 1, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                           (by
                                                                            intro v hv
                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                            exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15]) w15 h15⟩])
                                                                           (by decide)
                                                                         ·
                                                                          rcases (by decide : ∀ z ∈ [13, 15], z ∈ [13] ∨ z ∈ [15]) w1 h1 with h1 | h1
                                                                          ·
                                                                           exact fin [0, 2, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 4, 6, 8, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                            (by
                                                                             intro v hv
                                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                             exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [15], z ∈ [0, 2, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w11 h11⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                            (by
                                                                             intro v hv
                                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                             exacts [⟨w1, m1, (by decide : ∀ z ∈ [13], z ∈ [1, 4, 6, 8, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w1 h1⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                            (by decide)
                                                                          ·
                                                                           rcases (by decide : ∀ z ∈ [13, 15, 17], z ∈ [15] ∨ z ∈ [13, 17]) w3 h3 with h3 | h3
                                                                           ·
                                                                            exact fin [0, 2, 4, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 8, 10, 12, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                             (by
                                                                              intro v hv
                                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                              exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [17], z ∈ [0, 2, 4, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w13 h13⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                             (by
                                                                              intro v hv
                                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                              exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [15], z ∈ [1, 3, 6, 8, 10, 12, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                             (by decide)
                                                                           ·
                                                                            rcases (by decide : ∀ z ∈ [13, 17], z ∈ [17] ∨ z ∈ [13]) w3 h3 with h3 | h3
                                                                            ·
                                                                             exact fin [0, 2, 4, 5, 6, 7, 9, 11, 13, 15, 29, 31, 33, 35] [1, 3, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                              (by
                                                                               intro v hv
                                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                               exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 2, 4, 5, 6, 7, 9, 11, 13, 15, 29, 31, 33, 35]) w15 h15⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                              (by
                                                                               intro v hv
                                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                               exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [17], z ∈ [1, 3, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                              (by decide)
                                                                            ·
                                                                             rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14], z ∈ [10, 12, 14] ∨ z ∈ [4, 6, 8]) w0 h0 with h0 | h0
                                                                             ·
                                                                              exact fin [0, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                                                                               (by
                                                                                intro v hv
                                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                exacts [⟨w0, m0, (by decide : ∀ z ∈ [10, 12, 14], z ∈ [0, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w0 h0⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                               (by
                                                                                intro v hv
                                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                                                                               (by decide)
                                                                             ·
                                                                              rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], z ∈ [4, 6, 8, 10, 12, 14, 16, 18] ∨ z ∈ [2, 20, 22]) w23 h23 with h23 | h23
                                                                              ·
                                                                               exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 19, 21, 23] (by decide) (by decide)
                                                                                (by
                                                                                 intro v hv
                                                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                 exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w17 h17⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                (by
                                                                                 intro v hv
                                                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                 exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨w23, m23, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 19, 21, 23]) w23 h23⟩])
                                                                                (by decide)
                                                                              ·
                                                                               rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26] ∨ z ∈ [2, 4, 6]) w27 h27 with h27 | h27
                                                                               ·
                                                                                exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36] [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide) (by decide)
                                                                                 (by
                                                                                  intro v hv
                                                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                  exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                 (by
                                                                                  intro v hv
                                                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                  exacts [⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) w27 h27⟩])
                                                                                 (by decide)
                                                                               ·
                                                                                rcases (by decide : ∀ z ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27], z ∈ [15, 17, 19, 21, 23, 25, 27] ∨ z ∈ [9, 11, 13]) w5 h5 with h5 | h5
                                                                                ·
                                                                                 exact fin [0, 2, 4, 5, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                                  (by
                                                                                   intro v hv
                                                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                   exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [15, 17, 19, 21, 23, 25, 27], z ∈ [0, 2, 4, 5, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                  (by
                                                                                   intro v hv
                                                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                   exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [13], z ∈ [1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                                  (by decide)
                                                                                ·
                                                                                 rcases (by decide : ∀ z ∈ [9, 11, 13], z ∈ [13] ∨ z ∈ [9, 11]) w5 h5 with h5 | h5
                                                                                 ·
                                                                                  exact fin [0, 2, 4, 6, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                                   (by
                                                                                    intro v hv
                                                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                    exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [15], z ∈ [0, 2, 4, 6, 7, 9, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w11 h11⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                   (by
                                                                                    intro v hv
                                                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                    exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [13], z ∈ [1, 3, 5, 8, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                                   (by decide)
                                                                                 ·
                                                                                  rcases (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18], z ∈ [10, 12, 14, 16] ∨ z ∈ [2, 4, 6, 18]) w19 h19 with h19 | h19
                                                                                  ·
                                                                                   exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [8, 10, 12, 14, 16, 17, 19] (by decide) (by decide)
                                                                                    (by
                                                                                     intro v hv
                                                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                     exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨20, b18_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                    (by
                                                                                     intro v hv
                                                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                     exacts [⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [10, 12, 14, 16], z ∈ [8, 10, 12, 14, 16, 17, 19]) w19 h19⟩])
                                                                                    (by decide)
                                                                                  ·
                                                                                   rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24], z ∈ [6, 8, 10, 12, 14, 16, 18] ∨ z ∈ [2, 4, 20, 22, 24]) w25 h25 with h25 | h25
                                                                                   ·
                                                                                    exact fin [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [6, 8, 10, 12, 14, 16, 18, 19, 21, 23, 25] (by decide) (by decide)
                                                                                     (by
                                                                                      intro v hv
                                                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                      exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w17 h17⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                     (by
                                                                                      intro v hv
                                                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                      exacts [⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨w25, m25, (by decide : ∀ z ∈ [6, 8, 10, 12, 14, 16, 18], z ∈ [6, 8, 10, 12, 14, 16, 18, 19, 21, 23, 25]) w25 h25⟩])
                                                                                     (by decide)
                                                                                   ·
                                                                                    rcases (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [17, 19, 21, 23, 25, 27, 29] ∨ z ∈ [13, 15, 31, 33, 35]) w36 h36 with h36 | h36
                                                                                    ·
                                                                                     exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 31, 33, 35] [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36] (by decide) (by decide)
                                                                                      (by
                                                                                       intro v hv
                                                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                       exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 31, 33, 35]) w15 h15⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                      (by
                                                                                       intro v hv
                                                                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                       exacts [⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [17, 19, 21, 23, 25, 27, 29], z ∈ [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36]) w36 h36⟩])
                                                                                      (by decide)
                                                                                    ·
                                                                                     rcases (by decide : ∀ z ∈ [13, 15, 31, 33, 35], z ∈ [31, 33, 35] ∨ z ∈ [13, 15]) w36 h36 with h36 | h36
                                                                                     ·
                                                                                      exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
                                                                                       (by
                                                                                        intro v hv
                                                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                        exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]) w29 h29⟩])
                                                                                       (by
                                                                                        intro v hv
                                                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                        exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [31, 33, 35], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36]) w36 h36⟩])
                                                                                       (by decide)
                                                                                     ·
                                                                                      rcases (by decide : ∀ z ∈ [13, 15], z ∈ [13] ∨ z ∈ [15]) w36 h36 with h36 | h36
                                                                                      ·
                                                                                       exact fin [0, 1, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                                        (by
                                                                                         intro v hv
                                                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                         exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [15], z ∈ [0, 1, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                        (by
                                                                                         intro v hv
                                                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                         exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨w36, m36, (by decide : ∀ z ∈ [13], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w36 h36⟩])
                                                                                        (by decide)
                                                                                      ·
                                                                                       rcases (by decide : ∀ z ∈ [1, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] ∨ z ∈ [13, 15, 17, 19, 21, 23]) w9 h9 with h9 | h9
                                                                                       ·
                                                                                        exact fin [0, 1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                                                                                         (by
                                                                                          intro v hv
                                                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                          exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [1, 3, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w9 h9⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                         (by
                                                                                          intro v hv
                                                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                          exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2], z ∈ [2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                                                                                         (by decide)
                                                                                       ·
                                                                                        rcases (by decide : ∀ z ∈ [9, 11], z ∈ [11] ∨ z ∈ [9]) w5 h5 with h5 | h5
                                                                                        ·
                                                                                         exact fin [0, 2, 4, 6, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                                          (by
                                                                                           intro v hv
                                                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                           exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [13, 15, 17, 19, 21, 23], z ∈ [0, 2, 4, 6, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w9 h9⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                          (by
                                                                                           intro v hv
                                                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                           exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [11], z ∈ [1, 3, 5, 8, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                                          (by decide)
                                                                                        ·
                                                                                         rcases (by decide : ∀ z ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 34], z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] ∨ z ∈ [11, 13, 15, 17, 19, 21, 23]) w7 h7 with h7 | h7
                                                                                         ·
                                                                                          exact fin [0, 1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [2, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                                                                                           (by
                                                                                            intro v hv
                                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                            exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [0, 1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w7 h7⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                                                           (by
                                                                                            intro v hv
                                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                            exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2], z ∈ [2, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                                                                                           (by decide)
                                                                                         ·
                                                                                          exact fin [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                                                           (by
                                                                                            intro v hv
                                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                            exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [11, 13, 15, 17, 19, 21, 23], z ∈ [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w7 h7⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                                                           (by
                                                                                            intro v hv
                                                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                                            exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [9], z ∈ [1, 3, 5, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                                                           (by decide)
                         ·
                          rcases (by decide : ∀ z ∈ [0, 2, 4, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [9, 11]) w5 h5 with h5 | h5
                          ·
                           exact fin [0, 2, 4, 5, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                            (by
                             intro v hv
                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                             exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [0, 2, 4, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 5, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                            (by
                             intro v hv
                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                             exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [7, 9, 11], z ∈ [1, 3, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                            (by decide)
                          ·
                           rcases (by decide : ∀ z ∈ [5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [5] ∨ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6 with h6 | h6
                           ·
                            exact fin [0, 2, 4, 5, 6, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                             (by
                              intro v hv
                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [5], z ∈ [0, 2, 4, 5, 6, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w6 h6⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                             (by
                              intro v hv
                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [7, 9, 11], z ∈ [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                             (by decide)
                           ·
                            rcases (by decide : ∀ z ∈ [0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [7] ∨ z ∈ [0, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1 with h1 | h1
                            ·
                             exact fin [0, 2, 3, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 4, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                              (by
                               intro v hv
                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                               exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [9, 11], z ∈ [0, 2, 3, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                              (by
                               intro v hv
                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                               exacts [⟨w1, m1, (by decide : ∀ z ∈ [7], z ∈ [1, 4, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w1 h1⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                              (by decide)
                            ·
                             rcases (by decide : ∀ z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w35 h35 with h35 | h35
                             ·
                              exact fin [0, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                               (by
                                intro v hv
                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w6 h6⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                               (by
                                intro v hv
                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33], z ∈ [1, 3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                               (by decide)
                             ·
                              rcases (by decide : ∀ z ∈ [0, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0] ∨ z ∈ [5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w1 h1 with h1 | h1
                              ·
                               exact fin [0, 1, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                (by
                                 intro v hv
                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                 rcases hv with rfl | rfl | rfl
                                 exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [0], z ∈ [0, 1, 36]) w1 h1⟩, ⟨0, b36_0, by decide⟩])
                                (by
                                 intro v hv
                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                 exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                (by decide)
                              ·
                               rcases (by decide : ∀ z ∈ [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [3] ∨ z ∈ [1, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w4 h4 with h4 | h4
                               ·
                                exact fin [0, 2, 3, 4] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide)
                                 (by
                                  intro v hv
                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                  rcases hv with rfl | rfl | rfl | rfl
                                  exacts [⟨2, b0_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨w4, m4, (by decide : ∀ z ∈ [3], z ∈ [0, 2, 3, 4]) w4 h4⟩])
                                 (by
                                  intro v hv
                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  exacts [⟨w1, m1, (by decide : ∀ z ∈ [5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨36, b35_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                 (by decide)
                               ·
                                rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]) w33 h33 with h33 | h33
                                ·
                                 exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35] (by decide) (by decide)
                                  (by
                                   intro v hv
                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                   exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 36]) w33 h33⟩, ⟨0, b36_0, by decide⟩])
                                  (by
                                   intro v hv
                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                   exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35]) w35 h35⟩])
                                  (by decide)
                                ·
                                 rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [8] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]) w33 h33 with h33 | h33
                                 ·
                                  exact fin [0, 1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35, 36] [3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide)
                                   (by
                                    intro v hv
                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35, 36]) w6 h6⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                   (by
                                    intro v hv
                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                    exacts [⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [8], z ∈ [3, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]) w33 h33⟩])
                                   (by decide)
                                 ·
                                  rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]) w31 h31 with h31 | h31
                                  ·
                                   exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33] (by decide) (by decide)
                                    (by
                                     intro v hv
                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                     exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36]) w31 h31⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                    (by
                                     intro v hv
                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                     exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨w33, m33, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33]) w33 h33⟩])
                                    (by decide)
                                  ·
                                   rcases (by decide : ∀ z ∈ [5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [33, 35] ∨ z ∈ [5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]) w1 h1 with h1 | h1
                                   ·
                                    exact fin [0, 1, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide)
                                     (by
                                      intro v hv
                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      exacts [⟨1, b0_1, by decide⟩, ⟨w1, m1, (by decide : ∀ z ∈ [33, 35], z ∈ [0, 1, 32, 33, 34, 35, 36]) w1 h1⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                     (by
                                      intro v hv
                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                      exacts [⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w31 h31⟩])
                                     (by decide)
                                   ·
                                    rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]) w29 h29 with h29 | h29
                                    ·
                                     exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31] (by decide) (by decide)
                                      (by
                                       intro v hv
                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                       exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36]) w29 h29⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                      (by
                                       intro v hv
                                       simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                       rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                       exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31]) w31 h31⟩])
                                      (by decide)
                                    ·
                                     rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]) w27 h27 with h27 | h27
                                     ·
                                      exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29] (by decide) (by decide)
                                       (by
                                        intro v hv
                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36]) w27 h27⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                       (by
                                        intro v hv
                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                        exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨w29, m29, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29]) w29 h29⟩])
                                       (by decide)
                                     ·
                                      rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]) w25 h25 with h25 | h25
                                      ·
                                       exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27] (by decide) (by decide)
                                        (by
                                         intro v hv
                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                         exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨w25, m25, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w25 h25⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                        (by
                                         intro v hv
                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                         exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27]) w27 h27⟩])
                                        (by decide)
                                      ·
                                       rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]) w23 h23 with h23 | h23
                                       ·
                                        exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide) (by decide)
                                         (by
                                          intro v hv
                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨w23, m23, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w23 h23⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                         (by
                                          intro v hv
                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨w25, m25, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25]) w25 h25⟩])
                                         (by decide)
                                       ·
                                        rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20]) w21 h21 with h21 | h21
                                        ·
                                         exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23] (by decide) (by decide)
                                          (by
                                           intro v hv
                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                           exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨w21, m21, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w21 h21⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                          (by
                                           intro v hv
                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                           exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨w23, m23, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23]) w23 h23⟩])
                                          (by decide)
                                        ·
                                         rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 16, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 10, 12, 14, 16, 18]) w19 h19 with h19 | h19
                                         ·
                                          exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21] (by decide) (by decide)
                                           (by
                                            intro v hv
                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                            exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [0, 1, 3, 5, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w19 h19⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                           (by
                                            intro v hv
                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                            exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨w21, m21, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21]) w21 h21⟩])
                                           (by decide)
                                         ·
                                          rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14, 16]) w17 h17 with h17 | h17
                                          ·
                                           exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 19] (by decide) (by decide)
                                            (by
                                             intro v hv
                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                             exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w17 h17⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                            (by
                                             intro v hv
                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                             exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 19]) w19 h19⟩])
                                            (by decide)
                                          ·
                                           rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 14]) w15 h15 with h15 | h15
                                           ·
                                            exact fin [0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 17] (by decide) (by decide)
                                             (by
                                              intro v hv
                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                             (by
                                              intro v hv
                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 17]) w17 h17⟩])
                                             (by decide)
                                           ·
                                            rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [16, 18, 20, 22, 24, 26, 28, 30] ∨ z ∈ [4, 6, 8, 10, 12, 14, 32, 34]) w0 h0 with h0 | h0
                                            ·
                                             exact fin [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 34, 36] (by decide) (by decide)
                                              (by
                                               intro v hv
                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                               exacts [⟨w0, m0, (by decide : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30], z ∈ [0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35]) w0 h0⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                              (by
                                               intro v hv
                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                               exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 34, 36]) w15 h15⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                              (by decide)
                                            ·
                                             rcases (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 32, 34], z ∈ [32, 34] ∨ z ∈ [4, 6, 8, 10, 12, 14]) w0 h0 with h0 | h0
                                             ·
                                              exact fin [0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (by decide) (by decide)
                                               (by
                                                intro v hv
                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                exacts [⟨w0, m0, (by decide : ∀ z ∈ [32, 34], z ∈ [0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w0 h0⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                               (by
                                                intro v hv
                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                exacts [⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨w19, m19, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18], z ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) w19 h19⟩])
                                               (by decide)
                                             ·
                                              rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 14, 15, 16, 17]) w11 h11 with h11 | h11
                                              ·
                                               exact fin [0, 1, 3, 5, 7, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17] (by decide) (by decide)
                                                (by
                                                 intro v hv
                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                 exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                (by
                                                 intro v hv
                                                 simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                 rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                 exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17]) w17 h17⟩])
                                                (by decide)
                                              ·
                                               rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 4, 6, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 5, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w7 h7 with h7 | h7
                                               ·
                                                exact fin [0, 2, 4, 6, 7, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                 (by
                                                  intro v hv
                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [0, 2, 4, 6, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 6, 7, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w7 h7⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                 (by
                                                  intro v hv
                                                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [9, 11], z ∈ [1, 3, 5, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                 (by decide)
                                               ·
                                                rcases (by decide : ∀ z ∈ [1, 3, 5, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [1, 3, 5, 36] ∨ z ∈ [10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w7 h7 with h7 | h7
                                                ·
                                                 exact fin [0, 1, 3, 5, 7, 36] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                                  (by
                                                   intro v hv
                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                                   exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [1, 3, 5, 36], z ∈ [0, 1, 3, 5, 7, 36]) w7 h7⟩, ⟨0, b36_0, by decide⟩])
                                                  (by
                                                   intro v hv
                                                   simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                   exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                                  (by decide)
                                                ·
                                                 rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4, 6, 8, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w13 h13 with h13 | h13
                                                 ·
                                                  exact fin [0, 1, 3, 5, 7, 9, 11, 13, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide)
                                                   (by
                                                    intro v hv
                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 9, 11, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 11, 13, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                   (by
                                                    intro v hv
                                                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) w31 h31⟩])
                                                   (by decide)
                                                 ·
                                                  rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [6, 8] ∨ z ∈ [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9 with h9 | h9
                                                  ·
                                                   exact fin [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [6, 8, 9] (by decide) (by decide)
                                                    (by
                                                     intro v hv
                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                     exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w7 h7⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                    (by
                                                     intro v hv
                                                     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                     rcases hv with rfl | rfl | rfl
                                                     exacts [⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [6, 8], z ∈ [6, 8, 9]) w9 h9⟩])
                                                    (by decide)
                                                  ·
                                                   rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 14, 15, 16, 17], z ∈ [6, 8, 10] ∨ z ∈ [2, 4, 14, 15, 16, 17]) w11 h11 with h11 | h11
                                                   ·
                                                    exact fin [0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [6, 8, 10, 11] (by decide) (by decide)
                                                     (by
                                                      intro v hv
                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                      exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                     (by
                                                      intro v hv
                                                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                      rcases hv with rfl | rfl | rfl | rfl
                                                      exacts [⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [6, 8, 10], z ∈ [6, 8, 10, 11]) w11 h11⟩])
                                                     (by decide)
                                                   ·
                                                    rcases (by decide : ∀ z ∈ [7, 9, 11], z ∈ [7, 9] ∨ z ∈ [11]) w3 h3 with h3 | h3
                                                    ·
                                                     rcases (by decide : ∀ z ∈ [9, 11], z ∈ [11] ∨ z ∈ [9]) w5 h5 with h5 | h5
                                                     ·
                                                      exact fin [0, 2, 4, 5, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [11], z ∈ [0, 2, 4, 5, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w5 h5⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [7, 9], z ∈ [1, 3, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨7, b6_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                       (by decide)
                                                     ·
                                                      rcases (by decide : ∀ z ∈ [10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [11, 13] ∨ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w7 h7 with h7 | h7
                                                      ·
                                                       exact fin [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [11, 13], z ∈ [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w7 h7⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨w5, m5, (by decide : ∀ z ∈ [9], z ∈ [1, 3, 5, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w5 h5⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                        (by decide)
                                                      ·
                                                       rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [2, 4, 6, 8] ∨ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]) w31 h31 with h31 | h31
                                                       ·
                                                        exact fin [0, 1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 35, 36] [2, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) (by decide)
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨w7, m7, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [0, 1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 35, 36]) w7 h7⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [2, 4, 6, 8], z ∈ [2, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]) w31 h31⟩])
                                                         (by decide)
                                                       ·
                                                        rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [2, 4, 6] ∨ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26]) w27 h27 with h27 | h27
                                                        ·
                                                         exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36] [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29, 30, 31] (by decide) (by decide)
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [2, 4, 6], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36]) w27 h27⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨w31, m31, (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29, 30, 31]) w31 h31⟩])
                                                          (by decide)
                                                        ·
                                                         rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [2, 4, 6] ∨ z ∈ [8, 10, 12, 14]) w15 h15 with h15 | h15
                                                         ·
                                                          exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36] [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide) (by decide)
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2, 4, 6], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) w27 h27⟩])
                                                           (by decide)
                                                         ·
                                                          rcases (by decide : ∀ z ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34] ∨ z ∈ [10, 12, 14, 36]) w6 h6 with h6 | h6
                                                          ·
                                                           exact fin [0, 2, 4, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 36] (by decide) (by decide)
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨w6, m6, (by decide : ∀ z ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [0, 2, 4, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w6 h6⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨8, b7_8, by decide⟩, ⟨9, b8_9, by decide⟩, ⟨10, b9_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [8, 10, 12, 14], z ∈ [1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 36]) w15 h15⟩, ⟨1, b36_1, by decide⟩])
                                                            (by decide)
                                                          ·
                                                           rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [2, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] ∨ z ∈ [4, 6, 8, 10, 12]) w13 h13 with h13 | h13
                                                           ·
                                                            exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 15] (by decide) (by decide)
                                                             (by
                                                              intro v hv
                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                              exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [2, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                             (by
                                                              intro v hv
                                                              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                              exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [8, 10, 12, 14], z ∈ [4, 6, 8, 10, 12, 14, 15]) w15 h15⟩])
                                                             (by decide)
                                                           ·
                                                            rcases (by decide : ∀ z ∈ [2, 4, 14, 15, 16, 17], z ∈ [14, 15, 16, 17] ∨ z ∈ [2, 4]) w11 h11 with h11 | h11
                                                            ·
                                                             exact fin [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13] (by decide) (by decide)
                                                              (by
                                                               intro v hv
                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                               exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [14, 15, 16, 17], z ∈ [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                              (by
                                                               intro v hv
                                                               simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                               rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                               exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [4, 6, 8, 10, 12], z ∈ [2, 4, 6, 8, 10, 12, 13]) w13 h13⟩])
                                                              (by decide)
                                                            ·
                                                             rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] ∨ z ∈ [2, 4]) w9 h9 with h9 | h9
                                                             ·
                                                              exact fin [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 11] (by decide) (by decide)
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [0, 1, 3, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [2, 4], z ∈ [2, 4, 6, 8, 10, 11]) w11 h11⟩])
                                                               (by decide)
                                                             ·
                                                              exact fin [0, 1, 2, 3, 4, 5, 6, 7, 9, 28, 29, 30, 31, 32, 33, 34, 35, 36] [8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide) (by decide)
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨4, b3_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨6, b5_6, by decide⟩, ⟨7, b6_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [2, 4], z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                               (by
                                                                intro v hv
                                                                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                                rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                                exacts [⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨w27, m27, (by decide : ∀ z ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26], z ∈ [8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) w27 h27⟩])
                                                               (by decide)
                                                    ·
                                                     rcases (by decide : ∀ z ∈ [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], z ∈ [0, 2, 4, 5, 7, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ∨ z ∈ [1, 3, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w9 h9 with h9 | h9
                                                     ·
                                                      exact fin [0, 2, 4, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 8, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide)
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨2, b0_2, by decide⟩, ⟨4, b2_4, by decide⟩, ⟨5, b4_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [0, 2, 4, 5, 7, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35], z ∈ [0, 2, 4, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w9 h9⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨0, b35_0, by decide⟩])
                                                       (by
                                                        intro v hv
                                                        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                        exacts [⟨3, b1_3, by decide⟩, ⟨w3, m3, (by decide : ∀ z ∈ [11], z ∈ [1, 3, 6, 8, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w3 h3⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨12, b11_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨1, b36_1, by decide⟩])
                                                       (by decide)
                                                     ·
                                                      rcases (by decide : ∀ z ∈ [2, 4, 14, 15, 16, 17], z ∈ [2, 4] ∨ z ∈ [14, 15, 16, 17]) w11 h11 with h11 | h11
                                                      ·
                                                       exact fin [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 11] (by decide) (by decide)
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [1, 3, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w9 h9⟩, ⟨13, b12_13, by decide⟩, ⟨14, b13_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                        (by
                                                         intro v hv
                                                         simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                         rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                                                         exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [2, 4], z ∈ [2, 4, 6, 8, 10, 11]) w11 h11⟩])
                                                        (by decide)
                                                      ·
                                                       rcases (by decide : ∀ z ∈ [2, 4, 6, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [2, 4, 6, 10] ∨ z ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34]) w35 h35 with h35 | h35
                                                       ·
                                                        exact fin [0, 1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide)
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨w9, m9, (by decide : ∀ z ∈ [1, 3, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36], z ∈ [0, 1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]) w9 h9⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨20, b18_20, by decide⟩, ⟨22, b20_22, by decide⟩, ⟨24, b22_24, by decide⟩, ⟨26, b24_26, by decide⟩, ⟨28, b26_28, by decide⟩, ⟨30, b28_30, by decide⟩, ⟨32, b30_32, by decide⟩, ⟨34, b32_34, by decide⟩, ⟨36, b34_36, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                         (by
                                                          intro v hv
                                                          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                          exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨11, b10_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨19, b17_19, by decide⟩, ⟨21, b19_21, by decide⟩, ⟨23, b21_23, by decide⟩, ⟨25, b23_25, by decide⟩, ⟨27, b25_27, by decide⟩, ⟨29, b27_29, by decide⟩, ⟨31, b29_31, by decide⟩, ⟨33, b31_33, by decide⟩, ⟨35, b33_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [2, 4, 6, 10], z ∈ [2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35]) w35 h35⟩])
                                                         (by decide)
                                                       ·
                                                        rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14, 16], z ∈ [2] ∨ z ∈ [4, 6, 8, 10, 12, 14, 16]) w17 h17 with h17 | h17
                                                        ·
                                                         exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 36] [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide) (by decide)
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨17, b15_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 36]) w17 h17⟩, ⟨0, b36_0, by decide⟩])
                                                          (by
                                                           intro v hv
                                                           simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                           rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                           exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨18, b16_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨w35, m35, (by decide : ∀ z ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34], z ∈ [4, 6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) w35 h35⟩])
                                                          (by decide)
                                                        ·
                                                         rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 14], z ∈ [2] ∨ z ∈ [4, 6, 8, 10, 12, 14]) w15 h15 with h15 | h15
                                                         ·
                                                          exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 17] (by decide) (by decide)
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨15, b13_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [2], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w15 h15⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                           (by
                                                            intro v hv
                                                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                            exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨16, b14_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨w17, m17, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14, 16], z ∈ [4, 6, 8, 10, 12, 14, 16, 17]) w17 h17⟩])
                                                           (by decide)
                                                         ·
                                                          rcases (by decide : ∀ z ∈ [2, 4, 6, 8, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [2, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] ∨ z ∈ [4, 6, 8, 10, 12]) w13 h13 with h13 | h13
                                                          ·
                                                           exact fin [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 15] (by decide) (by decide)
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨1, b0_1, by decide⟩, ⟨2, b1_2, by decide⟩, ⟨3, b2_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨13, b11_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [2, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], z ∈ [0, 1, 2, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w13 h13⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨14, b12_14, by decide⟩, ⟨15, b14_15, by decide⟩, ⟨w15, m15, (by decide : ∀ z ∈ [4, 6, 8, 10, 12, 14], z ∈ [4, 6, 8, 10, 12, 14, 15]) w15 h15⟩])
                                                            (by decide)
                                                          ·
                                                           exact fin [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 13] (by decide) (by decide)
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨1, b0_1, by decide⟩, ⟨3, b1_3, by decide⟩, ⟨5, b3_5, by decide⟩, ⟨7, b5_7, by decide⟩, ⟨9, b7_9, by decide⟩, ⟨11, b9_11, by decide⟩, ⟨w11, m11, (by decide : ∀ z ∈ [14, 15, 16, 17], z ∈ [0, 1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) w11 h11⟩, ⟨15, b14_15, by decide⟩, ⟨16, b15_16, by decide⟩, ⟨17, b16_17, by decide⟩, ⟨18, b17_18, by decide⟩, ⟨19, b18_19, by decide⟩, ⟨20, b19_20, by decide⟩, ⟨21, b20_21, by decide⟩, ⟨22, b21_22, by decide⟩, ⟨23, b22_23, by decide⟩, ⟨24, b23_24, by decide⟩, ⟨25, b24_25, by decide⟩, ⟨26, b25_26, by decide⟩, ⟨27, b26_27, by decide⟩, ⟨28, b27_28, by decide⟩, ⟨29, b28_29, by decide⟩, ⟨30, b29_30, by decide⟩, ⟨31, b30_31, by decide⟩, ⟨32, b31_32, by decide⟩, ⟨33, b32_33, by decide⟩, ⟨34, b33_34, by decide⟩, ⟨35, b34_35, by decide⟩, ⟨0, b35_0, by decide⟩, ⟨0, b36_0, by decide⟩])
                                                            (by
                                                             intro v hv
                                                             simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                                                             rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                             exacts [⟨4, b2_4, by decide⟩, ⟨6, b4_6, by decide⟩, ⟨8, b6_8, by decide⟩, ⟨10, b8_10, by decide⟩, ⟨12, b10_12, by decide⟩, ⟨13, b12_13, by decide⟩, ⟨w13, m13, (by decide : ∀ z ∈ [4, 6, 8, 10, 12], z ∈ [2, 4, 6, 8, 10, 12, 13]) w13 h13⟩])
                                                            (by decide)
