import Mathlib

namespace PEqualNP.Outside.L_gct_137

noncomputable def P (x : ℝ) : ℝ := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

lemma P_continuous : Continuous P := by
  unfold P
  continuity

lemma P_zero_pos : 0 < P 0 := by norm_num [P]
lemma P_half_neg : P (1 / 2 : ℝ) < 0 := by norm_num [P]
lemma P_710_pos : 0 < P (7 / 10 : ℝ) := by norm_num [P]
lemma P_910_neg : P (9 / 10 : ℝ) < 0 := by norm_num [P]
lemma P_one_pos : 0 < P 1 := by norm_num [P]

lemma root1 : ∃ x : ℝ, x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ P x = 0 := by
  have hf : ContinuousOn P (Set.Icc (0 : ℝ) (1 / 2)) := P_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (P (1 / 2)) (P 0) := ⟨P_half_neg, P_zero_pos⟩
  rcases intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2) hf h0 with ⟨x, hx, hxP⟩
  exact ⟨x, hx, hxP⟩

lemma root2 : ∃ x : ℝ, x ∈ Set.Ioo (1 / 2 : ℝ) (7 / 10) ∧ P x = 0 := by
  have hf : ContinuousOn P (Set.Icc (1 / 2 : ℝ) (7 / 10)) := P_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (P (1 / 2)) (P (7 / 10)) := ⟨P_half_neg, P_710_pos⟩
  rcases intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10) hf h0 with ⟨x, hx, hxP⟩
  exact ⟨x, hx, hxP⟩

lemma root3 : ∃ x : ℝ, x ∈ Set.Ioo (7 / 10 : ℝ) (9 / 10) ∧ P x = 0 := by
  have hf : ContinuousOn P (Set.Icc (7 / 10 : ℝ) (9 / 10)) := P_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (P (9 / 10)) (P (7 / 10)) := ⟨P_910_neg, P_710_pos⟩
  rcases intermediate_value_Ioo' (by norm_num : (7 / 10 : ℝ) ≤ 9 / 10) hf h0 with ⟨x, hx, hxP⟩
  exact ⟨x, hx, hxP⟩

lemma root4 : ∃ x : ℝ, x ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ P x = 0 := by
  have hf : ContinuousOn P (Set.Icc (9 / 10 : ℝ) 1) := P_continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (P (9 / 10)) (P 1) := ⟨P_910_neg, P_one_pos⟩
  rcases intermediate_value_Ioo (by norm_num : (9 / 10 : ℝ) ≤ 1) hf h0 with ⟨x, hx, hxP⟩
  exact ⟨x, hx, hxP⟩

noncomputable def r1 : ℝ := Classical.choose root1
noncomputable def r2 : ℝ := Classical.choose root2
noncomputable def r3 : ℝ := Classical.choose root3
noncomputable def r4 : ℝ := Classical.choose root4

lemma r1_spec : 0 < r1 ∧ r1 < (1 / 2 : ℝ) ∧ P r1 = 0 := by
  have h := Classical.choose_spec root1
  rcases h with ⟨hmem, hP⟩
  rw [Set.mem_Ioo] at hmem
  exact ⟨hmem.1, hmem.2, hP⟩

lemma r2_spec : (1 / 2 : ℝ) < r2 ∧ r2 < (7 / 10 : ℝ) ∧ P r2 = 0 := by
  have h := Classical.choose_spec root2
  rcases h with ⟨hmem, hP⟩
  rw [Set.mem_Ioo] at hmem
  exact ⟨hmem.1, hmem.2, hP⟩

lemma r3_spec : (7 / 10 : ℝ) < r3 ∧ r3 < (9 / 10 : ℝ) ∧ P r3 = 0 := by
  have h := Classical.choose_spec root3
  rcases h with ⟨hmem, hP⟩
  rw [Set.mem_Ioo] at hmem
  exact ⟨hmem.1, hmem.2, hP⟩

lemma r4_spec : (9 / 10 : ℝ) < r4 ∧ r4 < 1 ∧ P r4 = 0 := by
  have h := Classical.choose_spec root4
  rcases h with ⟨hmem, hP⟩
  rw [Set.mem_Ioo] at hmem
  exact ⟨hmem.1, hmem.2, hP⟩

lemma r12 : r1 < r2 := lt_trans r1_spec.2.1 r2_spec.1
lemma r23 : r2 < r3 := lt_trans r2_spec.2.1 r3_spec.1
lemma r34 : r3 < r4 := lt_trans r3_spec.2.1 r4_spec.1
lemma r13 : r1 < r3 := lt_trans r12 r23
lemma r14 : r1 < r4 := lt_trans r13 r34
lemma r24 : r2 < r4 := lt_trans r23 r34

lemma r1_ne_r2 : r1 ≠ r2 := ne_of_lt r12
lemma r1_ne_r3 : r1 ≠ r3 := ne_of_lt r13
lemma r1_ne_r4 : r1 ≠ r4 := ne_of_lt r14
lemma r2_ne_r3 : r2 ≠ r3 := ne_of_lt r23
lemma r2_ne_r4 : r2 ≠ r4 := ne_of_lt r24
lemma r3_ne_r4 : r3 ≠ r4 := ne_of_lt r34

lemma card_ge_4 : 4 ≤ ({r1, r2, r3, r4} : Finset ℝ).card := by
  simp [r1_ne_r2, r1_ne_r3, r1_ne_r4, r2_ne_r3, r2_ne_r4, r3_ne_r4]

end PEqualNP.Outside.L_gct_137

open PEqualNP.Outside.L_gct_137

theorem PEqualNP.Outside.L_gct_137 : ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  refine ⟨{r1, r2, r3, r4}, card_ge_4, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨r1_spec.1, lt_trans r1_spec.2.1 (by norm_num : (1 / 2 : ℝ) < 1), by simpa [P] using r1_spec.2.2⟩
  · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) r2_spec.1, lt_trans r2_spec.2.1 (by norm_num : (7 / 10 : ℝ) < 1), by simpa [P] using r2_spec.2.2⟩
  · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 7 / 10) r3_spec.1, lt_trans r3_spec.2.1 (by norm_num : (9 / 10 : ℝ) < 1), by simpa [P] using r3_spec.2.2⟩
  · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 9 / 10) r4_spec.1, r4_spec.2.1, by simpa [P] using r4_spec.2.2⟩
