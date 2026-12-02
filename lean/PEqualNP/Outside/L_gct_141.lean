import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141

noncomputable def f (x : ℝ) : ℝ :=
  (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) -
    (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)

lemma f_continuous : Continuous f := by
  unfold f
  fun_prop

lemma root_of_pos_neg {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (le_of_lt hab) f_continuous.continuousOn hmem
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hfx; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => by rw [h] at hfx; linarith)
  exact ⟨x, hxa, hxb, hfx⟩

lemma root_of_neg_pos {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (le_of_lt hab) f_continuous.continuousOn hmem
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hfx; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => by rw [h] at hfx; linarith)
  exact ⟨x, hxa, hxb, hfx⟩

lemma f_p0 : 0 < f (1 / 2) := by unfold f; norm_num
lemma f_p1 : f (4 / 5) < 0 := by unfold f; norm_num
lemma f_p2 : 0 < f (8 / 9) := by unfold f; norm_num
lemma f_p3 : f 1 < 0 := by unfold f; norm_num
lemma f_p4 : 0 < f (9 / 8) := by unfold f; norm_num
lemma f_p5 : f (8 / 7) < 0 := by unfold f; norm_num
lemma f_p6 : 0 < f (22 / 19) := by unfold f; norm_num
lemma f_p7 : f 2 < 0 := by unfold f; norm_num

end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 :
∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0 := by
  classical
  obtain ⟨r1, hr1a, hr1b, hr1f⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.f_p0 PEqualNP.Outside.L_gct_141.f_p1
  obtain ⟨r2, hr2a, hr2b, hr2f⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.f_p1 PEqualNP.Outside.L_gct_141.f_p2
  obtain ⟨r3, hr3a, hr3b, hr3f⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.f_p2 PEqualNP.Outside.L_gct_141.f_p3
  obtain ⟨r4, hr4a, hr4b, hr4f⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.f_p3 PEqualNP.Outside.L_gct_141.f_p4
  obtain ⟨r5, hr5a, hr5b, hr5f⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.f_p4 PEqualNP.Outside.L_gct_141.f_p5
  obtain ⟨r6, hr6a, hr6b, hr6f⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.f_p5 PEqualNP.Outside.L_gct_141.f_p6
  obtain ⟨r7, hr7a, hr7b, hr7f⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.f_p6 PEqualNP.Outside.L_gct_141.f_p7
  refine ⟨{r1, r2, r3, r4, r5, r6, r7}, ?_, ?_⟩
  · have h12 : r1 < r2 := lt_trans hr1b hr2a
    have h23 : r2 < r3 := lt_trans hr2b hr3a
    have h34 : r3 < r4 := lt_trans hr3b hr4a
    have h45 : r4 < r5 := lt_trans hr4b hr5a
    have h56 : r5 < r6 := lt_trans hr5b hr6a
    have h67 : r6 < r7 := lt_trans hr6b hr7a
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' constructor
    all_goals try exact ne_of_lt (by linarith)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith, hr1f⟩
    · exact ⟨by linarith, hr2f⟩
    · exact ⟨by linarith, hr3f⟩
    · exact ⟨by linarith, hr4f⟩
    · exact ⟨by linarith, hr5f⟩
    · exact ⟨by linarith, hr6f⟩
    · exact ⟨by linarith, hr7f⟩
