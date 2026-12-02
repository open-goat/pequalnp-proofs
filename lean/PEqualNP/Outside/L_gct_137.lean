import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137

def f (x : ℝ) : ℝ :=
  200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

lemma f_continuous : Continuous f := by
  unfold f
  fun_prop

lemma root_of_pos_neg {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨x, hxI, hfx⟩ := intermediate_value_Icc' (le_of_lt hab) f_continuous.continuousOn hmem
  refine ⟨x, ?_, ?_, hfx⟩
  · refine lt_of_le_of_ne hxI.1 ?_
    intro h
    rw [h, hfx] at ha
    exact lt_irrefl 0 ha
  · refine lt_of_le_of_ne hxI.2 ?_
    intro h
    rw [← h, hfx] at hb
    exact lt_irrefl 0 hb

lemma root_of_neg_pos {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hxI, hfx⟩ := intermediate_value_Icc (le_of_lt hab) f_continuous.continuousOn hmem
  refine ⟨x, ?_, ?_, hfx⟩
  · refine lt_of_le_of_ne hxI.1 ?_
    intro h
    rw [h, hfx] at ha
    exact lt_irrefl 0 ha
  · refine lt_of_le_of_ne hxI.2 ?_
    intro h
    rw [← h, hfx] at hb
    exact lt_irrefl 0 hb

lemma f_0 : 0 < f 0 := by unfold f; norm_num
lemma f_half : f (1 / 2) < 0 := by unfold f; norm_num
lemma f_7_10 : 0 < f (7 / 10) := by unfold f; norm_num
lemma f_9_10 : f (9 / 10) < 0 := by unfold f; norm_num
lemma f_1 : 0 < f 1 := by unfold f; norm_num

end PEqualNP.Outside.L_gct_137

theorem PEqualNP.Outside.L_gct_137 :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  obtain ⟨x1, hx1a, hx1b, hf1⟩ :=
    PEqualNP.Outside.L_gct_137.root_of_pos_neg (by norm_num)
      PEqualNP.Outside.L_gct_137.f_0 PEqualNP.Outside.L_gct_137.f_half
  obtain ⟨x2, hx2a, hx2b, hf2⟩ :=
    PEqualNP.Outside.L_gct_137.root_of_neg_pos (by norm_num)
      PEqualNP.Outside.L_gct_137.f_half PEqualNP.Outside.L_gct_137.f_7_10
  obtain ⟨x3, hx3a, hx3b, hf3⟩ :=
    PEqualNP.Outside.L_gct_137.root_of_pos_neg (by norm_num)
      PEqualNP.Outside.L_gct_137.f_7_10 PEqualNP.Outside.L_gct_137.f_9_10
  obtain ⟨x4, hx4a, hx4b, hf4⟩ :=
    PEqualNP.Outside.L_gct_137.root_of_neg_pos (by norm_num)
      PEqualNP.Outside.L_gct_137.f_9_10 PEqualNP.Outside.L_gct_137.f_1
  refine ⟨{x1, x2, x3, x4}, ?_, ?_⟩
  · have h12 : x1 ≠ x2 := by linarith
    have h13 : x1 ≠ x3 := by linarith
    have h14 : x1 ≠ x4 := by linarith
    have h23 : x2 ≠ x3 := by linarith
    have h24 : x2 ≠ x4 := by linarith
    have h34 : x3 ≠ x4 := by linarith
    simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hx1a, by linarith, hf1⟩
    · exact ⟨by linarith, by linarith, hf2⟩
    · exact ⟨by linarith, by linarith, hf3⟩
    · exact ⟨by linarith, hx4b, hf4⟩
