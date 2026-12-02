import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141_aux

noncomputable def f (x : ℝ) : ℝ :=
  (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) -
    (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)

lemma f_cont : Continuous f := by unfold f; fun_prop

lemma root_between (a b : ℝ) (hab : a ≤ b) (h : (0 < f a ∧ f b < 0) ∨ (f a < 0 ∧ 0 < f b)) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
      intermediate_value_Icc' hab f_cont.continuousOn ⟨h2.le, h1.le⟩
    refine ⟨r, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_, hr⟩ <;> rintro rfl <;> linarith
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
      intermediate_value_Icc hab f_cont.continuousOn ⟨h1.le, h2.le⟩
    refine ⟨r, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_, hr⟩ <;> rintro rfl <;> linarith

end PEqualNP.Outside.L_gct_141_aux

open PEqualNP.Outside.L_gct_141_aux in
theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  have v0 : 0 < f (3 / 4) := by norm_num [f]
  have v1 : f (153 / 200) < 0 := by norm_num [f]
  have v2 : 0 < f (71 / 80) := by norm_num [f]
  have v3 : f (47 / 50) < 0 := by norm_num [f]
  have v4 : 0 < f (403 / 400) := by norm_num [f]
  have v5 : f (91 / 80) < 0 := by norm_num [f]
  have v6 : 0 < f (231 / 200) := by norm_num [f]
  have v7 : f (29 / 25) < 0 := by norm_num [f]
  obtain ⟨r1, a1, b1, h1⟩ := root_between (3 / 4) (153 / 200) (by norm_num) (Or.inl ⟨v0, v1⟩)
  obtain ⟨r2, a2, b2, h2⟩ := root_between (153 / 200) (71 / 80) (by norm_num) (Or.inr ⟨v1, v2⟩)
  obtain ⟨r3, a3, b3, h3⟩ := root_between (71 / 80) (47 / 50) (by norm_num) (Or.inl ⟨v2, v3⟩)
  obtain ⟨r4, a4, b4, h4⟩ := root_between (47 / 50) (403 / 400) (by norm_num) (Or.inr ⟨v3, v4⟩)
  obtain ⟨r5, a5, b5, h5⟩ := root_between (403 / 400) (91 / 80) (by norm_num) (Or.inl ⟨v4, v5⟩)
  obtain ⟨r6, a6, b6, h6⟩ := root_between (91 / 80) (231 / 200) (by norm_num) (Or.inr ⟨v5, v6⟩)
  obtain ⟨r7, a7, b7, h7⟩ := root_between (231 / 200) (29 / 25) (by norm_num) (Or.inl ⟨v6, v7⟩)
  let g : Fin 7 → ℝ := ![r1, r2, r3, r4, r5, r6, r7]
  have hg : StrictMono g := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [g] <;> linarith
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg.injective]; simp
  · have pos : ∀ i, 0 < g i ∧ f (g i) = 0 := by
      intro i
      fin_cases i
      · exact ⟨by show 0 < r1; linarith, h1⟩
      · exact ⟨by show 0 < r2; linarith, h2⟩
      · exact ⟨by show 0 < r3; linarith, h3⟩
      · exact ⟨by show 0 < r4; linarith, h4⟩
      · exact ⟨by show 0 < r5; linarith, h5⟩
      · exact ⟨by show 0 < r6; linarith, h6⟩
      · exact ⟨by show 0 < r7; linarith, h7⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact pos i
