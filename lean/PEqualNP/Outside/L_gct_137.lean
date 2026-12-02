import Mathlib

namespace PEqualNP.Outside.L_gct_137

def f (x : ℝ) : ℝ := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

lemma roots : ∃ a b c d : ℝ,
    (0 < a ∧ a < 1 / 2 ∧ f a = 0) ∧
    (1 / 2 < b ∧ b < 7 / 10 ∧ f b = 0) ∧
    (7 / 10 < c ∧ c < 9 / 10 ∧ f c = 0) ∧
    (9 / 10 < d ∧ d < 1 ∧ f d = 0) := by
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : 0 < f 0 := by norm_num [f]
  have h1 : f (1 / 2) < 0 := by norm_num [f]
  have h2 : 0 < f (7 / 10) := by norm_num [f]
  have h3 : f (9 / 10) < 0 := by norm_num [f]
  have h4 : 0 < f 1 := by norm_num [f]
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hf.continuousOn (show 0 ∈ Set.Ioo (f (1 / 2)) (f 0) from ⟨h1, h0⟩)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10)
    hf.continuousOn (show 0 ∈ Set.Ioo (f (1 / 2)) (f (7 / 10)) from ⟨h1, h2⟩)
  obtain ⟨c, hc, ec⟩ := intermediate_value_Ioo' (by norm_num : (7 / 10 : ℝ) ≤ 9 / 10)
    hf.continuousOn (show 0 ∈ Set.Ioo (f (9 / 10)) (f (7 / 10)) from ⟨h3, h2⟩)
  obtain ⟨d, hd, ed⟩ := intermediate_value_Ioo (by norm_num : (9 / 10 : ℝ) ≤ 1)
    hf.continuousOn (show 0 ∈ Set.Ioo (f (9 / 10)) (f 1) from ⟨h3, h4⟩)
  exact ⟨a, b, c, d, ⟨ha.1, ha.2, ea⟩, ⟨hb.1, hb.2, eb⟩,
    ⟨hc.1, hc.2, ec⟩, ⟨hd.1, hd.2, ed⟩⟩

end PEqualNP.Outside.L_gct_137

theorem PEqualNP.Outside.L_gct_137 :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧
      200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  classical
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ := PEqualNP.Outside.L_gct_137.roots
  have hab : a ≠ b := by linarith [ha.2.1, hb.1]
  have hac : a ≠ c := by linarith [ha.2.1, hc.1]
  have had : a ≠ d := by linarith [ha.2.1, hd.1]
  have hbc : b ≠ c := by linarith [hb.2.1, hc.1]
  have hbd : b ≠ d := by linarith [hb.2.1, hd.1]
  have hcd : c ≠ d := by linarith [hc.2.1, hd.1]
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · simp [hab, hac, had, hbc, hbd, hcd]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha.1, by linarith [ha.2.1], ha.2.2⟩
    · exact ⟨by linarith [hb.1], by linarith [hb.2.1], hb.2.2⟩
    · exact ⟨by linarith [hc.1], by linarith [hc.2.1], hc.2.2⟩
    · exact ⟨by linarith [hd.1], hd.2.1, hd.2.2⟩
