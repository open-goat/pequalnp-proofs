import Mathlib

theorem PEqualNP.Outside.L_gct_137 :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  classical
  let f (x : ℝ) := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have h0 : 0 < f 0 := by norm_num [f]
  have h1 : f (1 / 2) < 0 := by norm_num [f]
  have h2 : 0 < f (7 / 10) := by norm_num [f]
  have h3 : f (9 / 10) < 0 := by norm_num [f]
  have h4 : 0 < f 1 := by norm_num [f]
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (1 / 2)) (f 0) from ⟨h1, h0⟩)
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo (show (1 / 2 : ℝ) ≤ 7 / 10 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (1 / 2)) (f (7 / 10)) from ⟨h1, h2⟩)
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo' (show (7 / 10 : ℝ) ≤ 9 / 10 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (9 / 10)) (f (7 / 10)) from ⟨h3, h2⟩)
  obtain ⟨d, hd, hfd⟩ := intermediate_value_Ioo (show (9 / 10 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (9 / 10)) (f 1) from ⟨h3, h4⟩)
  have hab : a < b := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans hc.1
  have hcd : c < d := hc.2.trans hd.1
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · have card_eq : ({a, b, c, d} : Finset ℝ).card = 4 := by
      simp [Finset.card_insert_of_notMem, ne_of_lt hab, ne_of_lt hbc, ne_of_lt hcd,
        ne_of_lt (hab.trans hbc), ne_of_lt (hbc.trans hcd), ne_of_lt (hab.trans (hbc.trans hcd))]
    exact card_eq.ge
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha.1, (hab.trans (hbc.trans hcd)).trans hd.2, hfa⟩
    · exact ⟨ha.1.trans hab, (hbc.trans hcd).trans hd.2, hfb⟩
    · exact ⟨ha.1.trans (hab.trans hbc), hcd.trans hd.2, hfc⟩
    · exact ⟨ha.1.trans (hab.trans (hbc.trans hcd)), hd.2, hfd⟩
