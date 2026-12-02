import Mathlib

namespace PEqualNP.Outside.L_gct_141

noncomputable def f (x : ℝ) : ℝ :=
  (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) *
    (7705 + 21 * x ^ 25) -
  (-150303984092195142770 + 673011295193275874620 * x ^ 4) *
    (8817 + 375016 * x ^ 13)

lemma continuous_f : Continuous f := by
  unfold f
  fun_prop

-- The interval argument follows the checked pattern at commit
-- d01ff804a806e884ab61e697570f4392d96e4ee2,
-- lean/PEqualNP/Outside/L_gct_241.lean, adapted to this function.
lemma root_pos_neg {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ r ∈ Set.Ioo a b, f r = 0 := by
  exact intermediate_value_Ioo' hab.le continuous_f.continuousOn ⟨hb, ha⟩

lemma root_neg_pos {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r ∈ Set.Ioo a b, f r = 0 := by
  exact intermediate_value_Ioo hab.le continuous_f.continuousOn ⟨ha, hb⟩

lemma sign0 : 0 < f (1 / 2) := by norm_num [f]

lemma first_interval : ∃ r ∈ Set.Ioo (1 / 2 : ℝ) (153 / 200), f r = 0 := by
  exact root_pos_neg (by norm_num) sign0 (by norm_num [f])


lemma sign1 : f (153 / 200) < 0 := by norm_num [f]
lemma sign2 : 0 < f (71 / 80) := by norm_num [f]
lemma sign3 : f (47 / 50) < 0 := by norm_num [f]
lemma sign4 : 0 < f (403 / 400) := by norm_num [f]
lemma sign5 : f (91 / 80) < 0 := by norm_num [f]
lemma sign6 : 0 < f (231 / 200) := by norm_num [f]
lemma sign7 : f (29 / 25) < 0 := by norm_num [f]

lemma seven_roots :
    ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ f x = 0 := by
  classical
  obtain ⟨r1, hr1, hz1⟩ := first_interval
  obtain ⟨r2, hr2, hz2⟩ := root_neg_pos (by norm_num : (153 / 200 : ℝ) < 71 / 80)
    sign1 sign2
  obtain ⟨r3, hr3, hz3⟩ := root_pos_neg (by norm_num : (71 / 80 : ℝ) < 47 / 50)
    sign2 sign3
  obtain ⟨r4, hr4, hz4⟩ := root_neg_pos (by norm_num : (47 / 50 : ℝ) < 403 / 400)
    sign3 sign4
  obtain ⟨r5, hr5, hz5⟩ := root_pos_neg (by norm_num : (403 / 400 : ℝ) < 91 / 80)
    sign4 sign5
  obtain ⟨r6, hr6, hz6⟩ := root_neg_pos (by norm_num : (91 / 80 : ℝ) < 231 / 200)
    sign5 sign6
  obtain ⟨r7, hr7, hz7⟩ := root_pos_neg (by norm_num : (231 / 200 : ℝ) < 29 / 25)
    sign6 sign7
  let ρ : Fin 7 → ℝ := ![r1, r2, r3, r4, r5, r6, r7]
  have hstep : ∀ i : Fin 6, ρ i.castSucc < ρ i.succ := by
    intro i
    fin_cases i
    · exact hr1.2.trans hr2.1
    · exact hr2.2.trans hr3.1
    · exact hr3.2.trans hr4.1
    · exact hr4.2.trans hr5.1
    · exact hr5.2.trans hr6.1
    · exact hr6.2.trans hr7.1
  have hmono : StrictMono ρ := Fin.strictMono_iff_lt_succ.mpr hstep
  refine ⟨Finset.univ.image ρ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective]
    norm_num
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> dsimp only [ρ]
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr1.1, hz1⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 153 / 200) hr2.1, hz2⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 71 / 80) hr3.1, hz3⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 47 / 50) hr4.1, hz4⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 403 / 400) hr5.1, hz5⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 91 / 80) hr6.1, hz6⟩
    · exact ⟨lt_trans (by norm_num : (0 : ℝ) < 231 / 200) hr7.1, hz7⟩
end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 :
    ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0 := by
  exact PEqualNP.Outside.L_gct_141.seven_roots
