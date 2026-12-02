import Mathlib
import PEqualNP.Defs

open scoped BigOperators

theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) := by
  classical
  let f : ℝ → ℝ := fun x => 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h0 : 0 < f 0 := by norm_num [f]
  have h1 : f (1/2) < 0 := by norm_num [f]
  have h2 : 0 < f (7/10) := by norm_num [f]
  have h3 : f (9/10) < 0 := by norm_num [f]
  have h4 : 0 < f 1 := by norm_num [f]
  obtain ⟨x0, ⟨hl0, hu0⟩, hr0⟩ := intermediate_value_Ioo' (a := 0) (b := (1/2)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h1, h0⟩)
  obtain ⟨x1, ⟨hl1, hu1⟩, hr1⟩ := intermediate_value_Ioo (a := (1/2)) (b := (7/10)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h1, h2⟩)
  obtain ⟨x2, ⟨hl2, hu2⟩, hr2⟩ := intermediate_value_Ioo' (a := (7/10)) (b := (9/10)) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h3, h2⟩)
  obtain ⟨x3, ⟨hl3, hu3⟩, hr3⟩ := intermediate_value_Ioo (a := (9/10)) (b := 1) (by norm_num) hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h3, h4⟩)
  have d01 : x0 ≠ x1 := by intro h; linarith
  have d02 : x0 ≠ x2 := by intro h; linarith
  have d03 : x0 ≠ x3 := by intro h; linarith
  have d12 : x1 ≠ x2 := by intro h; linarith
  have d13 : x1 ≠ x3 := by intro h; linarith
  have d23 : x2 ≠ x3 := by intro h; linarith
  refine ⟨{x0, x1, x2, x3}, ?_, ?_⟩
  · simp [d01, d02, d03, d12, d13, d23]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by linarith, by linarith, hr0⟩
    · exact ⟨by linarith, by linarith, hr1⟩
    · exact ⟨by linarith, by linarith, hr2⟩
    · exact ⟨by linarith, by linarith, hr3⟩
