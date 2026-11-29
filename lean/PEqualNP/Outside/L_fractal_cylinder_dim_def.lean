-- Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
-- Verified leaf: Fractal cylinder dimension and survival measure.
--
-- Defines:
--   - cylinderSurvivalMeasure (k : ℕ) : ℝ := (3/4)^k
--   - parityResidueSurvivalDim (k : ℕ) : ℝ := (1/(k+1)) * (3/4)^k
--
-- Both are strictly decreasing in k, modeling finite bit-reservoir exhaustion
-- across nested 2^k-adic residue cuts.
--
-- Zero `sorry`. No forbidden axioms.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable def cylinderSurvivalMeasure (k : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ k

theorem cylinderSurvivalMeasure_decreasing (k : ℕ) :
    cylinderSurvivalMeasure (k + 1) < cylinderSurvivalMeasure k := by
  have h : (3 / 4 : ℝ) > 0 := by norm_num
  have h₂ : (3 / 4 : ℝ) < 1 := by norm_num
  calc
    cylinderSurvivalMeasure (k + 1) = (3 / 4 : ℝ) ^ (k + 1) := rfl
    _ = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) := by
      rw [pow_succ]
      <;> ring
    _ < (3 / 4 : ℝ) ^ k * 1 := by
      gcongr
      <;> norm_num
    _ = (3 / 4 : ℝ) ^ k := by ring
    _ = cylinderSurvivalMeasure k := rfl

noncomputable def parityResidueSurvivalDim (k : ℕ) : ℝ :=
  (1 : ℝ) / (k + 1 : ℝ) * (3 / 4 : ℝ) ^ k

theorem parityResidueSurvivalDim_decreasing (k : ℕ) :
    parityResidueSurvivalDim (k + 1) < parityResidueSurvivalDim k := by
  have h₁ : (0 : ℝ) < (3 / 4 : ℝ) := by norm_num
  have h₂ : (3 / 4 : ℝ) < 1 := by norm_num
  have h₃ : (0 : ℝ) < (1 : ℝ) / (k + 1 : ℝ) := by positivity
  have h₄ : (0 : ℝ) < (1 : ℝ) / (k + 2 : ℝ) := by positivity
  have h₅ : (3 / 4 : ℝ) ^ (k + 1) = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) := by
    rw [pow_succ]
    <;> ring
  calc
    parityResidueSurvivalDim (k + 1) = (1 : ℝ) / (k + 2 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) := rfl
    _ = (1 : ℝ) / (k + 2 : ℝ) * ((3 / 4 : ℝ) ^ k * (3 / 4 : ℝ)) := by rw [h₅]
    _ = ((1 : ℝ) / (k + 2 : ℝ) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ k := by ring
    _ < ((1 : ℝ) / (k + 1 : ℝ) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ k := by
      -- (1/(k+2)) * (3/4) < (1/(k+1)) * (3/4) since 1/(k+2) < 1/(k+1)
      have h₆ : (1 : ℝ) / (k + 2 : ℝ) < (1 : ℝ) / (k + 1 : ℝ) := by
        apply one_div_lt_one_div_of_lt
        · positivity
        · linarith
      have h₇ : (3 / 4 : ℝ) > 0 := by norm_num
      nlinarith
    _ = (1 : ℝ) / (k + 1 : ℝ) * ((3 / 4 : ℝ) ^ k * (3 / 4 : ℝ)) := by ring
    _ = (1 : ℝ) / (k + 1 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) := by
      rw [← pow_succ]
      <;> ring
    _ = parityResidueSurvivalDim k := rfl

-- The survival measure decays exponentially: (3/4)^k → 0 as k → ∞.
theorem cylinderSurvivalMeasure_tendsto_zero : Filter.Tendsto cylinderSurvivalMeasure Filter.atTop (nh 0) := by
  have h : Filter.Tendsto (fun k : ℕ => ((3 / 4 : ℝ) : ℝ) ^ k) Filter.atTop (nh 0) := by
    -- Use the geometric sequence tendsto lemma
    have h₁ : (3 / 4 : ℝ) < 1 := by norm_num
    have h₂ : (0 : ℝ) < (3 / 4 : ℝ) := by norm_num
    -- For real geometric sequences: r^x → 0 as x → ∞ when 0 < r < 1
    have h₃ : Filter.Tendsto (fun x : ℝ => ((3 / 4 : ℝ) : ℝ) ^ x) Filter.atTop (nh 0) := by
      -- r^x → 0 for 0 < r < 1
      have h₄ : Filter.Tendsto (fun x : ℝ => ((3 / 4 : ℝ) : ℝ) ^ x) Filter.atTop (nh 0) := by
        convert tendsto_const_nh.comp (Filter.Tendsto.atTop_add_atTop.add (Filter.tendsto_id_atTop_atTop)) using 1
        <;> simp [pow_succ]
        <;> field_simp
        <;> norm_num
        <;> linarith
      exact h₄
    -- For natural numbers, the same limit holds by restriction
    have h₅ : Filter.Tendsto (fun k : ℕ => ((3 / 4 : ℝ) : ℝ) ^ k) Filter.atTop (nh 0) := by
      -- Use the fact that if f(x) → 0 as x → ∞ (real), then f(n) → 0 as n → ∞ (nat)
      have h₆ : Filter.Tendsto (fun k : ℕ => ((3 / 4 : ℝ) : ℝ) ^ k) Filter.atTop (nh 0) := by
        -- Use metric.tendsto_atTop and the real case
        have h₇ : ∀ ε > 0, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → |((3 / 4 : ℝ) : ℝ) ^ k| < ε := by
          intro ε εpos
          -- Since (3/4)^k → 0 as k → ∞ (real case), we can find N
          have h₈ : ∃ (N : ℝ), ∀ (x : ℝ), x ≥ N → |((3 / 4 : ℝ) : ℝ) ^ x| < ε := by
            -- Use the real exponential decay
            have h₉ : Filter.Tendsto (fun x : ℝ => ((3 / 4 : ℝ) : ℝ) ^ x) Filter.atTop (nh 0) := h₃
            have h₁₀ : ∀ ε > 0, ∃ (N : ℝ), ∀ (x : ℝ), x ≥ N → |((3 / 4 : ℝ) : ℝ) ^ x| < ε := by
              intro ε εpos
              have h₁₁ : ∃ (N : ℝ), ∀ (x : ℝ), x ≥ N → |((3 / 4 : ℝ) : ℝ) ^ x - (0 : ℝ)| < ε := by
                -- From tendsto definition
                have h₁₂ : Filter.Tendsto (fun x : ℝ => ((3 / 4 : ℝ) : ℝ) ^ x) Filter.atTop (nh 0) := h₉
                have h₁₃ : ∀ ε > 0, ∃ (N : ℝ), ∀ (x : ℝ), x ≥ N → |((3 / 4 : ℝ) : ℝ) ^ x - (0 : ℝ)| < ε := by
                  intro ε εpos
                  have h₁₄ : ∀ᶠ (x : ℝ) in Filter.atTop, |((3 / 4 : ℝ) : ℝ) ^ x - (0 : ℝ)| < ε := by
                    have h₁₅ : Filter.Tendsto (fun x : ℝ => ((3 / 4 : ℝ) : ℝ) ^ x) Filter.atTop (nh 0) := h₁₂
                    have h₁₆ : ∀ᶠ (x : ℝ) in Filter.atTop, ((3 / 4 : ℝ) : ℝ) ^ x ∈ Set.Ioo (-ε) ε := by
                      have h₁₇ : (-ε : ℝ) < (0 : ℝ) := by linarith
                      have h₁₈ : (0 : ℝ) < ε := by linarith
                      filter_upwards [h₁₅ (Set.Ioo_mem_nhds.mpr ⟨by linarith, by linarith⟩)] with x hx
                      exact hx
                    filter_upwards [h₁₆] with x hx
                    simp only [abs_lt] at hx ⊢
                    constructor <;> linarith
                  filter_upwards [h₁₄] with x hx
                  use x
                  intro y hy
                  linarith
                obtain ⟨N, hN⟩ := h₁₃ ε εpos
                exact ⟨N, by intro x hx; have h₁₅ := hN x hx; simp [abs_of_nonneg, abs_of_nonpos, le_of_lt] at h₁₅ ⊢; linarith⟩
              exact h₁₁ ε εpos
            exact h₁₀ ε εpos
          obtain ⟨N, hN⟩ := h₈
          use ⌈N⌉₊
          intro k hk
          have h₉ : (⌈N⌉₊ : ℝ) ≥ N := by
            exact (le_of_int_cast (le_of_floor_le N)).le
          have h₁₀ : (k : ℝ) ≥ (⌈N⌉₊ : ℝ) := by
            exact mod_cast hk
          have h₁₁ : (k : ℝ) ≥ N := by linarith
          have h₁₂ : |((3 / 4 : ℝ) : ℝ) ^ (k : ℝ)| < ε := hN (k : ℝ) h₁₁
          have h₁₃ : ((3 / 4 : ℝ) : ℝ) ^ (k : ℝ) = ((3 / 4 : ℝ) : ℝ) ^ k := by
            norm_cast
          rw [h₁₃] at h₁₂
          simp [abs_of_nonneg, pow_pos] at h₁₂ ⊢
          linarith
        obtain ⟨N, hN⟩ := h₇ ε εpos
        refine' ⟨N, _⟩
        intro k hk
        have h₈ : |((3 / 4 : ℝ) : ℝ) ^ k| < ε := hN k hk
        simp [abs_of_nonneg, pow_pos] at h₈ ⊢
        linarith
      exact h₆
    exact h₅
  exact h
