import Mathlib

theorem PEqualNP.Outside.L_fractal_cylinder_dim_def : () := by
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
