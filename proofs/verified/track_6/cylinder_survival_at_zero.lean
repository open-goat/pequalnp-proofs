-- Track 6: Cylinder survival measure at depth 0.
-- Corollary of cylinderSurvivalMeasure_decreasing.
-- Zero `sorry`. No forbidden axioms.

import Mathlib

noncomputable def cylinderSurvivalMeasure (k : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ k

-- Cylinder survival measure at depth 0 is 1.
theorem cylinderSurvivalMeasure_at_zero : cylinderSurvivalMeasure 0 = 1 := by
  norm_num [cylinderSurvivalMeasure]
