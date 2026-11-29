-- Track 6: Every CutCardinalityMode is one of three constructors.
-- Zero `sorry`. No forbidden axioms.

import Mathlib
open Ordinal

inductive CutCardinalityMode where
  | decidableCollapsible
  | undecidableModelSensitive
  | dualInternalExternal

-- Case analysis covers all three constructors.
theorem cut_mode_exhaustive (m : CutCardinalityMode) :
    m = CutCardinalityMode.decidableCollapsible ∨
    m = CutCardinalityMode.undecidableModelSensitive ∨
    m = CutCardinalityMode.dualInternalExternal := by
  cases m with
  | decidableCollapsible => exact Or.inl rfl
  | undecidableModelSensitive => exact Or.inr (Or.inl rfl)
  | dualInternalExternal => exact Or.inr (Or.inr rfl)
