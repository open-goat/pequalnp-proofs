import Mathlib

theorem PEqualNP.Outside.L_cut_mode_exhaustion : () := by
  cases m with
  | decidableCollapsible => exact Or.inl rfl
  | undecidableModelSensitive => exact Or.inr (Or.inl rfl)
  | dualInternalExternal => exact Or.inr (Or.inr rfl)
