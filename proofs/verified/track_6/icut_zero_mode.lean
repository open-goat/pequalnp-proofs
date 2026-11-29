-- Track 6: Zero element mode property.
-- Zero `sorry`. No forbidden axioms.

import Mathlib
open Ordinal

inductive CutCardinalityMode where
  | decidableCollapsible
  | undecidableModelSensitive
  | dualInternalExternal

structure IntermediateCutElem where
  rank : Ordinal
  mode : CutCardinalityMode
  dimH : Rat

def icut_zero : IntermediateCutElem :=
  { rank := 0, mode := CutCardinalityMode.decidableCollapsible, dimH := 0 }

-- The zero element has decidableCollapsible mode.
theorem icut_zero_mode : icut_zero.mode = CutCardinalityMode.decidableCollapsible := by
  rfl
