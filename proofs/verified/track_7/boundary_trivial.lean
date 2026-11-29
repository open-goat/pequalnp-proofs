-- Track 7: Trivial boundary element property.
-- Zero `sorry`. No forbidden axioms.

import Mathlib

structure BoundaryElement where
  val : ℕ
  is_boundary : Bool

def boundary_zero : BoundaryElement :=
  { val := 0, is_boundary := true }

-- Boundary zero element has val 0.
theorem boundary_zero_val : boundary_zero.val = 0 := by rfl
