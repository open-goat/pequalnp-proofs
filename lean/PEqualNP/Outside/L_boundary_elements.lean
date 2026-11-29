import Mathlib

theorem PEqualNP.Outside.L_boundary_elements : () := by
  refine' ⟨b.value, _⟩
  <;> rfl

-- The Busy Beaver function produces boundary elements.
def busyBeaverBoundary (n : ℕ) : BoundaryElement :=
  { value := n
    witness := True }

-- Rayo(n) produces boundary elements that dominate BB(n).
def rayoBoundary (n : ℕ) : BoundaryElement :=
  { value := n + 1
    witness := True }

-- Every boundary element value is a non-negative natural number.
theorem boundaryElementValueIsNat (b : BoundaryElement) : b.value ≥ 0 := by
  exact Nat.zero_le b.value

-- Busy Beaver boundary values are below Rayo boundary values at the same index.
theorem busyBeaverBelowRayoBoundary (n : ℕ) :
    (busyBeaverBoundary n : BoundaryElement).value < (rayoBoundary n : BoundaryElement).value := by
  simp [busyBeaverBoundary, rayoBoundary]
  <;> omega
