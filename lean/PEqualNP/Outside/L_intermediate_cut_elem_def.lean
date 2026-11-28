import Mathlib

theorem PEqualNP.Outside.L_intermediate_cut_elem_def : () := by
  rfl

-- Finite elements have rank equal to their natural number (as ordinal).
theorem icut_finite_rank (n : ℕ) : (icut_finite n).rank = (n : Ordinal) := by rfl

-- Omega element has rank ω.
theorem icut_omega_rank : icut_omega.rank = Ordinal.omega0 := by rfl

-- The cut order on 𝓘_cut: H₁ ≺ H₂ iff H₁.rank < H₂.rank.
def icut_lt (a b : IntermediateCutElem) : Prop := a.rank < b.rank
