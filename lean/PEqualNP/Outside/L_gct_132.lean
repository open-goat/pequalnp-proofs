import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_132

open Polynomial

noncomputable def u : Polynomial ℤ :=
  (360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ)

noncomputable def v : Polynomial ℤ :=
  (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4 : Polynomial ℤ)

noncomputable def prod6 : Polynomial ℤ :=
  ∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))

noncomputable def Q : Polynomial ℤ :=
  (-Polynomial.X ^ 2 + 99 * Polynomial.X + 180 : Polynomial ℤ)

lemma prod6_explicit : prod6 = Polynomial.X ^ 6 - 21 * Polynomial.X ^ 5 + 175 * Polynomial.X ^ 4 - 735 * Polynomial.X ^ 3 + 1624 * Polynomial.X ^ 2 - 1764 * Polynomial.X + 720 := by
  dsimp [prod6]
  norm_num [Finset.prod_range_succ]
  ring

set_option maxHeartbeats 0 in
lemma factor : u ^ 2 - v ^ 2 = prod6 * Q := by
  rw [prod6_explicit]
  dsimp [u, v, Q]
  ring

lemma nonzero : u ^ 2 - v ^ 2 ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) h
  dsimp [u, v] at h0
  norm_num at h0

end PEqualNP.Outside.L_gct_132

theorem PEqualNP.Outside.L_gct_132 : (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0 := by
  change PEqualNP.Outside.L_gct_132.prod6 ∣ PEqualNP.Outside.L_gct_132.u ^ 2 - PEqualNP.Outside.L_gct_132.v ^ 2 ∧ PEqualNP.Outside.L_gct_132.u ^ 2 - PEqualNP.Outside.L_gct_132.v ^ 2 ≠ 0
  exact ⟨⟨PEqualNP.Outside.L_gct_132.Q, PEqualNP.Outside.L_gct_132.factor⟩, PEqualNP.Outside.L_gct_132.nonzero⟩
