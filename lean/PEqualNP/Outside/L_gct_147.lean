import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_147

noncomputable def a : Polynomial ℤ :=
  -C 57 + C 912 * X ^ 5 - C 969 * X ^ 6 + C 969 * X ^ 16 - C 912 * X ^ 17 + C 57 * X ^ 22

noncomputable def b : Polynomial ℤ :=
  C 272 * X - C 374 * X ^ 2 + C 646 * X ^ 10 - C 646 * X ^ 12 + C 374 * X ^ 20 - C 272 * X ^ 21

noncomputable def q : Polynomial ℤ :=
  3249 + 51984 * X + 367880 * X ^ 2 + 1670896 * X ^ 3 + 5646720 * X ^ 4 +
  15329584 * X ^ 5 + 34985690 * X ^ 6 + 69133968 * X ^ 7 + 120770346 * X ^ 8 +
  189412368 * X ^ 9 + 269857152 * X ^ 10 + 352364880 * X ^ 11 +
  424439765 * X ^ 12 + 473750560 * X ^ 13 + 491286876 * X ^ 14 +
  473750560 * X ^ 15 + 424439765 * X ^ 16 + 352364880 * X ^ 17 +
  269857152 * X ^ 18 + 189412368 * X ^ 19 + 120770346 * X ^ 20 +
  69133968 * X ^ 21 + 34985690 * X ^ 22 + 15329584 * X ^ 23 +
  5646720 * X ^ 24 + 1670896 * X ^ 25 + 367880 * X ^ 26 + 51984 * X ^ 27 +
  3249 * X ^ 28

set_option maxHeartbeats 800000 in
lemma factorization : a ^ 2 - b ^ 2 = (X - 1) ^ 16 * q := by
  dsimp [a, b, q]
  simp only [map_ofNat]
  ring

lemma exact_order : (X - 1 : Polynomial ℤ) ^ 16 ∣ a ^ 2 - b ^ 2 ∧
    ¬ (X - 1 : Polynomial ℤ) ^ 17 ∣ a ^ 2 - b ^ 2 := by
  constructor
  · exact ⟨q, factorization⟩
  · rintro ⟨r, hr⟩
    have hx : (X - 1 : Polynomial ℤ) ≠ 0 := by
      intro h
      have hc := congrArg (Polynomial.eval (0 : ℤ)) h
      norm_num at hc
    have heq : (X - 1 : Polynomial ℤ) ^ 16 * q =
        (X - 1 : Polynomial ℤ) ^ 16 * ((X - 1) * r) := by
      rw [← factorization, hr]
      ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero 16 hx) heq
    have hv := congrArg (Polynomial.eval (1 : ℤ)) hcancel
    norm_num [q] at hv

end PEqualNP.Outside.L_gct_147

theorem PEqualNP.Outside.L_gct_147 :
    (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 := by
  exact PEqualNP.Outside.L_gct_147.exact_order
