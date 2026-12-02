import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_147_aux

noncomputable def u : Polynomial ℤ :=
  -Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 +
    Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22

noncomputable def v : Polynomial ℤ :=
  Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 +
    Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 +
    Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21

noncomputable def q : Polynomial ℤ :=
  Polynomial.C 3249 +
    Polynomial.C 51984 * Polynomial.X +
    Polynomial.C 367880 * Polynomial.X ^ 2 +
    Polynomial.C 1670896 * Polynomial.X ^ 3 +
    Polynomial.C 5646720 * Polynomial.X ^ 4 +
    Polynomial.C 15329584 * Polynomial.X ^ 5 +
    Polynomial.C 34985690 * Polynomial.X ^ 6 +
    Polynomial.C 69133968 * Polynomial.X ^ 7 +
    Polynomial.C 120770346 * Polynomial.X ^ 8 +
    Polynomial.C 189412368 * Polynomial.X ^ 9 +
    Polynomial.C 269857152 * Polynomial.X ^ 10 +
    Polynomial.C 352364880 * Polynomial.X ^ 11 +
    Polynomial.C 424439765 * Polynomial.X ^ 12 +
    Polynomial.C 473750560 * Polynomial.X ^ 13 +
    Polynomial.C 491286876 * Polynomial.X ^ 14 +
    Polynomial.C 473750560 * Polynomial.X ^ 15 +
    Polynomial.C 424439765 * Polynomial.X ^ 16 +
    Polynomial.C 352364880 * Polynomial.X ^ 17 +
    Polynomial.C 269857152 * Polynomial.X ^ 18 +
    Polynomial.C 189412368 * Polynomial.X ^ 19 +
    Polynomial.C 120770346 * Polynomial.X ^ 20 +
    Polynomial.C 69133968 * Polynomial.X ^ 21 +
    Polynomial.C 34985690 * Polynomial.X ^ 22 +
    Polynomial.C 15329584 * Polynomial.X ^ 23 +
    Polynomial.C 5646720 * Polynomial.X ^ 24 +
    Polynomial.C 1670896 * Polynomial.X ^ 25 +
    Polynomial.C 367880 * Polynomial.X ^ 26 +
    Polynomial.C 51984 * Polynomial.X ^ 27 +
    Polynomial.C 3249 * Polynomial.X ^ 28

set_option maxRecDepth 8000 in
theorem hq : u ^ 2 - v ^ 2 = (Polynomial.X - 1 : Polynomial ℤ) ^ 16 * q := by
  refine Polynomial.funext fun x => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, u, v, q]
  ring

set_option maxRecDepth 8000 in
theorem hq1 : Polynomial.eval 1 q = 4406856960 := by
  simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, one_pow, mul_one]
  norm_num

end PEqualNP.Outside.L_gct_147_aux

open PEqualNP.Outside.L_gct_147_aux in
theorem PEqualNP.Outside.L_gct_147 : ((Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2) := by
  refine ⟨⟨q, hq⟩, ?_⟩
  intro h
  obtain ⟨s, hs⟩ := h
  have hx1 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h0
  have hnz : (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ≠ 0 := pow_ne_zero 16 hx1
  have hs' : u ^ 2 - v ^ 2 = (Polynomial.X - 1 : Polynomial ℤ) ^ 17 * s := hs
  have key : q = (Polynomial.X - 1 : Polynomial ℤ) * s :=
    mul_right_cancel₀ hnz (by rw [mul_comm, ← hq, hs', pow_succ]; ac_rfl)
  have h0 : Polynomial.eval 1 q = 0 := by
    rw [key, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
      zero_mul]
  rw [hq1] at h0
  exact (by norm_num : (4406856960 : ℤ) ≠ 0) h0
