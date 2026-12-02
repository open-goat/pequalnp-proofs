import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside

/-- `(X - 1) ^ 16` times this is the displayed difference `A ^ 2 - B ^ 2`. -/
private noncomputable def qq : Polynomial ℤ :=
  3249 + 51984 * Polynomial.X + 367880 * Polynomial.X ^ 2 + 1670896 * Polynomial.X ^ 3 + 5646720 * Polynomial.X ^ 4 + 15329584 * Polynomial.X ^ 5 + 34985690 * Polynomial.X ^ 6 + 69133968 * Polynomial.X ^ 7 + 120770346 * Polynomial.X ^ 8 + 189412368 * Polynomial.X ^ 9 + 269857152 * Polynomial.X ^ 10 + 352364880 * Polynomial.X ^ 11 + 424439765 * Polynomial.X ^ 12 + 473750560 * Polynomial.X ^ 13 + 491286876 * Polynomial.X ^ 14 + 473750560 * Polynomial.X ^ 15 + 424439765 * Polynomial.X ^ 16 + 352364880 * Polynomial.X ^ 17 + 269857152 * Polynomial.X ^ 18 + 189412368 * Polynomial.X ^ 19 + 120770346 * Polynomial.X ^ 20 + 69133968 * Polynomial.X ^ 21 + 34985690 * Polynomial.X ^ 22 + 15329584 * Polynomial.X ^ 23 + 5646720 * Polynomial.X ^ 24 + 1670896 * Polynomial.X ^ 25 + 367880 * Polynomial.X ^ 26 + 51984 * Polynomial.X ^ 27 + 3249 * Polynomial.X ^ 28

theorem L_gct_147 :
    (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣
        (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 -
        (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧
      ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣
        (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 -
        (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 := by
  have hA : (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) = (-57 + 912 * Polynomial.X ^ 5 - 969 * Polynomial.X ^ 6 + 969 * Polynomial.X ^ 16 - 912 * Polynomial.X ^ 17 + 57 * Polynomial.X ^ 22 : Polynomial ℤ) := by norm_num
  have hB : (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) = (272 * Polynomial.X - 374 * Polynomial.X ^ 2 + 646 * Polynomial.X ^ 10 - 646 * Polynomial.X ^ 12 + 374 * Polynomial.X ^ 20 - 272 * Polynomial.X ^ 21 : Polynomial ℤ) := by norm_num
  have hQ : (-57 + 912 * Polynomial.X ^ 5 - 969 * Polynomial.X ^ 6 + 969 * Polynomial.X ^ 16 - 912 * Polynomial.X ^ 17 + 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (272 * Polynomial.X - 374 * Polynomial.X ^ 2 + 646 * Polynomial.X ^ 10 - 646 * Polynomial.X ^ 12 + 374 * Polynomial.X ^ 20 - 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2
      = (Polynomial.X - 1) ^ 16 * qq := by
    unfold qq; ring
  have h1 : qq.eval 1 = 4406856960 := by unfold qq; norm_num
  constructor
  · rw [hA, hB, hQ]; exact dvd_mul_right _ _
  · intro h
    rw [hA, hB, hQ] at h
    obtain ⟨R, hR⟩ := h
    have h17 : (Polynomial.X - 1 : Polynomial ℤ) ^ 17 = (Polynomial.X - 1) ^ 16 * (Polynomial.X - 1) := by ring
    rw [h17] at hR
    have hne : (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ≠ 0 := by
      apply pow_ne_zero
      simpa using (Polynomial.X_sub_C_ne_zero (1 : ℤ))
    have hQeq : qq = (Polynomial.X - 1) * R := by
      refine mul_left_cancel₀ hne ?_
      rw [hR]; ring
    have h0 : qq.eval 1 = 0 := by
      rw [hQeq, Polynomial.eval_mul]
      simp
    omega

end PEqualNP.Outside
