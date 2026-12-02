import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_147

noncomputable def u : Polynomial ℤ :=
  -Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 -
    Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 -
    Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22

noncomputable def v : Polynomial ℤ :=
  Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 +
    Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 +
    Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21

noncomputable def y : Polynomial ℤ := Polynomial.X - 1

noncomputable def aTail : Polynomial ℤ :=
  Polynomial.C 1449624 + Polynomial.C 6139584 * y +
    Polynomial.C 17054400 * y ^ 2 +
    Polynomial.C 34535160 * y ^ 3 +
    Polynomial.C 53763996 * y ^ 4 +
    Polynomial.C 66284768 * y ^ 5 +
    Polynomial.C 65815772 * y ^ 6 +
    Polynomial.C 53081820 * y ^ 7 +
    Polynomial.C 34854930 * y ^ 8 +
    Polynomial.C 18573792 * y ^ 9 +
    Polynomial.C 7961304 * y ^ 10 +
    Polynomial.C 2701686 * y ^ 11 +
    Polynomial.C 707655 * y ^ 12 +
    Polynomial.C 137420 * y ^ 13 +
    Polynomial.C 18505 * y ^ 14 +
    Polynomial.C 1526 * y ^ 15 +
    Polynomial.C 57 * y ^ 16

noncomputable def a : Polynomial ℤ := Polynomial.C 170544 + y * aTail

noncomputable def bTail : Polynomial ℤ :=
  Polynomial.C 142120 + Polynomial.C 368220 * y +
    Polynomial.C 591090 * y ^ 2 +
    Polynomial.C 651168 * y ^ 3 +
    Polynomial.C 515508 * y ^ 4 +
    Polynomial.C 298566 * y ^ 5 +
    Polynomial.C 126255 * y ^ 6 +
    Polynomial.C 38140 * y ^ 7 +
    Polynomial.C 7829 * y ^ 8 +
    Polynomial.C 982 * y ^ 9 +
    Polynomial.C 57 * y ^ 10

noncomputable def b : Polynomial ℤ := Polynomial.C 25840 + y * bTail

noncomputable def quotient : Polynomial ℤ := a * b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma diff_factor : u - v = y ^ 5 * a := by
  dsimp [u, v, y, a, aTail]
  ring_nf
  norm_num
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sum_factor : u + v = y ^ 11 * b := by
  dsimp [u, v, y, b, bTail]
  ring_nf
  norm_num
  ring

lemma factor : u ^ 2 - v ^ 2 = y ^ 16 * quotient := by
  change u ^ 2 - v ^ 2 = y ^ 16 * (a * b)
  calc
    u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    _ = (y ^ 5 * a) * (y ^ 11 * b) := by rw [diff_factor, sum_factor]
    _ = y ^ 16 * (a * b) := by ring

lemma y_eval : y.eval 1 = 0 := by
  change (Polynomial.X - Polynomial.C 1 : Polynomial ℤ).eval 1 = 0
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  norm_num

lemma a_eval : a.eval 1 = 170544 := by
  rw [a, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, y_eval]
  ring

lemma b_eval : b.eval 1 = 25840 := by
  rw [b, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, y_eval]
  ring

lemma quotient_eval : quotient.eval 1 = 4406856960 := by
  rw [quotient, Polynomial.eval_mul, a_eval, b_eval]
  norm_num

lemma y_ne : y ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) h
  norm_num [y] at h0

lemma no_seventeenth_power : ¬ y ^ 17 ∣ u ^ 2 - v ^ 2 := by
  intro hdvd
  rcases hdvd with ⟨r, hr⟩
  have hmul : y ^ 16 * quotient = y ^ 16 * (y * r) := by
    calc
      y ^ 16 * quotient = u ^ 2 - v ^ 2 := factor.symm
      _ = y ^ 17 * r := hr
      _ = y ^ 16 * (y * r) := by rw [pow_succ]; ring
  have hquot : quotient = y * r :=
    mul_left_cancel₀ (pow_ne_zero 16 y_ne) hmul
  have hz : quotient.eval 1 = 0 := by
    rw [hquot, Polynomial.eval_mul, y_eval]
    simp
  rw [quotient_eval] at hz
  norm_num at hz

end PEqualNP.Outside.L_gct_147

open PEqualNP.Outside.L_gct_147

theorem PEqualNP.Outside.L_gct_147 : ((Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2) := by
  change y ^ 16 ∣ u ^ 2 - v ^ 2 ∧ ¬ y ^ 17 ∣ u ^ 2 - v ^ 2
  exact ⟨⟨quotient, factor⟩, no_seventeenth_power⟩
