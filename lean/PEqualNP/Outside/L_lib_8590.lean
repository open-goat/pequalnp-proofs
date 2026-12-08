import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8590

private lemma choose_le_four_pow (h d : ℕ) : Nat.choose (2 * h) d ≤ 4 ^ h := by
  have h1 : Nat.choose (2 * h) d ≤ 2 ^ (2 * h) := by
    calc Nat.choose (2 * h) d
        ≤ ∑ k ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) k := by
          by_cases hd : d < 2 * h + 1
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd)
          · rw [Nat.choose_eq_zero_of_lt (by omega)]
            exact Nat.zero_le _
      _ = 2 ^ (2 * h) := Nat.sum_range_choose (2 * h)
  have h2 : 2 ^ (2 * h) = 4 ^ h := by
    rw [pow_mul]; norm_num
  omega

private lemma prod_range_descFactorial (n k : ℕ) :
    ∏ j ∈ Finset.range k, (n - j) = n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

private lemma prod_range_succ_eq_factorial (k : ℕ) :
    ∏ j ∈ Finset.range k, (j + 1) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma choose_mul_identity (m h d : ℕ) (hd : d ≤ 2 * h) (hm : 2 * h ≤ m) :
    Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d * Nat.choose (m + 2 * h) (2 * h - d) =
    Nat.choose (m + m) m * Nat.choose m (2 * h) * Nat.choose (2 * h) d := by
  have h1 : m + 2 * h ≤ m + m := by omega
  have h2 : d ≤ m + d := by omega
  have h3 : 2 * h - d ≤ m + 2 * h := by omega
  have h4 : m ≤ m + m := by omega
  have hpos1 : 0 < (m + 2 * h).factorial * (m - 2 * h).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos2 : 0 < d.factorial * m.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos3 : 0 < (2 * h - d).factorial * (m + d).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos4 : 0 < m.factorial * m.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos5 : 0 < (2 * h).factorial * (m - 2 * h).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpos6 : 0 < d.factorial * (2 * h - d).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hc1 := Nat.choose_mul_factorial_mul_factorial h1
  have hc2 := Nat.choose_mul_factorial_mul_factorial h2
  have hc3 := Nat.choose_mul_factorial_mul_factorial h3
  have hc4 := Nat.choose_mul_factorial_mul_factorial h4
  have hc5 := Nat.choose_mul_factorial_mul_factorial hm
  have hc6 := Nat.choose_mul_factorial_mul_factorial hd
  have hm1 : m + m - (m + 2 * h) = m - 2 * h := by omega
  have hm2 : m + d - d = m := by omega
  have hm3 : m + 2 * h - (2 * h - d) = m + d := by omega
  have hm4 : m + m - m = m := by omega
  rw [hm1] at hc1
  rw [hm2] at hc2
  rw [hm3] at hc3
  rw [hm4] at hc4
  have htot : 0 < ((m + 2 * h).factorial * (m - 2 * h).factorial) *
      (d.factorial * m.factorial) * ((2 * h - d).factorial * (m + d).factorial) *
      (m.factorial * m.factorial) * ((2 * h).factorial * (m - 2 * h).factorial) *
      (d.factorial * (2 * h - d).factorial) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right htot
  calc Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d * Nat.choose (m + 2 * h) (2 * h - d) *
        (((m + 2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * m.factorial) * ((2 * h - d).factorial * (m + d).factorial) *
        (m.factorial * m.factorial) * ((2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * (2 * h - d).factorial))
      = (Nat.choose (m + m) (m + 2 * h) * (m + 2 * h).factorial * (m - 2 * h).factorial) *
        (Nat.choose (m + d) d * d.factorial * m.factorial) *
        (Nat.choose (m + 2 * h) (2 * h - d) * (2 * h - d).factorial * (m + d).factorial) *
        ((m.factorial * m.factorial) * ((2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * (2 * h - d).factorial)) := by ring
    _ = (m + m).factorial * (m + d).factorial * (m + 2 * h).factorial *
        ((m.factorial * m.factorial) * ((2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * (2 * h - d).factorial)) := by rw [hc1, hc2, hc3]
    _ = (Nat.choose (m + m) m * m.factorial * m.factorial) *
        (Nat.choose m (2 * h) * (2 * h).factorial * (m - 2 * h).factorial) *
        (Nat.choose (2 * h) d * d.factorial * (2 * h - d).factorial) *
        (((m + 2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * m.factorial) * ((2 * h - d).factorial * (m + d).factorial)) := by
          rw [hc4, hc5, hc6]; ring
    _ = Nat.choose (m + m) m * Nat.choose m (2 * h) * Nat.choose (2 * h) d *
        (((m + 2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * m.factorial) * ((2 * h - d).factorial * (m + d).factorial) *
        (m.factorial * m.factorial) * ((2 * h).factorial * (m - 2 * h).factorial) *
        (d.factorial * (2 * h - d).factorial)) := by ring

private lemma four_B_pow_le_choose (m h B k : ℕ) (hm : (4 * B + 1) * (2 * h) ≤ m)
    (hk1 : h ≤ k) (hk2 : k ≤ 2 * h) :
    (4 * B) ^ h ≤ Nat.choose (m + 2 * h) k := by
  have hk_fact : 0 < k.factorial := Nat.factorial_pos k
  apply Nat.le_of_mul_le_mul_right _ hk_fact
  rw [mul_comm (Nat.choose (m + 2 * h) k) k.factorial, ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [← prod_range_descFactorial, ← prod_range_succ_eq_factorial]
  have hsplit : (4 * B) ^ h * ∏ j ∈ Finset.range k, (j + 1) =
      ∏ j ∈ Finset.range k, ((if j < h then 4 * B else 1) * (j + 1)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    have hsplit_range : Finset.range k = Finset.range h ∪ (Finset.range k \ Finset.range h) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]; omega
    rw [Finset.prod_ite]
    have h1 : (Finset.range k).filter (· < h) = Finset.range h := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : (Finset.range k).filter (fun x => ¬ x < h) = Finset.range k \ Finset.range h := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    rw [h1, h2, Finset.prod_const, Finset.card_range, Finset.prod_const_one, mul_one]
  rw [hsplit]
  apply Finset.prod_le_prod'
  intro j hj
  rw [Finset.mem_range] at hj
  have hle_m : m ≤ m + 2 * h - j := by omega
  by_cases hjh : j < h
  · rw [if_pos hjh]
    have hj1 : j + 1 ≤ 2 * h := by omega
    calc 4 * B * (j + 1) ≤ 4 * B * (2 * h) := Nat.mul_le_mul_left _ hj1
      _ ≤ (4 * B + 1) * (2 * h) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m := hm
      _ ≤ m + 2 * h - j := hle_m
  · rw [if_neg hjh, one_mul]
    have hj1 : j + 1 ≤ 2 * h := by omega
    calc j + 1 ≤ 2 * h := hj1
      _ ≤ (4 * B + 1) * (2 * h) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ m := hm
      _ ≤ m + 2 * h - j := hle_m

private lemma case_le_h (m h B d : ℕ) (hm : (4 * B + 1) * (2 * h) ≤ m) (hd : d ≤ h) :
    B ^ h * (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d) ≤
      Nat.choose (m + m) m * Nat.choose m (2 * h) := by
  have hm2h : 2 * h ≤ m := by
    calc 2 * h = 1 * (2 * h) := (one_mul _).symm
      _ ≤ (4 * B + 1) * (2 * h) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m := hm
  have hpos : 0 < Nat.choose (m + 2 * h) (2 * h - d) :=
    Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc B ^ h * (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d) *
        Nat.choose (m + 2 * h) (2 * h - d)
      = B ^ h * (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d *
        Nat.choose (m + 2 * h) (2 * h - d)) := by ring
    _ = B ^ h * (Nat.choose (m + m) m * Nat.choose m (2 * h) * Nat.choose (2 * h) d) := by
        rw [choose_mul_identity m h d (by omega) hm2h]
    _ = (Nat.choose (m + m) m * Nat.choose m (2 * h)) * (B ^ h * Nat.choose (2 * h) d) := by ring
    _ ≤ (Nat.choose (m + m) m * Nat.choose m (2 * h)) * (B ^ h * 4 ^ h) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_left _ (choose_le_four_pow h d)
    _ = (Nat.choose (m + m) m * Nat.choose m (2 * h)) * (4 * B) ^ h := by
        rw [← mul_pow, mul_comm 4 B]
    _ ≤ (Nat.choose (m + m) m * Nat.choose m (2 * h)) * Nat.choose (m + 2 * h) (2 * h - d) := by
        apply Nat.mul_le_mul_left
        exact four_B_pow_le_choose m h B (2 * h - d) hm (by omega) (by omega)

private lemma descFactorial_le_pow (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  rw [← prod_range_descFactorial]
  calc ∏ j ∈ Finset.range k, (n - j)
      ≤ ∏ _j ∈ Finset.range k, n := Finset.prod_le_prod' (fun j _ => Nat.sub_le n j)
    _ = n ^ k := by rw [Finset.prod_const, Finset.card_range]

private lemma case_gt_h (m h B s d : ℕ) (hB : 0 < B) (hm : (4 * B + 1) * (2 * h) ≤ m)
    (hs : s ≤ 2 * h) (hd1 : h < d) (hd2 : d ≤ s) :
    B ^ h * (Nat.choose (m + m) m * Nat.choose s d * Nat.choose (m - s) (2 * h - d)) ≤
      Nat.choose (m + m) m * Nat.choose m (2 * h) := by
  have hd_le_2h : d ≤ 2 * h := by omega
  have hm2h : 2 * h ≤ m := by
    calc 2 * h = 1 * (2 * h) := (one_mul _).symm
      _ ≤ (4 * B + 1) * (2 * h) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m := hm
  have hgoal_sub : B ^ h * Nat.choose s d * Nat.choose (m - s) (2 * h - d) ≤ Nat.choose m (2 * h) := by
    have hpos : 0 < (2 * h).factorial := Nat.factorial_pos (2 * h)
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_comm (Nat.choose m (2 * h)) (2 * h).factorial, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2h_eq : (2 * h).factorial = Nat.choose (2 * h) d * d.factorial * (2 * h - d).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hd_le_2h
      linarith
    have lhs_rw : B ^ h * Nat.choose s d * Nat.choose (m - s) (2 * h - d) * (2 * h).factorial =
        (B ^ h * Nat.choose (2 * h) d) * (d.factorial * Nat.choose s d) *
        ((2 * h - d).factorial * Nat.choose (m - s) (2 * h - d)) := by
      rw [h2h_eq]; ring
    rw [lhs_rw]
    rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h4Bd : B ^ h * Nat.choose (2 * h) d * s.descFactorial d ≤ (m - 2 * h) ^ d := by
      have h1 : B ^ h * Nat.choose (2 * h) d ≤ (4 * B) ^ d := by
        calc B ^ h * Nat.choose (2 * h) d
            ≤ B ^ h * 4 ^ h := Nat.mul_le_mul_left _ (choose_le_four_pow h d)
          _ = (4 * B) ^ h := by rw [← mul_pow, mul_comm 4 B]
          _ ≤ (4 * B) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : s.descFactorial d ≤ (2 * h) ^ d := by
        calc s.descFactorial d ≤ s ^ d := descFactorial_le_pow s d
          _ ≤ (2 * h) ^ d := Nat.pow_le_pow_left hs d
      calc B ^ h * Nat.choose (2 * h) d * s.descFactorial d
          ≤ (4 * B) ^ d * (2 * h) ^ d := Nat.mul_le_mul h1 h2
        _ = (4 * B * (2 * h)) ^ d := by rw [← mul_pow]
        _ ≤ (m - 2 * h) ^ d := Nat.pow_le_pow_left (by
            have : 4 * B * (2 * h) + 2 * h = (4 * B + 1) * (2 * h) := by ring
            omega) d
    have hpow_le_prod : (m - 2 * h) ^ d ≤ ∏ j ∈ Finset.Ico (2 * h - d) (2 * h), (m - j) := by
      have hcard : (Finset.Ico (2 * h - d) (2 * h)).card = d := by
        rw [Nat.card_Ico]; omega
      calc (m - 2 * h) ^ d
          = ∏ _j ∈ Finset.Ico (2 * h - d) (2 * h), (m - 2 * h) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.Ico (2 * h - d) (2 * h), (m - j) := by
            apply Finset.prod_le_prod'
            intro j hj
            rw [Finset.mem_Ico] at hj
            omega
    have hrem_le_prod : (m - s).descFactorial (2 * h - d) ≤ ∏ j ∈ Finset.range (2 * h - d), (m - j) := by
      rw [← prod_range_descFactorial]
      apply Finset.prod_le_prod'
      intro j _
      omega
    calc B ^ h * Nat.choose (2 * h) d * s.descFactorial d * (m - s).descFactorial (2 * h - d)
        ≤ (m - 2 * h) ^ d * (m - s).descFactorial (2 * h - d) := Nat.mul_le_mul_right _ h4Bd
      _ ≤ (∏ j ∈ Finset.Ico (2 * h - d) (2 * h), (m - j)) *
          (∏ j ∈ Finset.range (2 * h - d), (m - j)) := Nat.mul_le_mul hpow_le_prod hrem_le_prod
      _ = (∏ j ∈ Finset.range (2 * h - d), (m - j)) *
          (∏ j ∈ Finset.Ico (2 * h - d) (2 * h), (m - j)) := mul_comm _ _
      _ = ∏ j ∈ Finset.range (2 * h), (m - j) := by
          rw [Finset.range_eq_Ico (2 * h - d), Finset.prod_Ico_consecutive _ (by omega) (by omega), ← Finset.range_eq_Ico]
      _ = m.descFactorial (2 * h) := prod_range_descFactorial m (2 * h)
  calc B ^ h * (Nat.choose (m + m) m * Nat.choose s d * Nat.choose (m - s) (2 * h - d))
      = Nat.choose (m + m) m * (B ^ h * Nat.choose s d * Nat.choose (m - s) (2 * h - d)) := by ring
    _ ≤ Nat.choose (m + m) m * Nat.choose m (2 * h) := Nat.mul_le_mul_left _ hgoal_sub

end PEqualNP.Outside.L_lib_8590

open PEqualNP.Outside.L_lib_8590

theorem PEqualNP.Outside.L_lib_8590 : (
  ∀ (m h B Q : ℕ) (s : Fin Q → ℕ),
      0 < B → (4*B+1)*(2*h) ≤ m → (∀ i, s i ≤ 2*h) →
      Nat.choose (m+m) m * Nat.choose m (2*h) ≤
        ∑ i : Fin Q, ∑ d ∈ Finset.range (s i+1),
          min (Nat.choose (m+m) m * Nat.choose (s i) d * Nat.choose (m-s i) (2*h-d))
            (Nat.choose (m+m) (m+2*h) * Nat.choose (m+d) d) →
      B^h ≤ (2*h+1)*Q
  ) := by
  intro m h B Q s hB hm hs hsum
  have hm2h : 2 * h ≤ m := by
    calc 2 * h = 1 * (2 * h) := (one_mul _).symm
      _ ≤ (4 * B + 1) * (2 * h) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m := hm
  have hpos_lhs : 0 < Nat.choose (m + m) m * Nat.choose m (2 * h) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hm2h)
  apply Nat.le_of_mul_le_mul_right _ hpos_lhs
  calc B ^ h * (Nat.choose (m + m) m * Nat.choose m (2 * h))
      ≤ B ^ h * ∑ i : Fin Q, ∑ d ∈ Finset.range (s i + 1),
          min (Nat.choose (m + m) m * Nat.choose (s i) d * Nat.choose (m - s i) (2 * h - d))
            (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d) :=
        Nat.mul_le_mul_left _ hsum
    _ = ∑ i : Fin Q, ∑ d ∈ Finset.range (s i + 1),
          B ^ h * min (Nat.choose (m + m) m * Nat.choose (s i) d * Nat.choose (m - s i) (2 * h - d))
            (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d) := by
        rw [Finset.mul_sum]
        congr 1; ext i
        rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin Q, ∑ _d ∈ Finset.range (2 * h + 1),
          (Nat.choose (m + m) m * Nat.choose m (2 * h)) := by
        apply Finset.sum_le_sum
        intro i _
        have hsub : Finset.range (s i + 1) ⊆ Finset.range (2 * h + 1) :=
          Finset.range_mono (by have := hs i; omega)
        calc ∑ d ∈ Finset.range (s i + 1),
              B ^ h * min (Nat.choose (m + m) m * Nat.choose (s i) d * Nat.choose (m - s i) (2 * h - d))
                (Nat.choose (m + m) (m + 2 * h) * Nat.choose (m + d) d)
            ≤ ∑ _d ∈ Finset.range (s i + 1), (Nat.choose (m + m) m * Nat.choose m (2 * h)) := by
              apply Finset.sum_le_sum
              intro d hd
              rw [Finset.mem_range] at hd
              by_cases hdh : d ≤ h
              · exact le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (case_le_h m h B d hm hdh)
              · exact le_trans (Nat.mul_le_mul_left _ (min_le_left _ _))
                  (case_gt_h m h B (s i) d hB hm (hs i) (by omega) (by omega))
          _ ≤ ∑ _d ∈ Finset.range (2 * h + 1), (Nat.choose (m + m) m * Nat.choose m (2 * h)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = (2 * h + 1) * Q * (Nat.choose (m + m) m * Nat.choose m (2 * h)) := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
