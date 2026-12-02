import Mathlib

namespace PEqualNP.Outside.L_gct_149

-- The digit recurrence follows the argument in L_meta_18840 at
-- 3d6c6e6de2ec541c11982e53bb089d4920bc5786; the bounds below are new.
lemma step (b : ℕ) : (Nat.digits 2 b).sum = b % 2 + (Nat.digits 2 (b / 2)).sum := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma inc (b : ℕ) : (Nat.digits 2 (b + 1)).sum ≤ (Nat.digits 2 b).sum + 1 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b; simpa using Nat.digit_sum_le 2 1
    have hi := ih (b / 2) (Nat.div_lt_self (by omega) (by omega))
    rw [step (b + 1), step b]
    have hm := Nat.mod_lt b (by omega : 0 < 2)
    by_cases he : b % 2 = 0
    · have hd : (b + 1) / 2 = b / 2 := by omega
      rw [hd]; omega
    · have hd : (b + 1) / 2 = b / 2 + 1 := by omega
      rw [hd]; omega

lemma addpow (k b : ℕ) :
    (Nat.digits 2 (b + 2 ^ k)).sum ≤ (Nat.digits 2 b).sum + 1 := by
  induction k generalizing b with
  | zero => simpa using inc b
  | succ k ih =>
    rw [step (b + 2 ^ (k + 1)), step b]
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
    have hm : (b + 2 ^ (k + 1)) % 2 = b % 2 := by rw [hp]; omega
    have hd : (b + 2 ^ (k + 1)) / 2 = b / 2 + 2 ^ k := by rw [hp]; omega
    rw [hm, hd]
    have := ih (b / 2)
    omega

lemma addmul (a k b : ℕ) :
    (Nat.digits 2 (b + a * 2 ^ k)).sum ≤ (Nat.digits 2 b).sum + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := addpow k (b + a * 2 ^ k)
    have he : b + (a + 1) * 2 ^ k = (b + a * 2 ^ k) + 2 ^ k := by ring
    rw [he]
    omega

lemma bound {n : ℕ} (α : Fin n → ℕ) (s : Finset (Fin n)) :
    (Nat.digits 2 (∑ j ∈ s, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j ∈ s, α j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := addmul (α j) j (∑ i ∈ s, α i * 2 ^ (i : ℕ))
    rw [Nat.add_comm (α j * 2 ^ (j : ℕ))] 
    omega

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 :
    ∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  intro n α
  constructor
  · simpa using PEqualNP.Outside.L_gct_149.bound α Finset.univ
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hp : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) j.isLt
    have he : 2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ring
    rw [he]
    exact Nat.mul_le_mul_left (α j) hp
