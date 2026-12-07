import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_763

open MvPolynomial PEqualNP.ProofComplexity

section Helpers

variable {V : Type}

lemma char3_mv : (3 : MvPolynomial V (ZMod 3)) = 0 := by
  rw [← map_ofNat (C : ZMod 3 →+* MvPolynomial V (ZMod 3)) 3]
  have hz : (3 : ZMod 3) = 0 := by decide
  rw [hz, map_zero]

lemma neg_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) : PC3Derivable F D (-p) := by
  have h : -p = (-1 : ZMod 3) • p := by simp
  rw [h]
  exact PC3Derivable.smul (-1) hp

lemma sub_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p q : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hq : PC3Derivable F D q) : PC3Derivable F D (p - q) := by
  rw [sub_eq_add_neg]
  exact PC3Derivable.add hp (neg_der hq)

lemma deg_X_le (v : V) : (X v : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

lemma deg_X_sub_X (a b : V) : (X a - X b : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (deg_X_le a) (deg_X_le b))

lemma deg_diff_sq (a b : V) : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2).totalDegree ≤ 2 := by
  calc ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2).totalDegree
      ≤ 2 * (X a - X b : MvPolynomial V (ZMod 3)).totalDegree := MvPolynomial.totalDegree_pow _ _
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (deg_X_sub_X a b)
    _ = 2 := by norm_num

lemma deg_edge_ax (a b : V) : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2 - 1).totalDegree ≤ 2 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [deg_diff_sq a b])

lemma deg_domain_ax (a : V) : (X a ^ 3 - X a : MvPolynomial V (ZMod 3)).totalDegree ≤ 3 := by
  have h3 : ((X a : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 := by
    calc ((X a : MvPolynomial V (ZMod 3)) ^ 3).totalDegree
        ≤ 3 * (X a : MvPolynomial V (ZMod 3)).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ 3 * 1 := Nat.mul_le_mul_left 3 (deg_X_le a)
      _ = 3 := by norm_num
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h3 ((deg_X_le a).trans (by norm_num)))

lemma deg_diff_cube_sub (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X b)).totalDegree ≤ 3 := by
  have h3 : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 := by
    calc ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3).totalDegree
        ≤ 3 * (X a - X b : MvPolynomial V (ZMod 3)).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ 3 * 1 := Nat.mul_le_mul_left 3 (deg_X_sub_X a b)
      _ = 3 := by norm_num
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h3 ((deg_X_sub_X a b).trans (by norm_num)))

lemma deg_g (a b z : V) :
    ((X a - X z : MvPolynomial V (ZMod 3)) + (X b - X z) -
      (X a - X z) ^ 2 * (X b - X z)).totalDegree ≤ 3 := by
  have h1 : ((X a - X z : MvPolynomial V (ZMod 3)) + (X b - X z)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (deg_X_sub_X a z) (deg_X_sub_X b z))
  have h2 : ((X a - X z : MvPolynomial V (ZMod 3)) ^ 2 * (X b - X z)).totalDegree ≤ 3 := by
    calc ((X a - X z : MvPolynomial V (ZMod 3)) ^ 2 * (X b - X z)).totalDegree
        ≤ ((X a - X z : MvPolynomial V (ZMod 3)) ^ 2).totalDegree +
          (X b - X z : MvPolynomial V (ZMod 3)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + 1 := Nat.add_le_add (deg_diff_sq a z) (deg_X_sub_X b z)
      _ = 3 := by norm_num
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (h1.trans (by norm_num)) h2)

lemma mul_diff_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} (a b : V)
    {p : MvPolynomial V (ZMod 3)} (hp : PC3Derivable F D p) (hd : p.totalDegree + 1 ≤ D) :
    PC3Derivable F D ((X a - X b) * p) := by
  rw [sub_mul]
  have hmul : ∀ v : V, (X v * p).totalDegree ≤ D := by
    intro v
    calc (X v * p).totalDegree
        ≤ (X v : MvPolynomial V (ZMod 3)).totalDegree + p.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + p.totalDegree := Nat.add_le_add_right (deg_X_le v) _
      _ ≤ D := by omega
  exact sub_der (PC3Derivable.mulX a hp (hmul a)) (PC3Derivable.mulX b hp (hmul b))

lemma domain_ax_der (G : SimpleGraph V) (D : ℕ) (hD : 3 ≤ D) (v : V) :
    PC3Derivable (color3System G) D (X v ^ 3 - X v) :=
  PC3Derivable.ax (Or.inl ⟨v, rfl⟩) ((deg_domain_ax v).trans hD)

lemma edge_ax_der (G : SimpleGraph V) (D : ℕ) (hD : 2 ≤ D) {u v : V} (h : G.Adj u v) :
    PC3Derivable (color3System G) D ((X u - X v) ^ 2 - 1) :=
  PC3Derivable.ax (Or.inr ⟨u, v, h, rfl⟩) ((deg_edge_ax u v).trans hD)

lemma diff_cube_sub_der (G : SimpleGraph V) (D : ℕ) (hD : 3 ≤ D) (a z : V) :
    PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) := by
  have heq : (X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z) =
      (X a ^ 3 - X a) - (X z ^ 3 - X z) := by
    have h3 : (3 : MvPolynomial V (ZMod 3)) = 0 := char3_mv
    linear_combination (-X a ^ 2 * X z + X a * X z ^ 2) * h3
  rw [heq]
  exact sub_der (domain_ax_der G D hD a) (domain_ax_der G D hD z)

lemma step_identity (u0 u1 v0 v1 : MvPolynomial V (ZMod 3)) :
    (u0 + v0 - u0 ^ 2 * v0) + (u1 + v1 - u1 ^ 2 * v1) =
      -(u1 ^ 3 - u1)
      - (u0 * (v0 ^ 2 - 1) + u1 * (v0 ^ 2 - 1))
      - (u0 * (v1 ^ 2 - 1) + u1 * (v1 ^ 2 - 1))
      - (u0 * ((u0 - u1) ^ 2 - 1) + v0 * ((u0 - u1) ^ 2 - 1) + v1 * ((u0 - u1) ^ 2 - 1))
      + (u0 * ((u0 - v1) ^ 2 - 1) + u1 * ((u0 - v1) ^ 2 - 1))
      + (u0 * ((u1 - v0) ^ 2 - 1) + u1 * ((u1 - v0) ^ 2 - 1)) := by
  have h3 : (3 : MvPolynomial V (ZMod 3)) = 0 := char3_mv
  linear_combination -(u0 ^ 2 * u1 - u0 ^ 2 * v1 - u1 ^ 2 * v0) * h3

lemma sum_range_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (f : ℕ → MvPolynomial V (ZMod 3)) :
    ∀ n : ℕ, (∀ i < n, PC3Derivable F D (f i)) →
      PC3Derivable F D (∑ i ∈ Finset.range n, f i)
  | 0, _ => by simp [PC3Derivable.zero]
  | n + 1, hf => by
    rw [Finset.sum_range_succ]
    exact PC3Derivable.add (sum_range_der f n (fun i hi => hf i (Nat.lt_succ_of_lt hi)))
      (hf n (Nat.lt_succ_self n))

lemma alternating_telescope (g : ℕ → MvPolynomial V (ZMod 3)) :
    ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ((-1 : ZMod 3) ^ i) • (g i + g (i + 1)) =
        if n = 0 then 0 else g 0 - ((-1 : ZMod 3) ^ n) • g n
  | 0 => by simp
  | 1 => by
    simp only [Finset.sum_range_one, pow_zero, one_smul, pow_one, Nat.one_ne_zero, ite_false]
    have h : (-1 : ZMod 3) • g 1 = -g 1 := by simp
    rw [h, sub_neg_eq_add]
  | n + 2 => by
    rw [Finset.sum_range_succ, alternating_telescope g (n + 1)]
    simp only [Nat.succ_ne_zero, ite_false]
    have hpow : (-1 : ZMod 3) ^ (n + 2) = (-1 : ZMod 3) * (-1 : ZMod 3) ^ (n + 1) := by
      rw [pow_succ']
    rw [smul_add, hpow, mul_smul]
    have hneg : ∀ p : MvPolynomial V (ZMod 3), (-1 : ZMod 3) • p = -p := fun p => by simp
    rw [hneg]
    abel

end Helpers

section GM2

variable (k : ℕ) (hk : 3 ≤ k)

def bx (i : ℕ) : Fin (2 * k + 1) :=
  ⟨i % k, by have := Nat.mod_lt i (by omega : 0 < k); omega⟩

def by_ (i : ℕ) : Fin (2 * k + 1) :=
  ⟨k + i % k, by have := Nat.mod_lt i (by omega : 0 < k); omega⟩

def az : Fin (2 * k + 1) :=
  ⟨2 * k, by omega⟩

lemma cycleAdj_step (i : ℕ) : cycleAdj k (i % k) ((i + 1) % k) := by
  unfold cycleAdj
  left
  rw [Nat.mod_add_mod]

lemma cycleAdj_step_symm (i : ℕ) : cycleAdj k ((i + 1) % k) (i % k) := by
  unfold cycleAdj
  right
  rw [Nat.mod_add_mod]

lemma adj_bx_bx (i : ℕ) : (genMycielski k 2).Adj (bx k hk i) (bx k hk (i + 1)) := by
  show genMycielskiAdj k 2 (bx k hk i) (bx k hk (i + 1))
  unfold genMycielskiAdj bx
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hne : i % k ≠ (i + 1) % k := by
    intro heq
    have h1 : (i % k + 1) % k = (i + 1) % k := Nat.mod_add_mod i k 1
    by_cases hlt : i % k + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : i % k + 1 = k := by omega
      rw [this, Nat.mod_self] at h1; omega
  refine ⟨by intro h; exact hne (congrArg Fin.val h), ?_⟩
  left
  exact ⟨hi, hi1, cycleAdj_step k i⟩

lemma adj_bx_by_next (i : ℕ) : (genMycielski k 2).Adj (bx k hk i) (by_ k hk (i + 1)) := by
  show genMycielskiAdj k 2 (bx k hk i) (by_ k hk (i + 1))
  unfold genMycielskiAdj bx by_
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  have hdiv0 : (i % k) / k = 0 := Nat.div_eq_of_lt hi
  have hdiv1 : (k + (i + 1) % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi1]
  have hmod0 : (i % k) % k = i % k := Nat.mod_eq_of_lt hi
  have hmod1 : (k + (i + 1) % k) % k = (i + 1) % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi1]
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod0, hmod1]
  exact cycleAdj_step k i

lemma adj_bx_next_by (i : ℕ) : (genMycielski k 2).Adj (bx k hk (i + 1)) (by_ k hk i) := by
  show genMycielskiAdj k 2 (bx k hk (i + 1)) (by_ k hk i)
  unfold genMycielskiAdj bx by_
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  have hdiv0 : ((i + 1) % k) / k = 0 := Nat.div_eq_of_lt hi1
  have hdiv1 : (k + i % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  have hmod0 : ((i + 1) % k) % k = (i + 1) % k := Nat.mod_eq_of_lt hi1
  have hmod1 : (k + i % k) % k = i % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod0, hmod1]
  exact cycleAdj_step_symm k i

lemma adj_by_az (i : ℕ) : (genMycielski k 2).Adj (by_ k hk i) (az k) := by
  show genMycielskiAdj k 2 (by_ k hk i) (az k)
  unfold genMycielskiAdj by_ az
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hdiv1 : (k + i % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; right; right
  dsimp only
  exact ⟨rfl, by omega, by omega⟩

noncomputable def uP (i : ℕ) : MvPolynomial (Fin (2 * k + 1)) (ZMod 3) :=
  X (bx k hk i) - X (az k)

noncomputable def vP (i : ℕ) : MvPolynomial (Fin (2 * k + 1)) (ZMod 3) :=
  X (by_ k hk i) - X (az k)

noncomputable def gP (i : ℕ) : MvPolynomial (Fin (2 * k + 1)) (ZMod 3) :=
  uP k hk i + vP k hk i - uP k hk i ^ 2 * vP k hk i

lemma gP_step_der (i : ℕ) :
    PC3Derivable (color3System (genMycielski k 2)) 4 (gP k hk i + gP k hk (i + 1)) := by
  let G := genMycielski k 2
  let F := color3System G
  have hA_u1 : PC3Derivable F 4 (uP k hk (i + 1) ^ 3 - uP k hk (i + 1)) :=
    diff_cube_sub_der G 4 (by norm_num) (bx k hk (i + 1)) (az k)
  have hA_v0 : PC3Derivable F 4 (vP k hk i ^ 2 - 1) :=
    edge_ax_der G 4 (by norm_num) (adj_by_az k hk i)
  have hA_v1 : PC3Derivable F 4 (vP k hk (i + 1) ^ 2 - 1) :=
    edge_ax_der G 4 (by norm_num) (adj_by_az k hk (i + 1))
  have hA_e : PC3Derivable F 4 ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) := by
    have heq : uP k hk i - uP k hk (i + 1) = X (bx k hk i) - X (bx k hk (i + 1)) := by
      unfold uP; ring
    rw [heq]
    exact edge_ax_der G 4 (by norm_num) (adj_bx_bx k hk i)
  have hA_01 : PC3Derivable F 4 ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1) := by
    have heq : uP k hk i - vP k hk (i + 1) = X (bx k hk i) - X (by_ k hk (i + 1)) := by
      unfold uP vP; ring
    rw [heq]
    exact edge_ax_der G 4 (by norm_num) (adj_bx_by_next k hk i)
  have hA_10 : PC3Derivable F 4 ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1) := by
    have heq : uP k hk (i + 1) - vP k hk i = X (bx k hk (i + 1)) - X (by_ k hk i) := by
      unfold uP vP; ring
    rw [heq]
    exact edge_ax_der G 4 (by norm_num) (adj_bx_next_by k hk i)
  have hd_v0 : (vP k hk i ^ 2 - 1).totalDegree + 1 ≤ 4 := by
    unfold vP; have := deg_edge_ax (by_ k hk i) (az k); omega
  have hd_v1 : (vP k hk (i + 1) ^ 2 - 1).totalDegree + 1 ≤ 4 := by
    unfold vP; have := deg_edge_ax (by_ k hk (i + 1)) (az k); omega
  have hd_e : ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1).totalDegree + 1 ≤ 4 := by
    have heq : uP k hk i - uP k hk (i + 1) = X (bx k hk i) - X (bx k hk (i + 1)) := by
      unfold uP; ring
    rw [heq]
    have := deg_edge_ax (bx k hk i) (bx k hk (i + 1)); omega
  have hd_01 : ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1).totalDegree + 1 ≤ 4 := by
    have heq : uP k hk i - vP k hk (i + 1) = X (bx k hk i) - X (by_ k hk (i + 1)) := by
      unfold uP vP; ring
    rw [heq]
    have := deg_edge_ax (bx k hk i) (by_ k hk (i + 1)); omega
  have hd_10 : ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1).totalDegree + 1 ≤ 4 := by
    have heq : uP k hk (i + 1) - vP k hk i = X (bx k hk (i + 1)) - X (by_ k hk i) := by
      unfold uP vP; ring
    rw [heq]
    have := deg_edge_ax (bx k hk (i + 1)) (by_ k hk i); omega
  have h1 : PC3Derivable F 4 (uP k hk i * (vP k hk i ^ 2 - 1) + uP k hk (i + 1) * (vP k hk i ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bx k hk i) (az k) hA_v0 hd_v0)
      (mul_diff_der (bx k hk (i + 1)) (az k) hA_v0 hd_v0)
  have h2 : PC3Derivable F 4 (uP k hk i * (vP k hk (i + 1) ^ 2 - 1) + uP k hk (i + 1) * (vP k hk (i + 1) ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bx k hk i) (az k) hA_v1 hd_v1)
      (mul_diff_der (bx k hk (i + 1)) (az k) hA_v1 hd_v1)
  have h3 : PC3Derivable F 4 (uP k hk i * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) +
      vP k hk i * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) +
      vP k hk (i + 1) * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1)) :=
    PC3Derivable.add
      (PC3Derivable.add (mul_diff_der (bx k hk i) (az k) hA_e hd_e)
        (mul_diff_der (by_ k hk i) (az k) hA_e hd_e))
      (mul_diff_der (by_ k hk (i + 1)) (az k) hA_e hd_e)
  have h4 : PC3Derivable F 4 (uP k hk i * ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1) +
      uP k hk (i + 1) * ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bx k hk i) (az k) hA_01 hd_01)
      (mul_diff_der (bx k hk (i + 1)) (az k) hA_01 hd_01)
  have h5 : PC3Derivable F 4 (uP k hk i * ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1) +
      uP k hk (i + 1) * ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bx k hk i) (az k) hA_10 hd_10)
      (mul_diff_der (bx k hk (i + 1)) (az k) hA_10 hd_10)
  unfold gP
  rw [step_identity (uP k hk i) (uP k hk (i + 1)) (vP k hk i) (vP k hk (i + 1))]
  exact PC3Derivable.add
    (PC3Derivable.add
      (sub_der (sub_der (sub_der (neg_der hA_u1) h1) h2) h3)
      h4)
    h5

include hk in
lemma refutable_gm2 (hko : k % 2 = 1) :
    PC3Refutable (color3System (genMycielski k 2)) 4 := by
  let G := genMycielski k 2
  let F := color3System G
  have hsum : PC3Derivable F 4
      (∑ i ∈ Finset.range k, ((-1 : ZMod 3) ^ i) • (gP k hk i + gP k hk (i + 1))) :=
    sum_range_der _ k (fun i _ => PC3Derivable.smul _ (gP_step_der k hk i))
  rw [alternating_telescope (gP k hk) k] at hsum
  have hk0 : k ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => (hk0 h).elim)] at hsum
  have hgk : gP k hk k = gP k hk 0 := by
    unfold gP uP vP bx by_
    simp [Nat.mod_self]
  have hpow : (-1 : ZMod 3) ^ k = -1 := by
    rcases Nat.odd_iff.mpr hko with ⟨m, rfl⟩
    rw [pow_succ, pow_mul]
    norm_num
  rw [hgk, hpow] at hsum
  have h2g : gP k hk 0 - (-1 : ZMod 3) • gP k hk 0 = (2 : ZMod 3) • gP k hk 0 := by
    have h1 : (-1 : ZMod 3) • gP k hk 0 = -gP k hk 0 := by simp
    have h2 : (2 : ZMod 3) • gP k hk 0 = gP k hk 0 + gP k hk 0 := by
      have : (2 : ZMod 3) = 1 + 1 := by decide
      rw [this, add_smul, one_smul]
    rw [h1, sub_neg_eq_add, h2]
  rw [h2g] at hsum
  have hg0 : PC3Derivable F 4 (gP k hk 0) := by
    have hsm := PC3Derivable.smul (2 : ZMod 3) hsum
    rw [smul_smul] at hsm
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h22, one_smul] at hsm
    exact hsm
  have hu3 : PC3Derivable F 4 (uP k hk 0 ^ 3 - uP k hk 0) :=
    diff_cube_sub_der G 4 (by norm_num) (bx k hk 0) (az k)
  have hdg0 : (gP k hk 0).totalDegree + 1 ≤ 4 := by
    unfold gP uP vP; have := deg_g (bx k hk 0) (by_ k hk 0) (az k); omega
  have hdu3 : (uP k hk 0 ^ 3 - uP k hk 0).totalDegree + 1 ≤ 4 := by
    unfold uP; have := deg_diff_cube_sub (bx k hk 0) (az k); omega
  have hu2 : PC3Derivable F 4 (uP k hk 0 ^ 2) := by
    have hid : uP k hk 0 ^ 2 =
        uP k hk 0 * gP k hk 0 + vP k hk 0 * (uP k hk 0 ^ 3 - uP k hk 0) := by
      unfold gP; ring
    rw [hid]
    exact PC3Derivable.add
      (mul_diff_der (bx k hk 0) (az k) hg0 hdg0)
      (mul_diff_der (by_ k hk 0) (az k) hu3 hdu3)
  have hdu2 : (uP k hk 0 ^ 2).totalDegree + 1 ≤ 4 := by
    unfold uP; have := deg_diff_sq (bx k hk 0) (az k); omega
  have hu0 : PC3Derivable F 4 (uP k hk 0) := by
    have hid : uP k hk 0 = uP k hk 0 * (uP k hk 0 ^ 2) - (uP k hk 0 ^ 3 - uP k hk 0) := by ring
    rw [hid]
    exact sub_der (mul_diff_der (bx k hk 0) (az k) hu2 hdu2) hu3
  have hv0 : PC3Derivable F 4 (vP k hk 0) := by
    have hid : vP k hk 0 = gP k hk 0 - uP k hk 0 + vP k hk 0 * (uP k hk 0 ^ 2) := by
      unfold gP; ring
    rw [hid]
    exact PC3Derivable.add (sub_der hg0 hu0) (mul_diff_der (by_ k hk 0) (az k) hu2 hdu2)
  have hdv0 : (vP k hk 0).totalDegree + 1 ≤ 4 := by
    unfold vP; have := deg_X_sub_X (by_ k hk 0) (az k); omega
  have hv2 : PC3Derivable F 4 (vP k hk 0 ^ 2 - 1) :=
    edge_ax_der G 4 (by norm_num) (adj_by_az k hk 0)
  have h1 : (1 : MvPolynomial (Fin (2 * k + 1)) (ZMod 3)) =
      vP k hk 0 * vP k hk 0 - (vP k hk 0 ^ 2 - 1) := by ring
  show PC3Derivable F 4 1
  rw [h1]
  exact sub_der (mul_diff_der (by_ k hk 0) (az k) hv0 hdv0) hv2

end GM2

end PEqualNP.Outside.L_pcx_763

theorem PEqualNP.Outside.L_pcx_763 :
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k 2)) 4 := by
  intro k hk hko
  exact PEqualNP.Outside.L_pcx_763.refutable_gm2 k hk hko
