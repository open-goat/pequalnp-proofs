import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_754

open MvPolynomial PEqualNP.ProofComplexity

section Helpers

variable {V : Type}

lemma char3_mv : (3 : MvPolynomial V (ZMod 3)) = 0 := by
  have hz : (3 : ZMod 3) = 0 := by decide
  rw [← map_ofNat C 3, hz, map_zero]

lemma deg_X_sub_X (a b : V) :
    (X a - X b : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])

lemma deg_diff_sq (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_pow _ _).trans
    (by have := deg_X_sub_X a b; omega)

lemma deg_edge_ax (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2 - 1).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub _ _).trans (by simp [deg_diff_sq])

lemma deg_diff_cube_sub (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X b)).totalDegree ≤ 3 := by
  have h3 : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := deg_X_sub_X a b; omega)
  have h1 := deg_X_sub_X a b
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h3 (by omega))

lemma deg_h3 (a b c z : V) :
    let u : MvPolynomial V (ZMod 3) := X a - X z
    let v : MvPolynomial V (ZMod 3) := X b - X z
    let w : MvPolynomial V (ZMod 3) := X c - X z
    (u + w - u ^ 2 * w + u ^ 2 * v - u * v ^ 2).totalDegree ≤ 3 := by
  intro u v w
  have hu : u.totalDegree ≤ 1 := deg_X_sub_X a z
  have hv : v.totalDegree ≤ 1 := deg_X_sub_X b z
  have hw : w.totalDegree ≤ 1 := deg_X_sub_X c z
  have hu2 : (u ^ 2).totalDegree ≤ 2 := deg_diff_sq a z
  have hv2 : (v ^ 2).totalDegree ≤ 2 := deg_diff_sq b z
  have hu2w : (u ^ 2 * w).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hu2v : (u ^ 2 * v).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have huv2 : (u * v ^ 2).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1 : (u + w).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_add _ _).trans (by omega)
  have h2 : (u + w - u ^ 2 * w).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_sub _ _).trans (by omega)
  have h3 : (u + w - u ^ 2 * w + u ^ 2 * v).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_add _ _).trans (by omega)
  exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)

lemma neg_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) : PC3Derivable F D (-p) := by
  have h : -p = (-1 : ZMod 3) • p := by simp
  rw [h]
  exact PC3Derivable.smul (-1 : ZMod 3) hp

lemma sub_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p q : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hq : PC3Derivable F D q) : PC3Derivable F D (p - q) := by
  rw [sub_eq_add_neg]
  exact PC3Derivable.add hp (neg_der hq)

lemma sum_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (n : ℕ) (f : ℕ → MvPolynomial V (ZMod 3))
    (hf : ∀ i, i < n → PC3Derivable F D (f i)) :
    PC3Derivable F D (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [PC3Derivable.zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact PC3Derivable.add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

lemma mul_diff_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (a b : V) {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hdeg : p.totalDegree + 1 ≤ D) :
    PC3Derivable F D ((X a - X b) * p) := by
  have hmul : ∀ x : V, (X x * p).totalDegree ≤ D := fun x =>
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
  rw [sub_mul]
  exact sub_der (PC3Derivable.mulX a hp (hmul a)) (PC3Derivable.mulX b hp (hmul b))

lemma domain_ax_der (G : SimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (a : V) :
    PC3Derivable (color3System G) D (X a ^ 3 - X a) := by
  refine PC3Derivable.ax (Or.inl ⟨a, rfl⟩) ?_
  have h3 : ((X a : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have h1 : (X a : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 := by simp [MvPolynomial.totalDegree_X]
  exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)

lemma diff_cube_sub_der (G : SimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (a z : V) :
    PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) := by
  have hid : (X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z) =
      (X a ^ 3 - X a) - (X z ^ 3 - X z) := by
    linear_combination -(X a ^ 2 * X z - X a * X z ^ 2) * (char3_mv (V := V))
  rw [hid]
  exact sub_der (domain_ax_der G hD a) (domain_ax_der G hD z)

lemma edge_ax_der (G : SimpleGraph V) {D : ℕ} (hD : 2 ≤ D) {a b : V} (hab : G.Adj a b) :
    PC3Derivable (color3System G) D ((X a - X b) ^ 2 - 1) :=
  PC3Derivable.ax (Or.inr ⟨a, b, hab, rfl⟩) ((deg_edge_ax a b).trans hD)

lemma local_step_id (u0 u1 v0 v1 w0 w1 : MvPolynomial V (ZMod 3)) :
    (u0 + w0 - u0 ^ 2 * w0 + u0 ^ 2 * v0 - u0 * v0 ^ 2) +
    (u1 + w1 - u1 ^ 2 * w1 + u1 ^ 2 * v1 - u1 * v1 ^ 2) =
      -(u1 ^ 3 - u1) +
      (v0 ^ 3 - v0) +
      (v1 ^ 3 - v1) +
      (-(w0 * (w0 ^ 2 - 1)) - v1 * (w0 ^ 2 - 1) - u0 * (w0 ^ 2 - 1)) +
      (-(w1 * (w1 ^ 2 - 1)) - v0 * (w1 ^ 2 - 1) - u1 * (w1 ^ 2 - 1)) +
      (v1 * ((u0 - u1) ^ 2 - 1) + v0 * ((u0 - u1) ^ 2 - 1) + u1 * ((u0 - u1) ^ 2 - 1)) +
      (-(w0 * ((u0 - v1) ^ 2 - 1)) - v1 * ((u0 - v1) ^ 2 - 1) - u1 * ((u0 - v1) ^ 2 - 1)) +
      (-(w1 * ((u1 - v0) ^ 2 - 1)) - v0 * ((u1 - v0) ^ 2 - 1) - u0 * ((u1 - v0) ^ 2 - 1)) +
      (w1 * ((v0 - w1) ^ 2 - 1) + u1 * ((v0 - w1) ^ 2 - 1)) +
      (w0 * ((v1 - w0) ^ 2 - 1) + u0 * ((v1 - w0) ^ 2 - 1)) := by
  linear_combination
    (v1 * w0 ^ 2 + v0 * w1 ^ 2 - u1 * v0 ^ 2 - u0 * v1 ^ 2 + u0 * u1 ^ 2) * (char3_mv (V := V))

end Helpers

section GM3

variable (k : ℕ) (hk : 3 ≤ k)

def bx (i : ℕ) : Fin (3 * k + 1) := ⟨i % k, by have := Nat.mod_lt i (by omega : 0 < k); omega⟩
def by_ (i : ℕ) : Fin (3 * k + 1) := ⟨k + i % k, by have := Nat.mod_lt i (by omega : 0 < k); omega⟩
def bw (i : ℕ) : Fin (3 * k + 1) := ⟨2 * k + i % k, by have := Nat.mod_lt i (by omega : 0 < k); omega⟩
def az : Fin (3 * k + 1) := ⟨3 * k, by omega⟩

noncomputable def uP (i : ℕ) : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) :=
  X (bx k hk i) - X (az k)

noncomputable def vP (i : ℕ) : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) :=
  X (by_ k hk i) - X (az k)

noncomputable def wP (i : ℕ) : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) :=
  X (bw k hk i) - X (az k)

noncomputable def hP (i : ℕ) : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) :=
  uP k hk i + wP k hk i - uP k hk i ^ 2 * wP k hk i +
    uP k hk i ^ 2 * vP k hk i - uP k hk i * vP k hk i ^ 2

lemma cycleAdj_step (i : ℕ) : cycleAdj k (i % k) ((i + 1) % k) := by
  unfold cycleAdj
  left
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma cycleAdj_step_symm (i : ℕ) : cycleAdj k ((i + 1) % k) (i % k) := by
  unfold cycleAdj
  right
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma adj_bx_bx (i : ℕ) : (genMycielski k 3).Adj (bx k hk i) (bx k hk (i + 1)) := by
  show genMycielskiAdj k 3 (bx k hk i) (bx k hk (i + 1))
  unfold genMycielskiAdj bx
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hne : i % k ≠ (i + 1) % k := by
    intro h
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [h1] at h
    by_cases hlt : i % k + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have heq : i % k + 1 = k := by omega
      rw [heq, Nat.mod_self] at h; omega
  refine ⟨by intro h; exact hne (congrArg Fin.val h), ?_⟩
  left
  exact ⟨hi, hi1, cycleAdj_step k i⟩

lemma adj_bx_by_next (i : ℕ) : (genMycielski k 3).Adj (bx k hk i) (by_ k hk (i + 1)) := by
  show genMycielskiAdj k 3 (bx k hk i) (by_ k hk (i + 1))
  unfold genMycielskiAdj bx by_
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv0 : (i % k) / k = 0 := Nat.div_eq_of_lt hi
  have hdiv1 : (k + (i + 1) % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi1]
  have hmod0 : (i % k) % k = i % k := Nat.mod_eq_of_lt hi
  have hmod1 : (k + (i + 1) % k) % k = (i + 1) % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi1]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod0, hmod1]
  exact cycleAdj_step k i

lemma adj_bx_next_by (i : ℕ) : (genMycielski k 3).Adj (bx k hk (i + 1)) (by_ k hk i) := by
  show genMycielskiAdj k 3 (bx k hk (i + 1)) (by_ k hk i)
  unfold genMycielskiAdj bx by_
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv0 : ((i + 1) % k) / k = 0 := Nat.div_eq_of_lt hi1
  have hdiv1 : (k + i % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  have hmod0 : ((i + 1) % k) % k = (i + 1) % k := Nat.mod_eq_of_lt hi1
  have hmod1 : (k + i % k) % k = i % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod0, hmod1]
  exact cycleAdj_step_symm k i

lemma adj_by_bw_next (i : ℕ) : (genMycielski k 3).Adj (by_ k hk i) (bw k hk (i + 1)) := by
  show genMycielskiAdj k 3 (by_ k hk i) (bw k hk (i + 1))
  unfold genMycielskiAdj by_ bw
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv1 : (k + i % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  have hdiv2 : (2 * k + (i + 1) % k) / k = 2 := by
    rw [show 2 * k + (i + 1) % k = (i + 1) % k + k * 2 by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi1]
  have hmod1 : (k + i % k) % k = i % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hmod2 : (2 * k + (i + 1) % k) % k = (i + 1) % k := by
    rw [mul_comm 2 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod1, hmod2]
  exact cycleAdj_step k i

lemma adj_by_next_bw (i : ℕ) : (genMycielski k 3).Adj (by_ k hk (i + 1)) (bw k hk i) := by
  show genMycielskiAdj k 3 (by_ k hk (i + 1)) (bw k hk i)
  unfold genMycielskiAdj by_ bw
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv1 : (k + (i + 1) % k) / k = 1 := by
    rw [Nat.add_div_left _ (by omega : 0 < k), Nat.div_eq_of_lt hi1]
  have hdiv2 : (2 * k + i % k) / k = 2 := by
    rw [show 2 * k + i % k = i % k + k * 2 by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  have hmod1 : (k + (i + 1) % k) % k = (i + 1) % k := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi1]
  have hmod2 : (2 * k + i % k) % k = i % k := by
    rw [mul_comm 2 k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨by omega, by omega, Or.inl (by omega), ?_⟩
  rw [hmod1, hmod2]
  exact cycleAdj_step_symm k i

lemma adj_bw_az (i : ℕ) : (genMycielski k 3).Adj (bw k hk i) (az k) := by
  show genMycielskiAdj k 3 (bw k hk i) (az k)
  unfold genMycielskiAdj bw az
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hdiv2 : (2 * k + i % k) / k = 2 := by
    rw [show 2 * k + i % k = i % k + k * 2 by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi]
  refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  right; right; right
  dsimp only
  exact ⟨rfl, by omega, by omega⟩

lemma hP_step_der (i : ℕ) :
    PC3Derivable (color3System (genMycielski k 3)) 5 (hP k hk i + hP k hk (i + 1)) := by
  set G := genMycielski k 3
  set F := color3System G
  have hAu1 : PC3Derivable F 5 (uP k hk (i + 1) ^ 3 - uP k hk (i + 1)) :=
    diff_cube_sub_der G (by omega) (bx k hk (i + 1)) (az k)
  have hAv0 : PC3Derivable F 5 (vP k hk i ^ 3 - vP k hk i) :=
    diff_cube_sub_der G (by omega) (by_ k hk i) (az k)
  have hAv1 : PC3Derivable F 5 (vP k hk (i + 1) ^ 3 - vP k hk (i + 1)) :=
    diff_cube_sub_der G (by omega) (by_ k hk (i + 1)) (az k)
  have hAw0 : PC3Derivable F 5 (wP k hk i ^ 2 - 1) :=
    edge_ax_der G (by omega) (adj_bw_az k hk i)
  have hAw1 : PC3Derivable F 5 (wP k hk (i + 1) ^ 2 - 1) :=
    edge_ax_der G (by omega) (adj_bw_az k hk (i + 1))
  have hAe : PC3Derivable F 5 ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) := by
    have heq : uP k hk i - uP k hk (i + 1) = X (bx k hk i) - X (bx k hk (i + 1)) := by
      unfold uP; ring
    rw [heq]
    exact edge_ax_der G (by omega) (adj_bx_bx k hk i)
  have hA01 : PC3Derivable F 5 ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1) := by
    have heq : uP k hk i - vP k hk (i + 1) = X (bx k hk i) - X (by_ k hk (i + 1)) := by
      unfold uP vP; ring
    rw [heq]
    exact edge_ax_der G (by omega) (adj_bx_by_next k hk i)
  have hA10 : PC3Derivable F 5 ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1) := by
    have heq : uP k hk (i + 1) - vP k hk i = X (bx k hk (i + 1)) - X (by_ k hk i) := by
      unfold uP vP; ring
    rw [heq]
    exact edge_ax_der G (by omega) (adj_bx_next_by k hk i)
  have hB01 : PC3Derivable F 5 ((vP k hk i - wP k hk (i + 1)) ^ 2 - 1) := by
    have heq : vP k hk i - wP k hk (i + 1) = X (by_ k hk i) - X (bw k hk (i + 1)) := by
      unfold vP wP; ring
    rw [heq]
    exact edge_ax_der G (by omega) (adj_by_bw_next k hk i)
  have hB10 : PC3Derivable F 5 ((vP k hk (i + 1) - wP k hk i) ^ 2 - 1) := by
    have heq : vP k hk (i + 1) - wP k hk i = X (by_ k hk (i + 1)) - X (bw k hk i) := by
      unfold vP wP; ring
    rw [heq]
    exact edge_ax_der G (by omega) (adj_by_next_bw k hk i)
  have hd_w0 : (wP k hk i ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    unfold wP; have := deg_edge_ax (bw k hk i) (az k); omega
  have hd_w1 : (wP k hk (i + 1) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    unfold wP; have := deg_edge_ax (bw k hk (i + 1)) (az k); omega
  have hd_e : ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    have heq : uP k hk i - uP k hk (i + 1) = X (bx k hk i) - X (bx k hk (i + 1)) := by
      unfold uP; ring
    rw [heq]; have := deg_edge_ax (bx k hk i) (bx k hk (i + 1)); omega
  have hd_01 : ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    have heq : uP k hk i - vP k hk (i + 1) = X (bx k hk i) - X (by_ k hk (i + 1)) := by
      unfold uP vP; ring
    rw [heq]; have := deg_edge_ax (bx k hk i) (by_ k hk (i + 1)); omega
  have hd_10 : ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    have heq : uP k hk (i + 1) - vP k hk i = X (bx k hk (i + 1)) - X (by_ k hk i) := by
      unfold uP vP; ring
    rw [heq]; have := deg_edge_ax (bx k hk (i + 1)) (by_ k hk i); omega
  have hd_B01 : ((vP k hk i - wP k hk (i + 1)) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    have heq : vP k hk i - wP k hk (i + 1) = X (by_ k hk i) - X (bw k hk (i + 1)) := by
      unfold vP wP; ring
    rw [heq]; have := deg_edge_ax (by_ k hk i) (bw k hk (i + 1)); omega
  have hd_B10 : ((vP k hk (i + 1) - wP k hk i) ^ 2 - 1).totalDegree + 1 ≤ 5 := by
    have heq : vP k hk (i + 1) - wP k hk i = X (by_ k hk (i + 1)) - X (bw k hk i) := by
      unfold vP wP; ring
    rw [heq]; have := deg_edge_ax (by_ k hk (i + 1)) (bw k hk i); omega
  have ht1 : PC3Derivable F 5 (-(uP k hk (i + 1) ^ 3 - uP k hk (i + 1))) := neg_der hAu1
  have ht4 : PC3Derivable F 5
      (-(wP k hk i * (wP k hk i ^ 2 - 1)) - vP k hk (i + 1) * (wP k hk i ^ 2 - 1) -
        uP k hk i * (wP k hk i ^ 2 - 1)) :=
    sub_der (sub_der (neg_der (mul_diff_der (bw k hk i) (az k) hAw0 hd_w0))
                     (mul_diff_der (by_ k hk (i + 1)) (az k) hAw0 hd_w0))
            (mul_diff_der (bx k hk i) (az k) hAw0 hd_w0)
  have ht5 : PC3Derivable F 5
      (-(wP k hk (i + 1) * (wP k hk (i + 1) ^ 2 - 1)) - vP k hk i * (wP k hk (i + 1) ^ 2 - 1) -
        uP k hk (i + 1) * (wP k hk (i + 1) ^ 2 - 1)) :=
    sub_der (sub_der (neg_der (mul_diff_der (bw k hk (i + 1)) (az k) hAw1 hd_w1))
                     (mul_diff_der (by_ k hk i) (az k) hAw1 hd_w1))
            (mul_diff_der (bx k hk (i + 1)) (az k) hAw1 hd_w1)
  have ht6 : PC3Derivable F 5
      (vP k hk (i + 1) * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) +
        vP k hk i * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1) +
        uP k hk (i + 1) * ((uP k hk i - uP k hk (i + 1)) ^ 2 - 1)) :=
    PC3Derivable.add
      (PC3Derivable.add (mul_diff_der (by_ k hk (i + 1)) (az k) hAe hd_e)
                        (mul_diff_der (by_ k hk i) (az k) hAe hd_e))
      (mul_diff_der (bx k hk (i + 1)) (az k) hAe hd_e)
  have ht7 : PC3Derivable F 5
      (-(wP k hk i * ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1)) -
        vP k hk (i + 1) * ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1) -
        uP k hk (i + 1) * ((uP k hk i - vP k hk (i + 1)) ^ 2 - 1)) :=
    sub_der (sub_der (neg_der (mul_diff_der (bw k hk i) (az k) hA01 hd_01))
                     (mul_diff_der (by_ k hk (i + 1)) (az k) hA01 hd_01))
            (mul_diff_der (bx k hk (i + 1)) (az k) hA01 hd_01)
  have ht8 : PC3Derivable F 5
      (-(wP k hk (i + 1) * ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1)) -
        vP k hk i * ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1) -
        uP k hk i * ((uP k hk (i + 1) - vP k hk i) ^ 2 - 1)) :=
    sub_der (sub_der (neg_der (mul_diff_der (bw k hk (i + 1)) (az k) hA10 hd_10))
                     (mul_diff_der (by_ k hk i) (az k) hA10 hd_10))
            (mul_diff_der (bx k hk i) (az k) hA10 hd_10)
  have ht9 : PC3Derivable F 5
      (wP k hk (i + 1) * ((vP k hk i - wP k hk (i + 1)) ^ 2 - 1) +
        uP k hk (i + 1) * ((vP k hk i - wP k hk (i + 1)) ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bw k hk (i + 1)) (az k) hB01 hd_B01)
                     (mul_diff_der (bx k hk (i + 1)) (az k) hB01 hd_B01)
  have ht10 : PC3Derivable F 5
      (wP k hk i * ((vP k hk (i + 1) - wP k hk i) ^ 2 - 1) +
        uP k hk i * ((vP k hk (i + 1) - wP k hk i) ^ 2 - 1)) :=
    PC3Derivable.add (mul_diff_der (bw k hk i) (az k) hB10 hd_B10)
                     (mul_diff_der (bx k hk i) (az k) hB10 hd_B10)
  have hall :=
    PC3Derivable.add
      (PC3Derivable.add
        (PC3Derivable.add
          (PC3Derivable.add
            (PC3Derivable.add
              (PC3Derivable.add
                (PC3Derivable.add
                  (PC3Derivable.add (PC3Derivable.add ht1 hAv0) hAv1)
                  ht4) ht5) ht6) ht7) ht8) ht9) ht10
  have hid := local_step_id
    (uP k hk i) (uP k hk (i + 1)) (vP k hk i) (vP k hk (i + 1)) (wP k hk i) (wP k hk (i + 1))
  change PC3Derivable F 5 (hP k hk i + hP k hk (i + 1))
  unfold hP
  rw [hid]
  exact hall

lemma alt_sum_telescope {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (-1 : R) ^ i * (f i + f (i + 1)) =
      if n = 0 then 0 else f 0 + (-1 : R) ^ (n - 1) * f n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hpow : (-1 : R) ^ (m' + 1) = -((-1 : R) ^ m') := by rw [pow_succ]; ring
      rw [hpow]
      ring

lemma hP_mod_k : hP k hk k = hP k hk 0 := by
  have hbx : bx k hk k = bx k hk 0 := by unfold bx; simp
  have hby : by_ k hk k = by_ k hk 0 := by unfold by_; simp
  have hbw : bw k hk k = bw k hk 0 := by unfold bw; simp
  unfold hP uP vP wP
  rw [hbx, hby, hbw]

include hk in
lemma refutable_gm3 (hko : k % 2 = 1) :
    PC3Refutable (color3System (genMycielski k 3)) 5 := by
  set G := genMycielski k 3
  set F := color3System G
  set u : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) := uP k hk 0
  set v : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) := vP k hk 0
  set w : MvPolynomial (Fin (3 * k + 1)) (ZMod 3) := wP k hk 0
  have hsum_der : PC3Derivable F 5
      (∑ i ∈ Finset.range k, ((-1 : ZMod 3) ^ i) • (hP k hk i + hP k hk (i + 1))) :=
    sum_der k _ (fun i _ => PC3Derivable.smul _ (hP_step_der k hk i))
  have hsmul_eq : ∀ i, ((-1 : ZMod 3) ^ i) • (hP k hk i + hP k hk (i + 1)) =
      (-1 : MvPolynomial (Fin (3 * k + 1)) (ZMod 3)) ^ i * (hP k hk i + hP k hk (i + 1)) := by
    intro i
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  simp_rw [hsmul_eq] at hsum_der
  have hsum := alt_sum_telescope (hP k hk) k
  have hk0 : k ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => (hk0 h).elim)] at hsum
  have heven : Even (k - 1) := by
    refine ⟨(k - 1) / 2, ?_⟩
    omega
  rw [heven.neg_one_pow, one_mul, hP_mod_k k hk] at hsum
  rw [hsum] at hsum_der
  have hh0 : PC3Derivable F 5 (hP k hk 0) := by
    have h2 : hP k hk 0 = (2 : ZMod 3) • (hP k hk 0 + hP k hk 0) := by
      rw [← two_smul (ZMod 3), smul_smul]
      have h4 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [h4, one_smul]
    rw [h2]
    exact PC3Derivable.smul (2 : ZMod 3) hsum_der
  have hu3 : PC3Derivable F 5 (u ^ 3 - u) :=
    diff_cube_sub_der G (by omega) (bx k hk 0) (az k)
  have hv3 : PC3Derivable F 5 (v ^ 3 - v) :=
    diff_cube_sub_der G (by omega) (by_ k hk 0) (az k)
  have hw2 : PC3Derivable F 5 (w ^ 2 - 1) :=
    edge_ax_der G (by omega) (adj_bw_az k hk 0)
  have hdu : u.totalDegree ≤ 1 := deg_X_sub_X (bx k hk 0) (az k)
  have hdv : v.totalDegree ≤ 1 := deg_X_sub_X (by_ k hk 0) (az k)
  have hdw : w.totalDegree ≤ 1 := deg_X_sub_X (bw k hk 0) (az k)
  have hdu2 : (u ^ 2).totalDegree ≤ 2 := deg_diff_sq (bx k hk 0) (az k)
  have hdv2 : (v ^ 2).totalDegree ≤ 2 := deg_diff_sq (by_ k hk 0) (az k)
  have hdu3 : (u ^ 3 - u).totalDegree ≤ 3 := deg_diff_cube_sub (bx k hk 0) (az k)
  have hdv3 : (v ^ 3 - v).totalDegree ≤ 3 := deg_diff_cube_sub (by_ k hk 0) (az k)
  have hdw2 : (w ^ 2 - 1).totalDegree ≤ 2 := deg_edge_ax (bw k hk 0) (az k)
  have hdh0 : (hP k hk 0).totalDegree ≤ 3 := deg_h3 (bx k hk 0) (by_ k hk 0) (bw k hk 0) (az k)
  have hq1 : PC3Derivable F 5 (u ^ 2 + u * v - u ^ 2 * v ^ 2) := by
    have hid : u ^ 2 + u * v - u ^ 2 * v ^ 2 =
        u * hP k hk 0 + w * (u ^ 3 - u) - v * (u ^ 3 - u) := by
      change u ^ 2 + u * v - u ^ 2 * v ^ 2 =
        u * (u + w - u ^ 2 * w + u ^ 2 * v - u * v ^ 2) + w * (u ^ 3 - u) - v * (u ^ 3 - u)
      ring
    rw [hid]
    exact sub_der
      (PC3Derivable.add
        (mul_diff_der (bx k hk 0) (az k) hh0 (by omega))
        (mul_diff_der (bw k hk 0) (az k) hu3 (by omega)))
      (mul_diff_der (by_ k hk 0) (az k) hu3 (by omega))
  have hdq1 : (u ^ 2 + u * v - u ^ 2 * v ^ 2).totalDegree ≤ 4 := by
    have h1 : (u * v).totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h2 : (u ^ 2 * v ^ 2).totalDegree ≤ 4 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h3 : (u ^ 2 + u * v).totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
  have hv_u3 : PC3Derivable F 5 (v * (u ^ 3 - u)) :=
    mul_diff_der (by_ k hk 0) (az k) hu3 (by omega)
  have hdv_u3 : (v * (u ^ 3 - u)).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hv2_u3 : PC3Derivable F 5 (v ^ 2 * (u ^ 3 - u)) := by
    have heq : v ^ 2 * (u ^ 3 - u) = v * (v * (u ^ 3 - u)) := by ring
    rw [heq]
    exact mul_diff_der (by_ k hk 0) (az k) hv_u3 (by omega)
  have hq2 : PC3Derivable F 5 (u + u ^ 2 * v - u * v ^ 2) := by
    have hid : u + u ^ 2 * v - u * v ^ 2 =
        u * (u ^ 2 + u * v - u ^ 2 * v ^ 2) - (u ^ 3 - u) + v ^ 2 * (u ^ 3 - u) := by ring
    rw [hid]
    exact PC3Derivable.add
      (sub_der (mul_diff_der (bx k hk 0) (az k) hq1 (by omega)) hu3)
      hv2_u3
  have hw_1mu2 : PC3Derivable F 5 (w - u ^ 2 * w) := by
    have hid : w - u ^ 2 * w = hP k hk 0 - (u + u ^ 2 * v - u * v ^ 2) := by
      change w - u ^ 2 * w =
        (u + w - u ^ 2 * w + u ^ 2 * v - u * v ^ 2) - (u + u ^ 2 * v - u * v ^ 2)
      ring
    rw [hid]
    exact sub_der hh0 hq2
  have hdw_1mu2 : (w - u ^ 2 * w).totalDegree ≤ 3 := by
    have h1 : (u ^ 2 * w).totalDegree ≤ 3 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
  have hu_w2 : PC3Derivable F 5 (u * (w ^ 2 - 1)) :=
    mul_diff_der (bx k hk 0) (az k) hw2 (by omega)
  have hdu_w2 : (u * (w ^ 2 - 1)).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hu2_w2 : PC3Derivable F 5 (u ^ 2 * (w ^ 2 - 1)) := by
    have heq : u ^ 2 * (w ^ 2 - 1) = u * (u * (w ^ 2 - 1)) := by ring
    rw [heq]
    exact mul_diff_der (bx k hk 0) (az k) hu_w2 (by omega)
  have h1mu2 : PC3Derivable F 5 (1 - u ^ 2) := by
    have hid : 1 - u ^ 2 = w * (w - u ^ 2 * w) - (w ^ 2 - 1) + u ^ 2 * (w ^ 2 - 1) := by ring
    rw [hid]
    exact PC3Derivable.add
      (sub_der (mul_diff_der (bw k hk 0) (az k) hw_1mu2 (by omega)) hw2)
      hu2_w2
  have hd1mu2 : (1 - u ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (by simp [hdu2])
  have hq3 : PC3Derivable F 5 (u + v - u * v ^ 2) := by
    have hid : u + v - u * v ^ 2 = (u + u ^ 2 * v - u * v ^ 2) + v * (1 - u ^ 2) := by ring
    rw [hid]
    exact PC3Derivable.add hq2 (mul_diff_der (by_ k hk 0) (az k) h1mu2 (by omega))
  have hdq3 : (u + v - u * v ^ 2).totalDegree ≤ 3 := by
    have h1 : (u + v).totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (by omega)
    have h2 : (u * v ^ 2).totalDegree ≤ 3 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
  have hv2 : PC3Derivable F 5 (v ^ 2) := by
    have hid : v ^ 2 = v * (u + v - u * v ^ 2) + u * (v ^ 3 - v) := by ring
    rw [hid]
    exact PC3Derivable.add
      (mul_diff_der (by_ k hk 0) (az k) hq3 (by omega))
      (mul_diff_der (bx k hk 0) (az k) hv3 (by omega))
  have hv0 : PC3Derivable F 5 v := by
    have hid : v = v * v ^ 2 - (v ^ 3 - v) := by ring
    rw [hid]
    exact sub_der (mul_diff_der (by_ k hk 0) (az k) hv2 (by omega)) hv3
  have hu0 : PC3Derivable F 5 u := by
    have hid : u = (u + v - u * v ^ 2) - v + u * v ^ 2 := by ring
    rw [hid]
    exact PC3Derivable.add (sub_der hq3 hv0) (mul_diff_der (bx k hk 0) (az k) hv2 (by omega))
  have h1 : PC3Derivable F 5 (1 : MvPolynomial (Fin (3 * k + 1)) (ZMod 3)) := by
    have hid : (1 : MvPolynomial (Fin (3 * k + 1)) (ZMod 3)) = (1 - u ^ 2) + u * u := by ring
    rw [hid]
    exact PC3Derivable.add h1mu2 (mul_diff_der (bx k hk 0) (az k) hu0 (by omega))
  exact h1

end GM3

end PEqualNP.Outside.L_pcx_754

theorem PEqualNP.Outside.L_pcx_754 :
  PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 7 3)) 5 := by
  exact PEqualNP.Outside.L_pcx_754.refutable_gm3 7 (by decide) (by decide)
