import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2284

open Finset

def sg (b : Bool) : ℤ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_sq' (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]
lemma sg_xor (a b : Bool) : sg (Bool.xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]
lemma sg_mul_eq (a b : Bool) : sg a * sg b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [sg]
lemma sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by cases a <;> cases b <;> simp_all [sg]
lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
lemma sg_ne_zero (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]
lemma sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

lemma sum_sg_mul {n : ℕ} (a b : Fin n → Bool) :
    ∑ i, sg (a i) * sg (b i) = 2 * ((univ.filter fun i => a i = b i).card : ℤ) - n := by
  simp only [sg_mul_eq]
  rw [Finset.sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => a i = b i)
  simp only [card_univ, Fintype.card_fin] at h
  have h2 := congrArg (Nat.cast (R := ℤ)) h
  push_cast at h2
  linarith

lemma sum_sg_mul_ne {n : ℕ} (a b : Fin n → Bool) :
    ∑ i, sg (a i) * sg (b i) = n - 2 * ((univ.filter fun i => a i ≠ b i).card : ℤ) := by
  rw [sum_sg_mul]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => a i = b i)
  simp only [card_univ, Fintype.card_fin] at h
  have h2 := congrArg (Nat.cast (R := ℤ)) h
  push_cast at h2
  linarith

section
variable {n t : ℕ} (H : Fin n → Fin n → Bool)

def RowOrth : Prop := ∀ i j : Fin n, i ≠ j → ∑ c, sg (H i c) * sg (H j c) = 0

lemma row_key (hR : RowOrth H) (i j : Fin n) :
    ∑ c, sg (H i c) * sg (H j c) = if i = j then (n : ℤ) else 0 := by
  split_ifs with hij
  · subst hij; simp [sg_sq]
  · exact hR i j hij

lemma parseval (hR : RowOrth H) (f : Fin n → ℤ) :
    ∑ c, (∑ i, f i * sg (H i c)) ^ 2 = n * ∑ i, f i ^ 2 := by
  calc ∑ c, (∑ i, f i * sg (H i c)) ^ 2
      = ∑ c, ∑ i, ∑ j, f i * f j * (sg (H i c) * sg (H j c)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, f i * f j * ∑ c, sg (H i c) * sg (H j c) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = n * ∑ i, f i ^ 2 := by
        simp only [row_key H hR, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring

abbrev Bank (n t : ℕ) := (Fin n → Fin t × Bool) × (Fin t → Fin n → Bool)

def A (P : Bank n t) (l : Fin t) (c : Fin n) : ℤ := ∑ i, sg (P.2 l i) * sg (H i c)

def e (P : Bank n t) (l : Fin t) (c : Fin n) : ℤ := if (P.1 c).1 = l then sg (P.1 c).2 else 0

def Sharp (s : ℕ) (P : Bank n t) : Prop :=
  2 * (∑ c : Fin n, (univ.filter (fun i : Fin n =>
    Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card) = n * (n + t * s)

lemma sumA_sq (hR : RowOrth H) (P : Bank n t) (l : Fin t) :
    ∑ c, A H P l c ^ 2 = (n : ℤ) * n := by
  unfold A
  rw [parseval H hR]
  simp [sg_sq']

lemma corr_eq (P : Bank n t) (c : Fin n) :
    ∑ i, sg (Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2) * sg (H i c) = sg (P.1 c).2 * A H P (P.1 c).1 c := by
  unfold A
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sg_xor]; ring

lemma e_sq_sum (P : Bank n t) (c : Fin n) : ∑ l, e P l c ^ 2 = 1 := by
  unfold e
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_ite_eq]; simp [sg_sq']

lemma Ae_sum (P : Bank n t) (c : Fin n) :
    ∑ l, A H P l c * e P l c = sg (P.1 c).2 * A H P (P.1 c).1 c := by
  unfold e
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]; simp [mul_comm]

lemma sharp_iff (hR : RowOrth H) {s : ℕ} (ht : 0 < t) (hs : 0 < s) (hn : n = t * s ^ 2)
    (P : Bank n t) :
    Sharp H s P ↔ ∀ l c, A H P l c = (t * s : ℤ) * e P l c := by
  set m : ℤ := (t * s : ℤ) with hm
  have hmpos : 0 < m := by positivity

  have hcorr : ∀ c, sg (P.1 c).2 * A H P (P.1 c).1 c =
      2 * ((univ.filter (fun i : Fin n =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card : ℤ) - n := by
    intro c
    rw [← corr_eq, sum_sg_mul]
  have htot : ∑ c, ∑ l, (A H P l c - m * e P l c) ^ 2 =
      (t : ℤ) * (n * n) - 2 * m * ∑ c, sg (P.1 c).2 * A H P (P.1 c).1 c + m ^ 2 * n := by
    have : ∀ c, ∑ l, (A H P l c - m * e P l c) ^ 2 =
        ∑ l, A H P l c ^ 2 - 2 * m * (sg (P.1 c).2 * A H P (P.1 c).1 c) + m ^ 2 := by
      intro c
      have h1 : ∑ l, (A H P l c - m * e P l c) ^ 2 =
          ∑ l, A H P l c ^ 2 - 2 * m * ∑ l, A H P l c * e P l c + m ^ 2 * ∑ l, e P l c ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        ring
      rw [h1, Ae_sum, e_sq_sum]; ring
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_comm, ← Finset.mul_sum]
    simp only [sumA_sq H hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hkey : (t : ℤ) * (n * n) = m ^ 2 * n := by
    rw [hm, hn]; push_cast; ring
  have hsum : ∑ c, sg (P.1 c).2 * A H P (P.1 c).1 c =
      2 * ((∑ c : Fin n, (univ.filter (fun i : Fin n =>
        Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card : ℕ) : ℤ) - n * n := by
    rw [Finset.sum_congr rfl fun c _ => hcorr c, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  have hsharp : Sharp H s P ↔ ∑ c, sg (P.1 c).2 * A H P (P.1 c).1 c = n * m := by
    unfold Sharp
    rw [hsum]
    constructor
    · intro h
      have h' := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at h' ⊢
      rw [h', hm]; ring
    · intro h
      have h' : ((2 * (∑ c : Fin n, (univ.filter (fun i : Fin n =>
          Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c)).card) : ℕ) : ℤ) =
          ((n * (n + t * s) : ℕ) : ℤ) := by
        push_cast; push_cast at h; rw [hm] at h; linarith
      exact_mod_cast h'
  rw [hsharp]
  constructor
  · intro h
    have h0 : ∑ c, ∑ l, (A H P l c - m * e P l c) ^ 2 = 0 := by
      rw [htot, h]; linear_combination hkey
    intro l c
    have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      Finset.sum_nonneg (fun l _ => sq_nonneg (A H P l c - m * e P l c)))).1 h0 c (mem_univ _)
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      sq_nonneg (A H P l c - m * e P l c))).1 hc l (mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hl
    linarith
  · intro h
    have h0 : ∑ c, ∑ l, (A H P l c - m * e P l c) ^ 2 = 0 := by
      simp [h]
    rw [htot] at h0
    have : 2 * m * (∑ c, sg (P.1 c).2 * A H P (P.1 c).1 c - n * m) = 0 := by
      linear_combination (-1 : ℤ) * h0 + hkey
    rcases mul_eq_zero.1 this with h1 | h1
    · omega
    · linarith

end

section erase
variable {n t : ℕ} (H : Fin n → Fin n → Bool)

def Fs (P Q : Bank n t) (l : Fin t) : Finset (Fin n) := univ.filter fun i => Q.2 l i ≠ P.2 l i

def T (P : Bank n t) (E : Finset (Fin n)) (l : Fin t) (c : Fin n) : ℤ :=
  ∑ i ∈ E, sg (P.2 l i) * sg (H i c)

lemma sg_ne {a b : Bool} (h : a ≠ b) : sg a = - sg b := by
  cases a <;> cases b <;> simp_all [sg]

lemma diffA (P Q : Bank n t) (l : Fin t) (c : Fin n) :
    A H Q l c - A H P l c = ∑ i, (sg (Q.2 l i) - sg (P.2 l i)) * sg (H i c) := by
  unfold A; rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; ring

lemma dsq (a b : Bool) : (sg a - sg b) ^ 2 = if a ≠ b then 4 else 0 := by
  cases a <;> cases b <;> norm_num [sg]

lemma dabs (a b : Bool) : |sg a - sg b| = if a ≠ b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sg]

lemma diff_parseval (hR : RowOrth H) (P Q : Bank n t) (l : Fin t) :
    ∑ c, (A H Q l c - A H P l c) ^ 2 = n * (4 * ((Fs P Q l).card : ℤ)) := by
  simp_rw [diffA]
  rw [parseval H hR]
  congr 1
  simp only [dsq]
  rw [Finset.sum_ite]
  simp [Fs, mul_comm]

lemma diff_abs (P Q : Bank n t) (l : Fin t) (c : Fin n) :
    |A H Q l c - A H P l c| ≤ 2 * ((Fs P Q l).card : ℤ) := by
  rw [diffA]
  calc |∑ i, (sg (Q.2 l i) - sg (P.2 l i)) * sg (H i c)|
      ≤ ∑ i, |(sg (Q.2 l i) - sg (P.2 l i)) * sg (H i c)| := abs_sum_le_sum_abs _ _
    _ = ∑ i, |sg (Q.2 l i) - sg (P.2 l i)| := by simp [abs_mul, sg_abs]
    _ = 2 * ((Fs P Q l).card : ℤ) := by
        simp only [dabs]
        rw [Finset.sum_ite]
        simp [Fs, mul_comm]

lemma snd_eq_of_empty {P Q : Bank n t} {l : Fin t} (h : Fs P Q l = ∅) (i : Fin n) :
    Q.2 l i = P.2 l i := by
  by_contra hne
  have : i ∈ Fs P Q l := by simp [Fs, hne]
  simp [h] at this

lemma diff_zero_of_empty {P Q : Bank n t} {l : Fin t} (h : Fs P Q l = ∅) (c : Fin n) :
    A H Q l c - A H P l c = 0 := by
  unfold A
  rw [sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [snd_eq_of_empty h i]

lemma Fs_sub {P Q : Bank n t} {E : Finset (Fin n)} (hQ2 : ∀ l i, i ∉ E → Q.2 l i = P.2 l i)
    (l : Fin t) : Fs P Q l ⊆ E := by
  intro i hi
  simp only [Fs, mem_filter, mem_univ, true_and] at hi
  by_contra h
  exact hi (hQ2 l i h)

lemma diff_E {P Q : Bank n t} {E : Finset (Fin n)} (hQ2 : ∀ l i, i ∉ E → Q.2 l i = P.2 l i)
    {l : Fin t} (hF : Fs P Q l = E) (c : Fin n) :
    A H Q l c - A H P l c = -2 * T H P E l c := by
  rw [diffA]
  have : ∀ i, (sg (Q.2 l i) - sg (P.2 l i)) * sg (H i c) =
      if i ∈ E then -2 * (sg (P.2 l i) * sg (H i c)) else 0 := by
    intro i
    split_ifs with hi
    · have : i ∈ Fs P Q l := hF ▸ hi
      simp only [Fs, mem_filter, mem_univ, true_and] at this
      rw [sg_ne this]; ring
    · rw [hQ2 l i hi]; ring
  rw [sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, univ_inter, T, mul_sum]

def e' (lab : Fin t × Bool) (l : Fin t) : ℤ := if lab.1 = l then sg lab.2 else 0

lemma e_eq (P : Bank n t) (l : Fin t) (c : Fin n) : e P l c = e' (P.1 c) l := rfl

lemma e'_cases (lab : Fin t × Bool) (l : Fin t) : e' lab l = 0 ∨ e' lab l = 1 ∨ e' lab l = -1 := by
  unfold e'; split_ifs
  · cases lab.2 <;> simp [sg]
  · simp

lemma e_mul_le (P : Bank n t) (l : Fin t) (c : Fin n) (b : Bool) : e P l c * sg b ≤ 1 := by
  rcases e'_cases (P.1 c) l with h | h | h <;> rw [e_eq, h] <;> cases b <;> simp [sg]

lemma eq_of_snd {m : ℤ} (hm : m ≠ 0) {P Q : Bank n t}
    (hP : ∀ l c, A H P l c = m * e P l c) (hQ : ∀ l c, A H Q l c = m * e Q l c)
    (h2 : Q.2 = P.2) : Q = P := by
  have hA : ∀ l c, A H Q l c = A H P l c := by intro l c; simp [A, h2]
  have he : ∀ l c, e Q l c = e P l c := fun l c => by
    have := hA l c; rw [hP, hQ] at this; exact mul_left_cancel₀ hm this
  refine Prod.ext (funext fun c => ?_) h2
  have h := he (Q.1 c).1 c
  simp only [e, ite_true] at h
  split_ifs at h with hg
  · exact Prod.ext hg.symm (sg_inj h)
  · exact absurd h (sg_ne_zero _)

lemma group_card (hR : RowOrth H) {m : ℤ} {P : Bank n t}
    (hP : ∀ l c, A H P l c = m * e P l c) (l : Fin t) :
    (∑ c, (if (P.1 c).1 = l then (1 : ℤ) else 0)) * m ^ 2 = n * n := by
  rw [← sumA_sq H hR P l, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [hP]; unfold e; split_ifs
  · rw [mul_pow, sg_sq']; ring
  · simp

lemma groupD (hR : RowOrth H) {m : ℤ} (hm : m ≠ 0) {P Q : Bank n t} {D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = m * e P l c) (hQ : ∀ l c, A H Q l c = m * e Q l c)
    (hQ1 : ∀ c, c ∉ D → Q.1 c = P.1 c) (l : Fin t) :
    ∑ c ∈ D, (if (P.1 c).1 = l then (1 : ℤ) else 0) =
      ∑ c ∈ D, (if (Q.1 c).1 = l then (1 : ℤ) else 0) := by
  have h1 := group_card H hR hP l
  have h2 := group_card H hR hQ l
  have h3 : ∑ c, (if (P.1 c).1 = l then (1 : ℤ) else 0) =
      ∑ c, (if (Q.1 c).1 = l then (1 : ℤ) else 0) :=
    mul_right_cancel₀ (pow_ne_zero 2 hm) (h1.trans h2.symm)
  rw [← sum_add_sum_compl D, ← sum_add_sum_compl D (fun c => if (Q.1 c).1 = l then (1 : ℤ) else 0)] at h3
  have h4 : ∑ c ∈ Dᶜ, (if (P.1 c).1 = l then (1 : ℤ) else 0) =
      ∑ c ∈ Dᶜ, (if (Q.1 c).1 = l then (1 : ℤ) else 0) := by
    refine sum_congr rfl fun c hc => ?_
    rw [hQ1 c (by simpa using hc)]
  linarith

lemma const_of_sq (E : Finset (Fin n)) (x : Fin n → ℤ) (hx : ∀ i ∈ E, x i = 1 ∨ x i = -1)
    (h : (∑ i ∈ E, x i) ^ 2 = (E.card : ℤ) ^ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∑ i ∈ E, x i = ε * E.card ∧ ∀ i ∈ E, x i = ε := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).1 h with h1 | h1
  · refine ⟨1, Or.inl rfl, by rw [h1]; ring, ?_⟩
    have hle : ∀ i ∈ E, x i ≤ 1 := by intro i hi; rcases hx i hi with h | h <;> omega
    have : ∑ i ∈ E, x i = ∑ i ∈ E, (1 : ℤ) := by simp [h1]
    exact (Finset.sum_eq_sum_iff_of_le hle).1 this
  · refine ⟨-1, Or.inr rfl, by rw [h1]; ring, ?_⟩
    have hle : ∀ i ∈ E, (-1 : ℤ) ≤ x i := by intro i hi; rcases hx i hi with h | h <;> omega
    have : ∑ i ∈ E, (-1 : ℤ) = ∑ i ∈ E, x i := by simp [h1]
    intro i hi; exact ((Finset.sum_eq_sum_iff_of_le hle).1 this i hi).symm

lemma sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma full (hR : RowOrth H) {m : ℤ} {P Q : Bank n t} {E D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = m * e P l c) (hQ : ∀ l c, A H Q l c = m * e Q l c)
    (hQ2 : ∀ l i, i ∉ E → Q.2 l i = P.2 l i) (hQ1 : ∀ c, c ∉ D → Q.1 c = P.1 c)
    (hEq : (E.card : ℤ) * D.card = n) (hn : 0 < n) (l : Fin t) (hl : (Fs P Q l).Nonempty) :
    Fs P Q l = E ∧ ∀ c ∈ D, (A H Q l c - A H P l c) ^ 2 = 4 * (E.card : ℤ) ^ 2 := by
  set B := fun c => A H Q l c - A H P l c with hB
  have hoff : ∀ c, c ∉ D → B c = 0 := by
    intro c hc
    simp only [hB, hP, hQ, e, hQ1 c hc]; ring
  have hsum : ∑ c ∈ D, B c ^ 2 = n * (4 * ((Fs P Q l).card : ℤ)) := by
    rw [← diff_parseval H hR P Q l]
    refine Finset.sum_subset (subset_univ D) fun c _ hc => ?_
    simp [hoff c hc]
  set f : ℤ := ((Fs P Q l).card : ℤ) with hf
  have hfpos : 0 < f := by rw [hf]; exact_mod_cast hl.card_pos
  have hfE : f ≤ E.card := by rw [hf]; exact_mod_cast card_le_card (Fs_sub hQ2 l)
  have hle : ∀ c, B c ^ 2 ≤ 4 * f ^ 2 := by
    intro c
    have := diff_abs H P Q l c
    have h2 : B c ^ 2 ≤ (2 * f) ^ 2 := sq_le_sq' (by rw [abs_le] at this; linarith)
      (by rw [abs_le] at this; linarith)
    linarith
  have hsle : ∑ c ∈ D, B c ^ 2 ≤ D.card * (4 * f ^ 2) := by
    calc ∑ c ∈ D, B c ^ 2 ≤ ∑ c ∈ D, 4 * f ^ 2 := sum_le_sum fun c _ => hle c
      _ = D.card * (4 * f ^ 2) := by simp
  have hD0 : (0 : ℤ) ≤ D.card := by positivity
  have hEf : (E.card : ℤ) = f := by
    have h1 : (n : ℤ) * (4 * f) ≤ D.card * (4 * f ^ 2) := hsum ▸ hsle
    rw [← hEq] at h1
    have h2 : (E.card : ℤ) * D.card ≤ D.card * f := by nlinarith
    have hDpos : (0 : ℤ) < D.card := by
      rcases hD0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hEq; simp at hEq; omega
    have : (E.card : ℤ) ≤ f := by nlinarith
    linarith
  have hFE : Fs P Q l = E := by
    apply Finset.eq_of_subset_of_card_le (Fs_sub hQ2 l)
    have : (E.card : ℤ) ≤ ((Fs P Q l).card : ℤ) := by rw [← hf]; linarith
    exact_mod_cast this
  refine ⟨hFE, ?_⟩
  have hz : ∑ c ∈ D, (4 * (E.card : ℤ) ^ 2 - B c ^ 2) = 0 := by
    rw [sum_sub_distrib, hsum]; simp only [sum_const, nsmul_eq_mul]
    rw [← hEq, hEf]; ring
  intro c hc
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
    have := hle c; rw [← hEf] at this; linarith)).1 hz c hc
  simp only [hB] at this
  linarith

lemma pair_logic {t : ℕ} (j k p q : Fin t) (hjk : j ≠ k) (a b : Bool)
    (hj : ((if q = j then sg b else 0) - (if p = j then sg a else 0)) ^ 2 = 1)
    (hk : ((if q = k then sg b else 0) - (if p = k then sg a else 0)) ^ 2 = 1) :
    (p = j ∧ q = k) ∨ (p = k ∧ q = j) := by
  have hs : ∀ x : Bool, sg x = 1 ∨ sg x = -1 := fun x => by cases x <;> simp [sg]
  rcases hs a with ha | ha <;> rcases hs b with hb | hb <;> rw [ha, hb] at hj hk <;>
  split_ifs at hj hk
  all_goals (try norm_num at hj)
  all_goals (try norm_num at hk)
  all_goals (subst_vars; simp_all)

end erase

section nec
variable {n t : ℕ} (H : Fin n → Fin n → Bool)

lemma cancel4 {E x : ℤ} (hE : 0 < E) (h : (2 * E) ^ 2 * x = 4 * E ^ 2) : x = 1 := by
  have : 4 * E ^ 2 * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exfalso; have : 0 < 4 * E ^ 2 := by positivity
    linarith
  · linarith

lemma pos_sq_eq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).1 h with h | h
  · exact h
  · linarith

lemma nec (hR : RowOrth H) {s : ℕ} (ht : 0 < t) (hs : 0 < s) (hn : n = t * s ^ 2)
    {P Q : Bank n t} {E D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = (t * s : ℤ) * e P l c) (hQ : ∀ l c, A H Q l c = (t * s : ℤ) * e Q l c)
    (hQ2 : ∀ l i, i ∉ E → Q.2 l i = P.2 l i) (hQ1 : ∀ c, c ∉ D → Q.1 c = P.1 c)
    (hne : Q ≠ P) (hEq : E.card * D.card = n) :
    (∀ c ∈ D, ∀ i ∈ E, sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 = sg (H i c)) ∧
    (∀ l, (Fs P Q l).Nonempty ↔ ∃ c ∈ D, (P.1 c).1 = l) ∧
    (∀ l, (Fs P Q l).Nonempty → Fs P Q l = E) ∧
    ((E.card = t * s ∧ D.card = s ∧ ∃ j, ∀ c ∈ D, (P.1 c).1 = j) ∨
     (2 * E.card = t * s ∧ D.card = 2 * s ∧ ∃ j k : Fin t, j ≠ k ∧
      (D.filter (fun c => (P.1 c).1 = j)).card = s ∧
      (D.filter (fun c => (P.1 c).1 = k)).card = s ∧
      ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b)) := by
  set m : ℤ := (t * s : ℤ) with hm
  have hmpos : 0 < m := by positivity
  have hn0 : 0 < n := by rw [hn]; positivity
  have hEqZ : (E.card : ℤ) * D.card = n := by exact_mod_cast hEq
  have hnZ : (n : ℤ) = t * s ^ 2 := by exact_mod_cast hn
  have hE0 : 0 < E.card := Nat.pos_of_ne_zero (fun h => by rw [h] at hEq; omega)
  have hD0 : 0 < D.card := Nat.pos_of_ne_zero (fun h => by rw [h] at hEq; omega)
  have hEpos : (0 : ℤ) < E.card := by exact_mod_cast hE0
  have hDpos : (0 : ℤ) < D.card := by exact_mod_cast hD0
  have hfull := full H hR hP hQ hQ2 hQ1 hEqZ hn0
  have hB : ∀ l c, A H Q l c - A H P l c = m * (e Q l c - e P l c) := by
    intro l c; rw [hP, hQ]; ring
  have hact_of_ne : ∀ l c, e Q l c ≠ e P l c → (Fs P Q l).Nonempty := by
    intro l c hlc
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := diff_zero_of_empty H h c
    rw [hB] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact hlc (by linarith)
  obtain ⟨l0, hl0⟩ : ∃ l, (Fs P Q l).Nonempty := by
    by_contra h
    push_neg at h
    apply hne
    apply eq_of_snd H hmpos.ne' hP hQ
    funext l i
    exact snd_eq_of_empty (h l) i
  have hE2pos : (0 : ℤ) < 4 * (E.card : ℤ) ^ 2 := by positivity
  have hdsq : ∀ l, (Fs P Q l).Nonempty → ∀ c ∈ D,
      m ^ 2 * (e Q l c - e P l c) ^ 2 = 4 * (E.card : ℤ) ^ 2 := by
    intro l hl c hc
    rw [← (hfull l hl).2 c hc, hB]; ring
  have hlabne : ∀ c ∈ D, Q.1 c ≠ P.1 c := by
    intro c hc h
    have := hdsq l0 hl0 c hc
    simp only [e, h, sub_self] at this
    linarith
  have hgP_act : ∀ c ∈ D, (Fs P Q (P.1 c).1).Nonempty := by
    intro c hc
    apply hact_of_ne _ c
    simp only [e, ite_true]
    split_ifs with hg
    · intro hσ
      exact hlabne c hc (Prod.ext hg (sg_inj hσ))
    · exact (sg_ne_zero _).symm
  have hN3 : ∀ c ∈ D, ∀ i ∈ E, sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 = sg (H i c) := by
    intro c hc
    have hact := hgP_act c hc
    have hFE := (hfull _ hact).1
    have hsq := (hfull _ hact).2 c hc
    rw [diff_E H hQ2 hFE c] at hsq
    have hdm := hB (P.1 c).1 c
    rw [diff_E H hQ2 hFE c] at hdm
    have hePl : e P (P.1 c).1 c = sg (P.1 c).2 := by simp [e]
    rw [hePl] at hdm
    have hσsq : sg (P.1 c).2 * sg (P.1 c).2 = 1 := sg_sq _
    let x := fun i => sg (P.2 (P.1 c).1 i) * sg (H i c) * sg (P.1 c).2
    have hx : ∀ i ∈ E, x i = 1 ∨ x i = -1 := by
      intro i _
      simp only [x]
      rcases sg_pm (P.2 (P.1 c).1 i) with h1 | h1 <;> rcases sg_pm (H i c) with h2 | h2 <;>
        rcases sg_pm (P.1 c).2 with h3 | h3 <;> simp [h1, h2, h3]
    have hsumx : ∑ i ∈ E, x i = T H P E (P.1 c).1 c * sg (P.1 c).2 := by
      simp only [x, T, sum_mul]
    have hT2 : T H P E (P.1 c).1 c ^ 2 = (E.card : ℤ) ^ 2 := by
      have : 4 * T H P E (P.1 c).1 c ^ 2 = 4 * (E.card : ℤ) ^ 2 := by linear_combination hsq
      linarith
    have hsq2 : (∑ i ∈ E, x i) ^ 2 = (E.card : ℤ) ^ 2 := by
      rw [hsumx, ← hT2]; linear_combination T H P E (P.1 c).1 c ^ 2 * hσsq
    obtain ⟨ε, hε, hεsum, hεx⟩ := const_of_sq E x hx hsq2
    have hle := e_mul_le Q (P.1 c).1 c (P.1 c).2
    have hTσ : 0 ≤ T H P E (P.1 c).1 c * sg (P.1 c).2 := by
      have h1 : -2 * (T H P E (P.1 c).1 c * sg (P.1 c).2) =
          m * (e Q (P.1 c).1 c * sg (P.1 c).2 - 1) := by
        linear_combination sg (P.1 c).2 * hdm - m * hσsq
      have h2 : m * (e Q (P.1 c).1 c * sg (P.1 c).2 - 1) ≤ 0 := by nlinarith
      linarith
    have hε1 : ε = 1 := by
      rcases hε with h | h
      · exact h
      · exfalso; rw [h, hsumx] at hεsum; linarith
    intro i hi
    have hxi := hεx i hi
    rw [hε1] at hxi
    simp only [x] at hxi
    have hh := sg_sq (H i c)
    linear_combination (-(sg (P.2 (P.1 c).1 i) * sg (P.1 c).2)) * hh + sg (H i c) * hxi
  have hN1 : ∀ l, (Fs P Q l).Nonempty ↔ ∃ c ∈ D, (P.1 c).1 = l := by
    intro l
    constructor
    · intro hl
      by_contra hno
      push_neg at hno
      have hq : ∀ c ∈ D, (Q.1 c).1 = l := by
        intro c hc
        have h1 := hdsq l hl c hc
        have hePz : e P l c = 0 := by simp [e, hno c hc]
        by_contra hq
        have heQz : e Q l c = 0 := by simp [e, hq]
        rw [hePz, heQz] at h1; linarith
      have hg := groupD H hR hmpos.ne' hP hQ hQ1 l
      have h1 : ∑ c ∈ D, (if (P.1 c).1 = l then (1 : ℤ) else 0) = 0 :=
        sum_eq_zero fun c hc => by simp [hno c hc]
      have h2 : ∑ c ∈ D, (if (Q.1 c).1 = l then (1 : ℤ) else 0) = D.card := by
        rw [Finset.sum_boole, Finset.filter_true_of_mem hq]
      linarith
    · rintro ⟨c, hc, rfl⟩; exact hgP_act c hc
  refine ⟨hN3, hN1, fun l hl => (hfull l hl).1, ?_⟩
  obtain ⟨c0, hc0⟩ := Finset.card_pos.1 hD0
  have hjact := hgP_act c0 hc0
  have hePj : e P (P.1 c0).1 c0 = sg (P.1 c0).2 := by simp [e]
  have hss := sg_sq (P.1 c0).2
  by_cases hq : (Q.1 c0).1 = (P.1 c0).1
  ·
    have hσ : (Q.1 c0).2 ≠ (P.1 c0).2 := fun h => hlabne c0 hc0 (Prod.ext hq h)
    have heQ : e Q (P.1 c0).1 c0 = - sg (P.1 c0).2 := by simp [e, hq, sg_ne hσ]
    have h1 := hdsq _ hjact c0 hc0
    rw [heQ, hePj] at h1
    have h4 : (-sg (P.1 c0).2 - sg (P.1 c0).2) ^ 2 = 4 := by linear_combination 4 * hss
    rw [h4] at h1
    have hEm : (E.card : ℤ) = m := pos_sq_eq hEpos hmpos (by linarith)
    left
    refine ⟨by rw [hm] at hEm; exact_mod_cast hEm, ?_, (P.1 c0).1, ?_⟩
    · have h5 : m * D.card = m * s := by
        linear_combination (-(D.card : ℤ)) * hEm + hEqZ + hnZ - (s : ℤ) * hm
      have : (D.card : ℤ) = s := mul_left_cancel₀ hmpos.ne' h5
      exact_mod_cast this
    · intro c hc
      have h2 := hdsq _ hjact c hc
      rw [← hEm] at h2
      by_contra hg
      have : e P (P.1 c0).1 c = 0 := by simp only [e]; rw [if_neg hg]
      rw [this] at h2
      rcases e'_cases (Q.1 c) (P.1 c0).1 with h | h | h <;> rw [e_eq, h] at h2 <;> nlinarith
  ·
    set j := (P.1 c0).1 with hj
    set k := (Q.1 c0).1 with hk
    have hjk : j ≠ k := fun h => hq h.symm
    have heQj : e Q j c0 = 0 := by simp only [e]; rw [if_neg hq]
    have h1 := hdsq j hjact c0 hc0
    rw [heQj, hePj] at h1
    have h4 : (0 - sg (P.1 c0).2) ^ 2 = 1 := by linear_combination hss
    rw [h4] at h1
    have hm2 : m = 2 * E.card := pos_sq_eq hmpos (by positivity) (by linarith)
    have hkact : (Fs P Q k).Nonempty := by
      apply hact_of_ne k c0
      have : e P k c0 = 0 := by simp only [e]; rw [if_neg hjk]
      rw [this]
      simp [e, hk, sg_ne_zero]
    have hpair : ∀ c ∈ D, ((P.1 c).1 = j ∧ (Q.1 c).1 = k) ∨ ((P.1 c).1 = k ∧ (Q.1 c).1 = j) := by
      intro c hc
      have hj' := hdsq j hjact c hc
      have hk' := hdsq k hkact c hc
      rw [hm2] at hj' hk'
      exact pair_logic j k _ _ hjk (P.1 c).2 (Q.1 c).2 (cancel4 hEpos hj') (cancel4 hEpos hk')
    have hg := groupD H hR hmpos.ne' hP hQ hQ1 j
    have hcj : ∑ c ∈ D, (if (Q.1 c).1 = j then (1 : ℤ) else 0) =
        ∑ c ∈ D, (if (P.1 c).1 = k then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun c hc => ?_
      rcases hpair c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, if_neg hjk.symm, if_neg hjk]
      · rw [h1, h2, if_pos rfl, if_pos rfl]
    have hsumD : ∑ c ∈ D, (if (P.1 c).1 = j then (1 : ℤ) else 0) +
        ∑ c ∈ D, (if (P.1 c).1 = k then (1 : ℤ) else 0) = D.card := by
      rw [← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun c hc => ?_
      rcases hpair c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, if_pos rfl, if_neg hjk]; simp
      · rw [h1, if_pos rfl, if_neg hjk.symm]; simp
    have hDs : (D.card : ℤ) = 2 * s := by
      have h5 : m * D.card = m * (2 * s) := by
        linear_combination (D.card : ℤ) * hm2 + 2 * hEqZ + 2 * hnZ - 2 * (s : ℤ) * hm
      exact mul_left_cancel₀ hmpos.ne' h5
    rw [Finset.sum_boole] at hg hcj hsumD
    rw [Finset.sum_boole] at hg hcj hsumD
    have hcj' : ((D.filter fun c => (P.1 c).1 = j).card : ℤ) = s := by linarith
    have hck' : ((D.filter fun c => (P.1 c).1 = k).card : ℤ) = s := by linarith
    obtain ⟨i0, hi0⟩ := Finset.card_pos.1 hE0
    have hFk := (hfull k hkact).1
    have hsqk := (hfull k hkact).2 c0 hc0
    rw [diff_E H hQ2 hFk c0] at hsqk
    let y := fun i => sg (P.2 k i) * sg (H i c0)
    have hy : ∀ i ∈ E, y i = 1 ∨ y i = -1 := by
      intro i _
      simp only [y]
      rcases sg_pm (P.2 k i) with h1 | h1 <;> rcases sg_pm (H i c0) with h2 | h2 <;> simp [h1, h2]
    have hy2 : (∑ i ∈ E, y i) ^ 2 = (E.card : ℤ) ^ 2 := by
      have : 4 * T H P E k c0 ^ 2 = 4 * (E.card : ℤ) ^ 2 := by linear_combination hsqk
      have : T H P E k c0 ^ 2 = (E.card : ℤ) ^ 2 := by linarith
      simpa [y, T] using this
    obtain ⟨ε, -, -, hεy⟩ := const_of_sq E y hy hy2
    have hjx := hN3 c0 hc0
    have hval : ∀ i ∈ E, sg (Bool.xor (P.2 j i) (P.2 k i)) = sg (P.1 c0).2 * ε := by
      intro i hi
      rw [sg_xor]
      have h1 := hjx i hi
      have h2 := hεy i hi
      simp only [y] at h2
      linear_combination sg (P.1 c0).2 * h2 + sg (P.1 c0).2 * sg (P.2 k i) * h1 -
        sg (P.2 j i) * sg (P.2 k i) * hss
    right
    refine ⟨?_, by exact_mod_cast hDs, j, k, hjk, by exact_mod_cast hcj', by exact_mod_cast hck',
      Bool.xor (P.2 j i0) (P.2 k i0), fun i hi => sg_inj ((hval i hi).trans (hval i0 hi0).symm)⟩
    have : (2 * E.card : ℤ) = t * s := by rw [← hm2, hm]
    exact_mod_cast this

end nec

section suff
variable {n t : ℕ} (H : Fin n → Fin n → Bool)

lemma T_zero (hR : RowOrth H) (P : Bank n t) {E D : Finset (Fin n)}
    (hEq : (E.card : ℤ) * D.card = n) (l : Fin t)
    (hT : ∀ c ∈ D, T H P E l c ^ 2 = (E.card : ℤ) ^ 2) (c : Fin n) (hc : c ∉ D) :
    T H P E l c = 0 := by
  have hp := parseval H hR (fun i => if i ∈ E then sg (P.2 l i) else 0)
  have h1 : ∀ c, ∑ i, (if i ∈ E then sg (P.2 l i) else 0) * sg (H i c) = T H P E l c := by
    intro c; simp only [ite_mul, zero_mul]; rw [Finset.sum_ite_mem, univ_inter]; rfl
  have h2 : ∑ i, (if i ∈ E then sg (P.2 l i) else 0) ^ 2 = E.card := by
    have : ∀ i, (if i ∈ E then sg (P.2 l i) else 0) ^ 2 = if i ∈ E then 1 else 0 := by
      intro i; split_ifs <;> simp [sg_sq']
    rw [sum_congr rfl fun i _ => this i, Finset.sum_boole]
    simp
  simp only [h1, h2] at hp
  rw [← sum_add_sum_compl D] at hp
  have h3 : ∑ c ∈ D, T H P E l c ^ 2 = n * E.card := by
    rw [sum_congr rfl hT]; simp only [sum_const, nsmul_eq_mul]; rw [← hEq]; ring
  have h4 : ∑ c ∈ Dᶜ, T H P E l c ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (T H P E l c))).1 h4 c
    (by simpa using hc)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

def mkQ (P : Bank n t) (E D : Finset (Fin n)) (Act : Finset (Fin t))
    (lab : Fin n → Fin t × Bool) : Bank n t :=
  (fun c => if c ∈ D then lab c else P.1 c,
   fun l i => if l ∈ Act ∧ i ∈ E then !P.2 l i else P.2 l i)

lemma A_mkQ (P : Bank n t) (E D : Finset (Fin n)) (Act : Finset (Fin t))
    (lab : Fin n → Fin t × Bool) (l : Fin t) (c : Fin n) :
    A H (mkQ P E D Act lab) l c = A H P l c - 2 * (if l ∈ Act then T H P E l c else 0) := by
  unfold A
  split_ifs with hl
  · have : ∀ i, sg ((mkQ P E D Act lab).2 l i) * sg (H i c) =
        sg (P.2 l i) * sg (H i c) - 2 * (if i ∈ E then sg (P.2 l i) * sg (H i c) else 0) := by
      intro i
      by_cases hi : i ∈ E
      · simp only [mkQ, hl, hi, and_self, if_true, sg_not]; ring
      · simp only [mkQ, hi, and_false, if_false]; ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum, Finset.sum_ite_mem, univ_inter]
    rfl
  · simp [mkQ, hl]

lemma mkQ_sharp (hR : RowOrth H) {m : ℤ} {P : Bank n t} {E D : Finset (Fin n)}
    {Act : Finset (Fin t)} {lab : Fin n → Fin t × Bool}
    (hP : ∀ l c, A H P l c = m * e P l c) (hEq : (E.card : ℤ) * D.card = n)
    (hT : ∀ l ∈ Act, ∀ c ∈ D, T H P E l c ^ 2 = (E.card : ℤ) ^ 2)
    (hD : ∀ c ∈ D, ∀ l, A H P l c - 2 * (if l ∈ Act then T H P E l c else 0) = m * e' (lab c) l) :
    ∀ l c, A H (mkQ P E D Act lab) l c = m * e (mkQ P E D Act lab) l c := by
  intro l c
  rw [A_mkQ]
  by_cases hc : c ∈ D
  · rw [hD c hc l]; simp [e, e', mkQ, hc]
  · have he : e (mkQ P E D Act lab) l c = e P l c := by simp [e, mkQ, hc]
    rw [he, ← hP]
    split_ifs with hl
    · rw [T_zero H hR P hEq l (hT l hl) c hc]; ring
    · ring

lemma T_of_agree {P : Bank n t} {E : Finset (Fin n)} {l : Fin t} {c : Fin n} {σ : ℤ}
    (hσ : σ * σ = 1) (hag : ∀ i ∈ E, sg (P.2 l i) * σ = sg (H i c)) :
    T H P E l c = σ * E.card := by
  unfold T
  rw [sum_congr rfl fun i hi => (show sg (P.2 l i) * sg (H i c) = σ by
    rw [← hag i hi]; linear_combination σ * sg_sq (P.2 l i))]
  simp [mul_comm]

lemma mkQ_other (P : Bank n t) (E D : Finset (Fin n)) (Act : Finset (Fin t))
    (lab : Fin n → Fin t × Bool) :
    (∀ l, ∀ i : Fin n, i ∉ E → (mkQ P E D Act lab).2 l i = P.2 l i) ∧
    (∀ c : Fin n, c ∉ D → (mkQ P E D Act lab).1 c = P.1 c) := by
  constructor
  · intro l i hi; simp [mkQ, hi]
  · intro c hc; simp [mkQ, hc]

end suff

section final
variable {n t : ℕ} (H : Fin n → Fin n → Bool)

lemma uncert (hR : RowOrth H) {m : ℤ} {P Q : Bank n t} {E D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = m * e P l c) (hQ : ∀ l c, A H Q l c = m * e Q l c)
    (hQ2 : ∀ l i, i ∉ E → Q.2 l i = P.2 l i) (hQ1 : ∀ c, c ∉ D → Q.1 c = P.1 c)
    (l : Fin t) (hl : (Fs P Q l).Nonempty) : (n : ℤ) ≤ D.card * E.card := by
  set B := fun c => A H Q l c - A H P l c with hB
  have hoff : ∀ c, c ∉ D → B c = 0 := by
    intro c hc
    simp only [hB, hP, hQ, e, hQ1 c hc]; ring
  have hsum : ∑ c ∈ D, B c ^ 2 = n * (4 * ((Fs P Q l).card : ℤ)) := by
    rw [← diff_parseval H hR P Q l]
    refine Finset.sum_subset (subset_univ D) fun c _ hc => ?_
    simp [hoff c hc]
  set f : ℤ := ((Fs P Q l).card : ℤ) with hf
  have hfpos : 0 < f := by rw [hf]; exact_mod_cast hl.card_pos
  have hfE : f ≤ E.card := by rw [hf]; exact_mod_cast card_le_card (Fs_sub hQ2 l)
  have hle : ∀ c, B c ^ 2 ≤ 4 * f ^ 2 := by
    intro c
    have := diff_abs H P Q l c
    have h2 : B c ^ 2 ≤ (2 * f) ^ 2 := sq_le_sq' (by rw [abs_le] at this; linarith)
      (by rw [abs_le] at this; linarith)
    linarith
  have hsle : ∑ c ∈ D, B c ^ 2 ≤ D.card * (4 * f ^ 2) := by
    calc ∑ c ∈ D, B c ^ 2 ≤ ∑ c ∈ D, 4 * f ^ 2 := sum_le_sum fun c _ => hle c
      _ = D.card * (4 * f ^ 2) := by simp
  have h1 : (n : ℤ) * (4 * f) ≤ D.card * (4 * f ^ 2) := hsum ▸ hsle
  have hD0 : (0 : ℤ) ≤ D.card := by positivity
  have h2 : (n : ℤ) ≤ D.card * f := by nlinarith
  nlinarith

lemma suff_one (hR : RowOrth H) {s : ℕ} {P : Bank n t} {E D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = (t * s : ℤ) * e P l c) (hEq : E.card * D.card = n)
    (hag : ∀ c ∈ D, ∀ i ∈ E, sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 = sg (H i c))
    (hE : E.card = t * s) (j : Fin t) (hj : ∀ c ∈ D, (P.1 c).1 = j) (hD0 : D.Nonempty) :
    ∃ Q : Bank n t, (∀ l c, A H Q l c = (t * s : ℤ) * e Q l c) ∧ Q ≠ P ∧
      (∀ l i, i ∉ E → Q.2 l i = P.2 l i) ∧ (∀ c, c ∉ D → Q.1 c = P.1 c) := by
  have hEm : (E.card : ℤ) = t * s := by exact_mod_cast hE
  have hEqZ : (E.card : ℤ) * D.card = n := by exact_mod_cast hEq
  have hTv : ∀ c ∈ D, T H P E j c = sg (P.1 c).2 * E.card := fun c hc =>
    T_of_agree H (sg_sq _) (by have := hag c hc; rwa [hj c hc] at this)
  refine ⟨mkQ P E D {j} (fun c => (j, !(P.1 c).2)), ?_, ?_, mkQ_other P E D {j} _⟩
  · apply mkQ_sharp H hR hP hEqZ
    · intro l hl c hc
      rw [mem_singleton] at hl; subst hl
      rw [hTv c hc, mul_pow, sg_sq', one_mul]
    · intro c hc l
      simp only [mem_singleton, e']
      by_cases hl : l = j
      · subst hl
        have he : e P l c = sg (P.1 c).2 := by simp [e, hj c hc]
        rw [if_pos rfl, if_pos rfl, hTv c hc, hP, he, sg_not, hEm]; ring
      · have he : e P l c = 0 := by simp only [e]; rw [if_neg (by rw [hj c hc]; exact Ne.symm hl)]
        rw [if_neg hl, if_neg (Ne.symm hl), hP, he]; ring
  · intro h
    obtain ⟨c0, hc0⟩ := hD0
    have := congrArg (fun Q : Bank n t => (Q.1 c0).2) h
    simp [mkQ, hc0] at this

lemma suff_two (hR : RowOrth H) {s : ℕ} {P : Bank n t} {E D : Finset (Fin n)}
    (hP : ∀ l c, A H P l c = (t * s : ℤ) * e P l c) (hEq : E.card * D.card = n)
    (hag : ∀ c ∈ D, ∀ i ∈ E, sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 = sg (H i c))
    (hE : 2 * E.card = t * s) (j k : Fin t) (hjk : j ≠ k)
    (hpair : ∀ c ∈ D, (P.1 c).1 = j ∨ (P.1 c).1 = k)
    (b : Bool) (hb : ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b) (hD0 : D.Nonempty) :
    ∃ Q : Bank n t, (∀ l c, A H Q l c = (t * s : ℤ) * e Q l c) ∧ Q ≠ P ∧
      (∀ l i, i ∉ E → Q.2 l i = P.2 l i) ∧ (∀ c, c ∉ D → Q.1 c = P.1 c) := by
  have hEm : (2 * E.card : ℤ) = t * s := by exact_mod_cast hE
  have hEqZ : (E.card : ℤ) * D.card = n := by exact_mod_cast hEq
  have hTself : ∀ c ∈ D, T H P E (P.1 c).1 c = sg (P.1 c).2 * E.card := fun c hc =>
    T_of_agree H (sg_sq _) (hag c hc)
  have hTother : ∀ c ∈ D, ∀ l, (l = j ∨ l = k) → l ≠ (P.1 c).1 →
      T H P E l c = (sg b * sg (P.1 c).2) * E.card := by
    intro c hc l hl hlg
    have hprod : ∀ i ∈ E, sg (P.2 l i) * sg (P.2 (P.1 c).1 i) = sg b := by
      intro i hi
      have h := congrArg sg (hb i hi)
      rw [sg_xor] at h
      rcases hl with rfl | rfl <;> rcases hpair c hc with h1 | h1 <;> rw [h1] at hlg ⊢
      · exact absurd rfl hlg
      · exact h
      · rw [mul_comm]; exact h
      · exact absurd rfl hlg
    apply T_of_agree H
    · linear_combination (sg b * sg b) * sg_sq (P.1 c).2 + sg_sq b
    · intro i hi
      linear_combination (-(sg (P.2 l i) * sg (P.1 c).2)) * hprod i hi +
        sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 * sg_sq (P.2 l i) + hag c hc i hi
  refine ⟨mkQ P E D {j, k} (fun c => (if (P.1 c).1 = j then k else j, !(Bool.xor b (P.1 c).2))),
    ?_, ?_, mkQ_other P E D {j, k} _⟩
  · apply mkQ_sharp H hR hP hEqZ
    · intro l hl c hc
      rw [mem_insert, mem_singleton] at hl
      by_cases hlg : l = (P.1 c).1
      · rw [hlg, hTself c hc, mul_pow, sg_sq', one_mul]
      · rw [hTother c hc l hl hlg, mul_pow, mul_pow, sg_sq', sg_sq', one_mul, one_mul]
    · intro c hc l
      simp only [mem_insert, mem_singleton, e']
      by_cases hlg : l = (P.1 c).1
      · have hlact : l = j ∨ l = k := hlg ▸ hpair c hc
        have hne : ¬ (if (P.1 c).1 = j then k else j) = l := by
          rcases hpair c hc with h1 | h1
          · rw [if_pos h1, hlg, h1]; exact hjk.symm
          · rw [if_neg (by rw [h1]; exact hjk.symm), hlg, h1]; exact hjk
        have he : e P l c = sg (P.1 c).2 := by simp only [e]; rw [if_pos hlg.symm]
        rw [if_pos hlact, if_neg hne, hP, he, hlg, hTself c hc]
        linear_combination (-(sg (P.1 c).2)) * hEm
      · by_cases hlact : l = j ∨ l = k
        · have hq : (if (P.1 c).1 = j then k else j) = l := by
            rcases hpair c hc with h1 | h1 <;> rcases hlact with h2 | h2
            · exact absurd (h2.trans h1.symm) hlg
            · rw [if_pos h1, h2]
            · rw [if_neg (by rw [h1]; exact hjk.symm), h2]
            · exact absurd (h2.trans h1.symm) hlg
          have he : e P l c = 0 := by simp only [e]; rw [if_neg (Ne.symm hlg)]
          rw [if_pos hlact, if_pos hq, hP, he, hTother c hc l hlact hlg, sg_not, sg_xor]
          linear_combination (-(sg b * sg (P.1 c).2)) * hEm
        · have hq : ¬ (if (P.1 c).1 = j then k else j) = l := by
            split_ifs
            · exact fun h => hlact (Or.inr h.symm)
            · exact fun h => hlact (Or.inl h.symm)
          have he : e P l c = 0 := by simp only [e]; rw [if_neg (Ne.symm hlg)]
          rw [if_neg hlact, if_neg hq, hP, he]; ring
  · intro h
    obtain ⟨c0, hc0⟩ := hD0
    have := congrArg (fun Q : Bank n t => (Q.1 c0).1) h
    simp only [mkQ, hc0, if_true] at this
    rcases hpair c0 hc0 with h1 | h1
    · rw [if_pos h1, h1] at this; exact hjk this.symm
    · rw [if_neg (by rw [h1]; exact hjk.symm), h1] at this; exact hjk this

def Other (s : ℕ) (P : Bank n t) (E D : Finset (Fin n)) (Q : Bank n t) : Prop :=
  Sharp H s Q ∧ Q ≠ P ∧ (∀ j, ∀ i : Fin n, i ∉ E → Q.2 j i = P.2 j i) ∧
    (∀ c : Fin n, c ∉ D → Q.1 c = P.1 c)

def One (s : ℕ) (P : Bank n t) (E D : Finset (Fin n)) : Prop :=
  E.card = t * s ∧ D.card = s ∧ ∃ j, ∀ c ∈ D, (P.1 c).1 = j

def Two (s : ℕ) (P : Bank n t) (E D : Finset (Fin n)) : Prop :=
  2 * E.card = t * s ∧ D.card = 2 * s ∧ ∃ j k : Fin t, j ≠ k ∧
    (D.filter (fun c => (P.1 c).1 = j)).card = s ∧
    (D.filter (fun c => (P.1 c).1 = k)).card = s ∧
    ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b

theorem main_thm {s : ℕ} (ht : 0 < t) (hs : 0 < s) (hn : n = t * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (univ.filter (fun c : Fin n => H i c ≠ H j c)).card = n)
    (P : Bank n t) (E D : Finset (Fin n)) (hP : Sharp H s P) :
    (E.card * D.card < n → ¬ ∃ Q, Other H s P E D Q) ∧
    (E.card * D.card = n →
      ((∃ Q, Other H s P E D Q) ↔ (∀ i ∈ E, ∀ c ∈ D, Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2 = H i c) ∧
        (One s P E D ∨ Two s P E D)) ∧
      ∀ Q S, Other H s P E D Q → Other H s P E D S → Q = S) := by
  have hR : RowOrth H := by
    intro i j hij
    rw [sum_sg_mul_ne]
    have := hrow i j hij
    have h2 : (2 * ((univ.filter fun c : Fin n => H i c ≠ H j c).card : ℤ)) = n := by
      exact_mod_cast this
    linarith
  have hmpos : (0 : ℤ) < t * s := by positivity
  have hPc := (sharp_iff H hR ht hs hn P).1 hP
  have hact : ∀ Q : Bank n t, Other H s P E D Q → ∃ l, (Fs P Q l).Nonempty := by
    rintro Q ⟨hQs, hne, -, -⟩
    by_contra h
    push_neg at h
    exact hne (eq_of_snd H hmpos.ne' hPc ((sharp_iff H hR ht hs hn Q).1 hQs)
      (funext fun l => funext fun i => snd_eq_of_empty (h l) i))
  refine ⟨?_, ?_⟩
  · rintro hlt ⟨Q, hQ⟩
    obtain ⟨l, hl⟩ := hact Q hQ
    obtain ⟨hQs, -, hQ2, hQ1⟩ := hQ
    have h1 := uncert H hR hPc ((sharp_iff H hR ht hs hn Q).1 hQs) hQ2 hQ1 l hl
    have h2 : ((E.card * D.card : ℕ) : ℤ) < n := by exact_mod_cast hlt
    push_cast at h2
    linarith
  · intro hEq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨Q, hQs, hne, hQ2, hQ1⟩
      obtain ⟨hN3, -, -, hN4⟩ :=
        nec H hR ht hs hn hPc ((sharp_iff H hR ht hs hn Q).1 hQs) hQ2 hQ1 hne hEq
      exact ⟨fun i hi c hc => sg_inj (by rw [sg_xor]; exact hN3 c hc i hi), hN4⟩
    · rintro ⟨hag, hcase⟩
      have hag' : ∀ c ∈ D, ∀ i ∈ E, sg (P.2 (P.1 c).1 i) * sg (P.1 c).2 = sg (H i c) :=
        fun c hc i hi => by rw [← sg_xor, hag i hi c hc]
      rcases hcase with ⟨hE, hD, j, hj⟩ | ⟨hE, hD, j, k, hjk, hcj, hck, b, hb⟩
      · have hD0 : D.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨Q, hQc, hne, hQ2, hQ1⟩ := suff_one H hR hPc hEq hag' hE j hj hD0
        exact ⟨Q, (sharp_iff H hR ht hs hn Q).2 hQc, hne, hQ2, hQ1⟩
      · have hD0 : D.Nonempty := Finset.card_pos.1 (by omega)
        have hsub : D.filter (fun c => (P.1 c).1 = j ∨ (P.1 c).1 = k) = D := by
          apply Finset.eq_of_subset_of_card_le (filter_subset _ _)
          rw [filter_or, (card_union_eq_card_add_card).2
            (disjoint_filter.2 fun c _ h1 h2 => hjk (h1.symm.trans h2)), hcj, hck, hD]
          omega
        have hpair : ∀ c ∈ D, (P.1 c).1 = j ∨ (P.1 c).1 = k := by
          intro c hc
          have : c ∈ D.filter (fun c => (P.1 c).1 = j ∨ (P.1 c).1 = k) := by rw [hsub]; exact hc
          exact (mem_filter.1 this).2
        obtain ⟨Q, hQc, hne, hQ2, hQ1⟩ := suff_two H hR hPc hEq hag' hE j k hjk hpair b hb hD0
        exact ⟨Q, (sharp_iff H hR ht hs hn Q).2 hQc, hne, hQ2, hQ1⟩
    · rintro Q S ⟨hQs, hQne, hQ2, hQ1⟩ ⟨hSs, hSne, hS2, hS1⟩
      have hQc := (sharp_iff H hR ht hs hn Q).1 hQs
      have hSc := (sharp_iff H hR ht hs hn S).1 hSs
      obtain ⟨-, hQN1, hQN2, -⟩ := nec H hR ht hs hn hPc hQc hQ2 hQ1 hQne hEq
      obtain ⟨-, hSN1, hSN2, -⟩ := nec H hR ht hs hn hPc hSc hS2 hS1 hSne hEq
      apply eq_of_snd H hmpos.ne' hSc hQc
      funext l i
      by_cases hi : i ∈ E
      · by_cases hl : ∃ c ∈ D, (P.1 c).1 = l
        · have h1 : i ∈ Fs P Q l := (hQN2 l ((hQN1 l).2 hl)) ▸ hi
          have h2 : i ∈ Fs P S l := (hSN2 l ((hSN1 l).2 hl)) ▸ hi
          simp only [Fs, mem_filter, mem_univ, true_and] at h1 h2
          cases hq : Q.2 l i <;> cases hs' : S.2 l i <;> cases hp : P.2 l i <;> simp_all
        · have hQe : Fs P Q l = ∅ :=
            Finset.not_nonempty_iff_eq_empty.1 (fun h => hl ((hQN1 l).1 h))
          have hSe : Fs P S l = ∅ :=
            Finset.not_nonempty_iff_eq_empty.1 (fun h => hl ((hSN1 l).1 h))
          rw [snd_eq_of_empty hQe, snd_eq_of_empty hSe]
      · rw [hQ2 l i hi, hS2 l i hi]

end final

end PEqualNP.Outside.L_lib_2284

open PEqualNP.Outside.L_lib_2284 in
theorem PEqualNP.Outside.L_lib_2284 : ∀ (t s : ℕ), 0 < t → 0 < s →
  let N := t*s^2
  ∀ H : Fin N → Fin N → Bool,
  (∀ c k, c ≠ k → 2*(Finset.univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N) →
  (∀ i j, i ≠ j → 2*(Finset.univ.filter (fun c : Fin N => H i c ≠ H j c)).card = N) →
  let Bank := (Fin N → Fin t × Bool) × (Fin t → Fin N → Bool)
  let bit := fun (P : Bank) (i c : Fin N) => Bool.xor (P.2 (P.1 c).1 i) (P.1 c).2
  let sharp := fun P : Bank => 2*(Finset.univ.sum (fun c : Fin N =>
    (Finset.univ.filter (fun i : Fin N => bit P i c = H i c)).card)) = N*(N+t*s)
  ∀ (P : Bank) (E D : Finset (Fin N)), sharp P →
  let other := fun Q : Bank => sharp Q ∧ Q ≠ P ∧
    (∀ j, ∀ i : Fin N, i ∉ E → Q.2 j i = P.2 j i) ∧
    (∀ c : Fin N, c ∉ D → Q.1 c = P.1 c)
  let one := E.card = t*s ∧ D.card = s ∧ ∃ j, ∀ c ∈ D, (P.1 c).1 = j
  let two := 2*E.card = t*s ∧ D.card = 2*s ∧ ∃ j k : Fin t, j ≠ k ∧
    (D.filter (fun c => (P.1 c).1 = j)).card = s ∧
    (D.filter (fun c => (P.1 c).1 = k)).card = s ∧
    ∃ b : Bool, ∀ i ∈ E, Bool.xor (P.2 j i) (P.2 k i) = b
  (E.card*D.card < N → ¬ ∃ Q, other Q) ∧
    (E.card*D.card = N →
      ((∃ Q, other Q) ↔ (∀ i ∈ E, ∀ c ∈ D, bit P i c = H i c) ∧ (one ∨ two)) ∧
      ∀ Q S, other Q → other S → Q = S) := by
  intro t s ht hs N H _hcol hrow Bank bit sharp P E D hP other one two
  exact main_thm H ht hs rfl hrow P E D hP
