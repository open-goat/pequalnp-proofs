import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2524_aux

noncomputable section

open scoped Matrix

abbrev K := FractionRing (Polynomial ℚ)
abbrev inc : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K

def ord (u : K) (v : Int) : Prop :=
  ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
    u * inc q = (inc Polynomial.X) ^ v * inc p

theorem inc_X_ne_zero : inc Polynomial.X ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (Polynomial ℚ) K
  have hX : (Polynomial.X : Polynomial ℚ) = 0 := hinj (by rw [h, map_zero])
  exact Polynomial.X_ne_zero hX

theorem poly_factor_X (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ (k : Nat) (r : Polynomial ℚ), r.eval 0 ≠ 0 ∧ p = Polynomial.X ^ k * r := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : p.eval 0 = 0
    · have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0)
      obtain ⟨p1, rfl⟩ := hdvd
      have hp1_ne : p1 ≠ 0 := fun h => hp (by simp [h])
      have hdeg : p1.natDegree < (Polynomial.X * p1).natDegree := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp1_ne, Polynomial.natDegree_X]
        omega
      obtain ⟨k, r, hr0, hp1⟩ := ih p1.natDegree (by omega) p1 hp1_ne rfl
      refine ⟨k + 1, r, hr0, ?_⟩
      rw [hp1, pow_succ', mul_assoc]
    · exact ⟨0, p, h0, by simp⟩

theorem ord_exists (u : K) (hu : u ≠ 0) : ∃ v : Int, ord u v := by
  obtain ⟨⟨num, den⟩, hu_eq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) u
  have hden_ne : (den : Polynomial ℚ) ≠ 0 := nonZeroDivisors.ne_zero den.2
  have hnum_ne : num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu_eq
    have hinc_den : inc den ≠ 0 := by
      intro hd
      exact hden_ne (IsFractionRing.injective (Polynomial ℚ) K (by rw [hd, map_zero]))
    exact hu ((mul_eq_zero.mp hu_eq).resolve_right hinc_den)
  obtain ⟨k1, p, hp0, hnum⟩ := poly_factor_X num hnum_ne
  obtain ⟨k2, q, hq0, hden⟩ := poly_factor_X den hden_ne
  refine ⟨(k1 : Int) - (k2 : Int), p, q, hp0, hq0, ?_⟩
  have hXne : inc Polynomial.X ≠ 0 := inc_X_ne_zero
  have h1 : u * ((inc Polynomial.X) ^ k2 * inc q) = (inc Polynomial.X) ^ k1 * inc p := by
    calc u * ((inc Polynomial.X) ^ k2 * inc q)
        = u * inc (Polynomial.X ^ k2 * q) := by rw [map_mul, map_pow]
      _ = u * inc den := by rw [← hden]
      _ = inc num := hu_eq
      _ = inc (Polynomial.X ^ k1 * p) := by rw [hnum]
      _ = (inc Polynomial.X) ^ k1 * inc p := by rw [map_mul, map_pow]
  have hpow : (inc Polynomial.X) ^ ((k1 : Int) - (k2 : Int)) * (inc Polynomial.X) ^ (k2 : Int) =
      (inc Polynomial.X) ^ (k1 : Int) := by
    rw [← zpow_add₀ hXne]
    simp
  have hmul : (u * inc q) * (inc Polynomial.X) ^ k2 =
      ((inc Polynomial.X) ^ ((k1 : Int) - (k2 : Int)) * inc p) * (inc Polynomial.X) ^ k2 := by
    calc (u * inc q) * (inc Polynomial.X) ^ k2
        = u * ((inc Polynomial.X) ^ k2 * inc q) := by ring
      _ = (inc Polynomial.X) ^ k1 * inc p := h1
      _ = (inc Polynomial.X) ^ (k1 : Int) * inc p := by rw [zpow_natCast]
      _ = ((inc Polynomial.X) ^ ((k1 : Int) - (k2 : Int)) * (inc Polynomial.X) ^ (k2 : Int)) * inc p := by rw [hpow]
      _ = ((inc Polynomial.X) ^ ((k1 : Int) - (k2 : Int)) * inc p) * (inc Polynomial.X) ^ k2 := by
          rw [zpow_natCast]; ring
  exact mul_right_cancel₀ (pow_ne_zero k2 hXne) hmul

theorem ord_ne_zero {u : K} {v : Int} (h : ord u v) : u ≠ 0 := by
  obtain ⟨p, q, hp0, _, heq⟩ := h
  intro hu
  rw [hu, zero_mul] at heq
  have hpne : p ≠ 0 := fun h0 => hp0 (by simp [h0])
  have hincp : inc p ≠ 0 := fun h0 => hpne (IsFractionRing.injective (Polynomial ℚ) K (by rw [h0, map_zero]))
  have hXz : (inc Polynomial.X) ^ v ≠ 0 := zpow_ne_zero v inc_X_ne_zero
  exact mul_ne_zero hXz hincp heq.symm

theorem ord_unique {u : K} {v1 v2 : Int} (h1 : ord u v1) (h2 : ord u v2) : v1 = v2 := by
  obtain ⟨p1, q1, hp1, hq1, heq1⟩ := h1
  obtain ⟨p2, q2, hp2, hq2, heq2⟩ := h2
  have hXne : inc Polynomial.X ≠ 0 := inc_X_ne_zero
  have hrel : (inc Polynomial.X) ^ v1 * inc (p1 * q2) = (inc Polynomial.X) ^ v2 * inc (p2 * q1) := by
    calc (inc Polynomial.X) ^ v1 * inc (p1 * q2)
        = ((inc Polynomial.X) ^ v1 * inc p1) * inc q2 := by rw [map_mul]; ring
      _ = (u * inc q1) * inc q2 := by rw [← heq1]
      _ = (u * inc q2) * inc q1 := by ring
      _ = ((inc Polynomial.X) ^ v2 * inc p2) * inc q1 := by rw [heq2]
      _ = (inc Polynomial.X) ^ v2 * inc (p2 * q1) := by rw [map_mul]; ring
  have hle : ∀ (a b : Int) (r1 r2 : Polynomial ℚ), r1.eval 0 ≠ 0 → r2.eval 0 ≠ 0 →
      (inc Polynomial.X) ^ a * inc r1 = (inc Polynomial.X) ^ b * inc r2 → a ≤ b := by
    intro a b r1 r2 hr1 hr2 h
    by_contra hlt
    have hpos : 0 < a - b := by omega
    set k : Nat := (a - b).toNat
    have hk_pos : 0 < k := by omega
    have hak : (k : Int) = a - b := by omega
    have hmul : inc (Polynomial.X ^ k * r1) = inc r2 := by
      have h1' : (inc Polynomial.X) ^ (a - b) * inc r1 = inc r2 := by
        have := congrArg (fun z => (inc Polynomial.X) ^ (-b) * z) h
        rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hXne, ← zpow_add₀ hXne] at this
        simp only [neg_add_cancel, zpow_zero, one_mul] at this
        rw [show -b + a = a - b by omega] at this
        exact this
      rw [map_mul, map_pow, ← zpow_natCast, hak]
      exact h1'
    have hpeq : Polynomial.X ^ k * r1 = r2 := IsFractionRing.injective (Polynomial ℚ) K hmul
    have hev := congrArg (Polynomial.eval 0) hpeq
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : k ≠ 0), zero_mul] at hev
    exact hr2 hev.symm
  have h12 : v1 ≤ v2 := hle v1 v2 (p1 * q2) (p2 * q1)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hp1 hq2)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hp2 hq1) hrel
  have h21 : v2 ≤ v1 := hle v2 v1 (p2 * q1) (p1 * q2)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hp2 hq1)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hp1 hq2) hrel.symm
  omega

theorem ord_mul {u1 u2 : K} {v1 v2 : Int} (h1 : ord u1 v1) (h2 : ord u2 v2) :
    ord (u1 * u2) (v1 + v2) := by
  obtain ⟨p1, q1, hp1, hq1, heq1⟩ := h1
  obtain ⟨p2, q2, hp2, hq2, heq2⟩ := h2
  refine ⟨p1 * p2, q1 * q2, by rw [Polynomial.eval_mul]; exact mul_ne_zero hp1 hp2,
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
  rw [map_mul, map_mul, zpow_add₀ inc_X_ne_zero]
  calc (u1 * u2) * (inc q1 * inc q2)
      = (u1 * inc q1) * (u2 * inc q2) := by ring
    _ = ((inc Polynomial.X) ^ v1 * inc p1) * ((inc Polynomial.X) ^ v2 * inc p2) := by rw [heq1, heq2]
    _ = (inc Polynomial.X) ^ v1 * (inc Polynomial.X) ^ v2 * (inc p1 * inc p2) := by ring

theorem ord_neg {u : K} {v : Int} (h : ord u v) : ord (-u) v := by
  obtain ⟨p, q, hp, hq, heq⟩ := h
  refine ⟨-p, q, by simp [hp], hq, ?_⟩
  rw [map_neg, neg_mul, heq, mul_neg]

theorem ord_sum_eq_one {α : Type} [DecidableEq α] (s : Finset α) (f : α → K)
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x ∈ s, ∃ v : Int, ord (f x) v ∧ v ≤ 0 := by
  by_contra hno
  push Not at hno
  have hpos : ∀ x ∈ s, f x = 0 ∨ ∃ v : Int, ord (f x) v ∧ 1 ≤ v := by
    intro x hx
    by_cases h0 : f x = 0
    · exact Or.inl h0
    · obtain ⟨v, hv⟩ := ord_exists (f x) h0
      have hgt := hno x hx v hv
      exact Or.inr ⟨v, hv, by omega⟩
  have hrep : ∀ x ∈ s, ∃ p q : Polynomial ℚ, q.eval 0 ≠ 0 ∧ p.eval 0 = 0 ∧ f x * inc q = inc p := by
    intro x hx
    rcases hpos x hx with h0 | ⟨v, ⟨p, q, _, hq, heq⟩, hv⟩
    · exact ⟨0, 1, by simp, by simp, by simp [h0]⟩
    · set k : Nat := v.toNat
      have hk : (k : Int) = v := by omega
      have hk_ne : k ≠ 0 := by omega
      refine ⟨Polynomial.X ^ k * p, q, hq, ?_, ?_⟩
      · simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hk_ne]
      · rw [heq, map_mul, map_pow, ← zpow_natCast, hk]
  classical
  choose P Q hQ0 hP0 hPQ using hrep
  let Qprod : Polynomial ℚ := ∏ x ∈ s.attach, Q x.1 x.2
  have hQprod0 : Qprod.eval 0 ≠ 0 := by
    dsimp only [Qprod]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => hQ0 x.1 x.2
  let Rsum : Polynomial ℚ := ∑ x ∈ s.attach, P x.1 x.2 * ∏ y ∈ s.attach.erase x, Q y.1 y.2
  have hRsum0 : Rsum.eval 0 = 0 := by
    change Polynomial.evalRingHom 0 Rsum = 0
    dsimp only [Rsum]
    rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    change (P x.1 x.2 * ∏ y ∈ s.attach.erase x, Q y.1 y.2).eval 0 = 0
    rw [Polynomial.eval_mul, hP0 x.1 x.2, zero_mul]
  have heq : inc Qprod = inc Rsum := by
    calc inc Qprod
        = 1 * inc Qprod := (one_mul _).symm
      _ = (∑ x ∈ s, f x) * inc Qprod := by rw [hsum]
      _ = (∑ x ∈ s.attach, f x.1) * inc Qprod := by rw [Finset.sum_attach]
      _ = ∑ x ∈ s.attach, f x.1 * inc Qprod := Finset.sum_mul ..
      _ = ∑ x ∈ s.attach, inc (P x.1 x.2 * ∏ y ∈ s.attach.erase x, Q y.1 y.2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hsplit : Qprod = Q x.1 x.2 * ∏ y ∈ s.attach.erase x, Q y.1 y.2 :=
            (Finset.mul_prod_erase s.attach (fun y => Q y.1 y.2) hx).symm
          rw [hsplit, map_mul, map_mul, ← mul_assoc, hPQ x.1 x.2]
      _ = inc Rsum := (map_sum inc _ _).symm
  have hpeq : Qprod = Rsum := IsFractionRing.injective (Polynomial ℚ) K heq
  rw [hpeq] at hQprod0
  exact hQprod0 hRsum0

def colMix {V : Type} [DecidableEq V] (A : Matrix V V K) (S : Finset V) : Matrix V V K :=
  fun r c => if c ∈ S then A r c else (1 : Matrix V V K) r c

def colMixC {V : Type} [DecidableEq V] (A : Matrix V V K) (S : Finset V) : Matrix V V K :=
  fun r c => if c ∈ S then (1 : Matrix V V K) r c else A r c

theorem det_colMix {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V K) (S : Finset V) :
    (colMix A S).det = (A.submatrix (fun i : {u // u ∈ S} => i.val) (fun j : {v // v ∈ S} => j.val)).det := by
  let e : {u // u ∈ S} ⊕ {u // u ∉ S} ≃ V := Equiv.sumCompl (· ∈ S)
  rw [← Matrix.det_reindex_self e.symm (colMix A S)]
  have hblk : Matrix.reindex e.symm e.symm (colMix A S) =
      Matrix.fromBlocks
        (A.submatrix (fun i : {u // u ∈ S} => i.val) (fun j : {v // v ∈ S} => j.val))
        0
        (A.submatrix (fun i : {u // u ∉ S} => i.val) (fun j : {v // v ∈ S} => j.val))
        1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e, Equiv.sumCompl_apply_inl,
          colMix, j.2, ↓reduceIte, Matrix.fromBlocks_apply₁₁]
      | inr j =>
        have hne : i.val ≠ j.val := fun h => j.2 (h ▸ i.2)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        dsimp only [e]
        rw [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
        simp only [colMix, j.2, ↓reduceIte]
        exact Matrix.one_apply_ne hne
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁]
        dsimp only [e]
        rw [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
        simp only [colMix, j.2, ↓reduceIte]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂]
        dsimp only [e]
        rw [Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inr]
        simp only [colMix, j.2, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
          rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

theorem colMix_skew_rel {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V K)
    (hskew : ∀ i j, A i j = -A j i) (X : Finset V) :
    colMix A X * (colMixC A X)ᵀ + colMixC A X * (colMix A X)ᵀ = 0 := by
  ext r s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ c : V, colMix A X r c * colMixC A X s c + colMixC A X r c * colMix A X s c =
      (if c = s then A r s else 0) + (if c = r then A s r else 0) := by
    intro c
    unfold colMix colMixC
    by_cases hc : c ∈ X
    · simp only [hc, ↓reduceIte]
      by_cases hcs : c = s <;> by_cases hcr : c = r
      · subst hcs; subst hcr; simp
      · subst hcs; have hrc : r ≠ c := Ne.symm hcr; simp [hcr, hrc]
      · subst hcr; have hsc : s ≠ c := Ne.symm hcs; simp [hcs, hsc]
      · have hsc : s ≠ c := Ne.symm hcs; have hrc : r ≠ c := Ne.symm hcr; simp [hcs, hcr, hsc, hrc]
    · simp only [hc, ↓reduceIte]
      by_cases hcs : c = s <;> by_cases hcr : c = r
      · subst hcs; subst hcr; simp
      · subst hcs; have hrc : r ≠ c := Ne.symm hcr; simp [hcr, hrc]
      · subst hcr; have hsc : s ≠ c := Ne.symm hcs; simp [hcs, hsc]
      · have hsc : s ≠ c := Ne.symm hcs; have hrc : r ≠ c := Ne.symm hcr; simp [hcs, hcr, hsc, hrc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hskew r s]
  ring

theorem pivot_mul_colMix {V : Type} [Fintype V] [DecidableEq V] (A B : Matrix V V K) (X Z : Finset V)
    (hPB : colMix A X * B = colMixC A X) :
    colMix A X * colMix B (symmDiff X Z) = colMix A Z := by
  ext r c
  have hcol : ∀ (M : Matrix V V K), (colMix A X * M) r c = ∑ k : V, colMix A X r k * M k c := fun _ => rfl
  rw [hcol]
  by_cases hcW : c ∈ symmDiff X Z
  · have heq : ∑ k : V, colMix A X r k * colMix B (symmDiff X Z) k c = (colMix A X * B) r c := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [colMix, hcW, ↓reduceIte]
    rw [heq, hPB]
    rw [Finset.mem_symmDiff] at hcW
    unfold colMix colMixC
    rcases hcW with ⟨hcX, hcZ⟩ | ⟨hcZ, hcX⟩
    · simp only [hcX, hcZ, ↓reduceIte]
    · simp only [hcX, hcZ, ↓reduceIte]
  · have heq : ∑ k : V, colMix A X r k * colMix B (symmDiff X Z) k c = colMix A X r c := by
      have h1 : ∀ k : V, colMix A X r k * colMix B (symmDiff X Z) k c =
          if k = c then colMix A X r c else 0 := by
        intro k
        simp only [colMix, hcW, ↓reduceIte]
        by_cases hkc : k = c
        · subst hkc; simp [Matrix.one_apply]
        · simp [Matrix.one_apply_ne hkc, hkc]
      simp_rw [h1]
      simp
    rw [heq]
    have hiff : c ∈ X ↔ c ∈ Z := by
      rw [Finset.mem_symmDiff] at hcW
      tauto
    unfold colMix
    by_cases hcZ : c ∈ Z
    · have hcX : c ∈ X := hiff.mpr hcZ
      simp only [hcX, hcZ, ↓reduceIte]
    · have hcX : c ∉ X := fun h => hcZ (hiff.mp h)
      simp only [hcX, hcZ, ↓reduceIte]

theorem pivot_exists {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V K)
    (hskew : ∀ i j, A i j = -A j i) (X : Finset V)
    (hdet : (A.submatrix (fun i : {u // u ∈ X} => i.val) (fun j : {v // v ∈ X} => j.val)).det ≠ 0) :
    ∃ B : Matrix V V K,
      (∀ i j, B i j = -B j i) ∧
      ∀ Z : Finset V,
        (A.submatrix (fun i : {u // u ∈ Z} => i.val) (fun j : {v // v ∈ Z} => j.val)).det =
        (A.submatrix (fun i : {u // u ∈ X} => i.val) (fun j : {v // v ∈ X} => j.val)).det *
        (B.submatrix (fun i : {u // u ∈ symmDiff X Z} => i.val) (fun j : {v // v ∈ symmDiff X Z} => j.val)).det := by
  let P := colMix A X
  let Q := colMixC A X
  have hPdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, det_colMix]
    exact hdet
  let B := P⁻¹ * Q
  have hPB : P * B = Q := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul]
  have hBskew : ∀ i j, B i j = -B j i := by
    have hrel := colMix_skew_rel A hskew X
    change P * Qᵀ + Q * Pᵀ = 0 at hrel
    have h1 : P * (B + Bᵀ) * Pᵀ = 0 := by
      calc P * (B + Bᵀ) * Pᵀ
          = (P * B) * Pᵀ + P * (Bᵀ * Pᵀ) := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc P Bᵀ Pᵀ]
        _ = Q * Pᵀ + P * Qᵀ := by rw [← Matrix.transpose_mul P B, hPB]
        _ = P * Qᵀ + Q * Pᵀ := add_comm _ _
        _ = 0 := hrel
    have hPtdet : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPdet
    have h2 : B + Bᵀ = 0 := by
      have h3 := congrArg (fun M => P⁻¹ * M * (Pᵀ)⁻¹) h1
      rw [Matrix.mul_zero, Matrix.zero_mul] at h3
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv Pᵀ hPtdet, Matrix.mul_one,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul] at h3
      exact h3
    intro i j
    have hij := congrArg (fun M : Matrix V V K => M i j) h2
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
    exact eq_neg_of_add_eq_zero_left hij
  refine ⟨B, hBskew, fun Z => ?_⟩
  have hmul := pivot_mul_colMix A B X Z hPB
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, det_colMix, det_colMix, det_colMix] at hdet_eq
  exact hdet_eq.symm

theorem det_submatrix_equiv {α β V R : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (e : α ≃ β) (f : β → V) (A : Matrix V V R) :
    (A.submatrix (fun a => f (e a)) (fun b => f (e b))).det =
    (A.submatrix f f).det := by
  rw [← Matrix.det_reindex_self e]
  refine congrArg Matrix.det ?_
  ext a b
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

theorem skew_diag_zero {V : Type} (B : Matrix V V K) (hskew : ∀ i j, B i j = -B j i) (i : V) :
    B i i = 0 := by
  have h := hskew i i
  have h2 : (2 : K) * B i i = 0 := by
    calc (2 : K) * B i i = B i i + B i i := two_mul _
      _ = B i i + (-B i i) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem det_pair_skew {V : Type} [DecidableEq V] (B : Matrix V V K)
    (hskew : ∀ i j, B i j = -B j i) (i j : V) (hne : i ≠ j) :
    (B.submatrix (fun a : {u // u ∈ ({i, j} : Finset V)} => a.val)
                 (fun b : {v // v ∈ ({i, j} : Finset V)} => b.val)).det = B i j * B i j := by
  let S : Finset V := {i, j}
  let e : Fin 2 ≃ {u // u ∈ S} :=
    { toFun := fun k => if k = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
      invFun := fun u => if u.val = i then 0 else 1
      left_inv := fun k => by fin_cases k <;> simp [hne.symm]
      right_inv := fun u => by
        rcases Finset.mem_insert.mp u.2 with h1 | h2
        · apply Subtype.ext; simp [h1]
        · have h2' : u.val = j := Finset.mem_singleton.mp h2
          apply Subtype.ext; simp [h2', hne.symm] }
  rw [← Matrix.det_reindex_self e.symm]
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [skew_diag_zero B hskew i, skew_diag_zero B hskew j, hskew j i]
  ring

theorem symmDiff_sdiff_pair {V : Type} [DecidableEq V] (X Y : Finset V) (i j : V)
    (hi : i ∈ symmDiff X Y) (hj : j ∈ symmDiff X Y) :
    symmDiff X (symmDiff Y {i, j}) = symmDiff X Y \ {i, j} := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi hj ⊢
  by_cases hzi : z = i
  · subst hzi; tauto
  · by_cases hzj : z = j
    · subst hzj; tauto
    · tauto

theorem symmDiff_univ_sdiff {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    symmDiff (Finset.univ : Finset α) (Finset.univ \ S) = S := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_univ, Finset.mem_sdiff, true_and]
  tauto

theorem skew_exchange {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V K)
    (hskew : ∀ i j, A i j = -A j i) (X Y : Finset V) (u v : Int)
    (hu : ord (A.submatrix (fun i : {a // a ∈ X} => i.val) (fun j : {b // b ∈ X} => j.val)).det (2 * u))
    (hv : ord (A.submatrix (fun i : {a // a ∈ Y} => i.val) (fun j : {b // b ∈ Y} => j.val)).det (2 * v))
    (i : V) (hi : i ∈ symmDiff X Y) :
    ∃ j ∈ symmDiff X Y, j ≠ i ∧ ∃ u' v' : Int,
      ord (A.submatrix (fun a : {c // c ∈ symmDiff X {i, j}} => a.val)
                       (fun b : {c // c ∈ symmDiff X {i, j}} => b.val)).det (2 * u') ∧
      ord (A.submatrix (fun a : {c // c ∈ symmDiff Y {i, j}} => a.val)
                       (fun b : {c // c ∈ symmDiff Y {i, j}} => b.val)).det (2 * v') ∧
      u' + v' ≤ u + v := by
  have hdetX : (A.submatrix (fun a : {c // c ∈ X} => a.val) (fun b : {c // c ∈ X} => b.val)).det ≠ 0 :=
    ord_ne_zero hu
  obtain ⟨B, hBskew, hBdet⟩ := pivot_exists A hskew X hdetX
  set D : Finset V := symmDiff X Y
  let M : Matrix {c // c ∈ D} {c // c ∈ D} K :=
    B.submatrix (fun a : {c // c ∈ D} => a.val) (fun b : {c // c ∈ D} => b.val)
  have hMskew : ∀ a b, M a b = -M b a := fun a b => hBskew a.val b.val
  have hdetY : (A.submatrix (fun a : {c // c ∈ Y} => a.val) (fun b : {c // c ∈ Y} => b.val)).det =
      (A.submatrix (fun a : {c // c ∈ X} => a.val) (fun b : {c // c ∈ X} => b.val)).det * M.det := hBdet Y
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdetY
    exact ord_ne_zero hv hdetY
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_ne
  have hN_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMunit
  have hMskew_mat : Mᵀ = -M := by ext a b; simp [hMskew b a]
  have hMinv_skew : ∀ a b, M⁻¹ a b = -M⁻¹ b a := by
    have h1 : M⁻¹ᵀ = -M⁻¹ := by
      have hmul : M * M⁻¹ᵀ = -1 := by
        calc M * M⁻¹ᵀ = -(Mᵀ * M⁻¹ᵀ) := by rw [hMskew_mat, Matrix.neg_mul, neg_neg]
          _ = -(M⁻¹ * M)ᵀ := by rw [Matrix.transpose_mul]
          _ = -(1 : Matrix {c // c ∈ D} {c // c ∈ D} K)ᵀ := by rw [Matrix.nonsing_inv_mul M hMunit]
          _ = -1 := by rw [Matrix.transpose_one]
      have h2 := congrArg (fun X => M⁻¹ * X) hmul
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hMunit, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at h2
      exact h2
    intro a b
    have h2 := congrArg (fun X : Matrix {c // c ∈ D} {c // c ∈ D} K => X b a) h1
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h2
  have hMinv_det : ∀ Z : Finset {c // c ∈ D},
      (M.submatrix (fun a : {x // x ∈ Z} => a.val) (fun b : {y // y ∈ Z} => b.val)).det =
      M.det *
      (M⁻¹.submatrix (fun a : {x // x ∈ symmDiff Finset.univ Z} => a.val)
                     (fun b : {y // y ∈ symmDiff Finset.univ Z} => b.val)).det := by
    intro Z
    have hPB : colMix M Finset.univ * M⁻¹ = colMixC M Finset.univ := by
      have h1 : colMix M Finset.univ = M := by ext a b; simp [colMix]
      have h2 : colMixC M Finset.univ = 1 := by ext a b; simp [colMixC]
      rw [h1, h2, hN_inv]
    have hmul := pivot_mul_colMix M M⁻¹ Finset.univ Z hPB
    have hdet_eq := congrArg Matrix.det hmul
    have h1 : colMix M Finset.univ = M := by ext a b; simp [colMix]
    rw [Matrix.det_mul, h1, det_colMix, det_colMix] at hdet_eq
    exact hdet_eq.symm
  let i' : {c // c ∈ D} := ⟨i, hi⟩
  have hrow_sum : ∑ j' : {c // c ∈ D}, M i' j' * M⁻¹ j' i' = 1 := by
    have h := congrArg (fun X : Matrix {c // c ∈ D} {c // c ∈ D} K => X i' i') hN_inv
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  obtain ⟨j', _, w, hw, hwle⟩ := ord_sum_eq_one Finset.univ (fun j' => M i' j' * M⁻¹ j' i') hrow_sum
  have hprod_ne : M i' j' * M⁻¹ j' i' ≠ 0 := ord_ne_zero hw
  have hMij_ne : M i' j' ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hNji_ne : M⁻¹ j' i' ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hne' : j' ≠ i' := by
    intro heq
    subst heq
    exact hMij_ne (skew_diag_zero M hMskew i')
  have hne : j'.val ≠ i := fun h => hne' (Subtype.ext h)
  obtain ⟨α, hα⟩ := ord_exists (M i' j') hMij_ne
  obtain ⟨γ, hγ⟩ := ord_exists (M⁻¹ j' i') hNji_ne
  have hw_eq : α + γ = w := ord_unique (ord_mul hα hγ) hw
  have hNij : ord (M⁻¹ i' j') γ := by
    rw [hMinv_skew i' j']
    exact ord_neg hγ
  refine ⟨j'.val, j'.2, hne, u + α, v + γ, ?_, ?_, by omega⟩
  · have hsymX : symmDiff X (symmDiff X ({i, j'.val} : Finset V)) = {i, j'.val} :=
      symmDiff_symmDiff_cancel_left X {i, j'.val}
    have hdetX' := hBdet (symmDiff X {i, j'.val})
    rw [hsymX, det_pair_skew B hBskew i j'.val hne.symm] at hdetX'
    rw [hdetX']
    have h2u : 2 * (u + α) = 2 * u + (α + α) := by omega
    rw [h2u]
    exact ord_mul hu (ord_mul hα hα)
  · have hsymY : symmDiff X (symmDiff Y ({i, j'.val} : Finset V)) = D \ {i, j'.val} :=
      symmDiff_sdiff_pair X Y i j'.val hi j'.2
    have hdetY' := hBdet (symmDiff Y {i, j'.val})
    rw [hsymY] at hdetY'
    let Z : Finset {c // c ∈ D} := Finset.univ \ {i', j'}
    have hsymZ : symmDiff (Finset.univ : Finset {c // c ∈ D}) Z = {i', j'} :=
      symmDiff_univ_sdiff {i', j'}
    have hdetMZ := hMinv_det Z
    rw [hsymZ, det_pair_skew M⁻¹ hMinv_skew i' j' hne'.symm] at hdetMZ
    have hdet_BD :
        (B.submatrix (fun a : {c // c ∈ D \ {i, j'.val}} => a.val)
                     (fun b : {c // c ∈ D \ {i, j'.val}} => b.val)).det =
        (M.submatrix (fun a : {x // x ∈ Z} => a.val) (fun b : {y // y ∈ Z} => b.val)).det := by
      let e : {c // c ∈ D \ {i, j'.val}} ≃ {x : {c // c ∈ D} // x ∈ Z} :=
        { toFun := fun a => ⟨⟨a.val, (Finset.mem_sdiff.mp a.2).1⟩, by
            simp only [Z, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
            have hnot := (Finset.mem_sdiff.mp a.2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
            intro h; rcases h with h1 | h2
            · exact hnot (Or.inl (congrArg Subtype.val h1))
            · exact hnot (Or.inr (congrArg Subtype.val h2))⟩
          invFun := fun x => ⟨x.val.val, by
            refine Finset.mem_sdiff.mpr ⟨x.val.2, ?_⟩
            have hnot := (Finset.mem_sdiff.mp x.2).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
            intro h; rcases h with h1 | h2
            · exact hnot (Or.inl (Subtype.ext h1))
            · exact hnot (Or.inr (Subtype.ext h2))⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      have h1 := det_submatrix_equiv e (fun x : {x : {c // c ∈ D} // x ∈ Z} => x.val.val) B
      calc (B.submatrix (fun a : {c // c ∈ D \ {i, j'.val}} => a.val)
                        (fun b : {c // c ∈ D \ {i, j'.val}} => b.val)).det
          = (B.submatrix (fun a => (e a).val.val) (fun b => (e b).val.val)).det := rfl
        _ = (B.submatrix (fun x : {x : {c // c ∈ D} // x ∈ Z} => x.val.val)
                         (fun y : {x : {c // c ∈ D} // x ∈ Z} => y.val.val)).det := h1
        _ = (M.submatrix (fun a : {x // x ∈ Z} => a.val) (fun b : {y // y ∈ Z} => b.val)).det := rfl
    rw [hdet_BD, hdetMZ, ← mul_assoc, ← hdetY] at hdetY'
    rw [hdetY']
    have h2v : 2 * (v + γ) = 2 * v + (γ + γ) := by omega
    rw [h2v]
    exact ord_mul hv (ord_mul hNij hNij)

theorem card_symmDiff_mod_two {α : Type} [DecidableEq α] (S1 S2 : Finset α) :
    (symmDiff S1 S2).card % 2 = (S1.card + S2.card) % 2 := by
  have h1 : S1 \ S2 ∪ S2 \ S1 = symmDiff S1 S2 := rfl
  have hdisj : Disjoint (S1 \ S2) (S2 \ S1) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff S1 S2).card = (S1 \ S2).card + (S2 \ S1).card := by
    rw [← h1, Finset.card_union_of_disjoint hdisj]
  have hs1 : (S1 \ S2).card + (S1 ∩ S2).card = S1.card := Finset.card_sdiff_add_card_inter S1 S2
  have hs2 : (S2 \ S1).card + (S2 ∩ S1).card = S2.card := Finset.card_sdiff_add_card_inter S2 S1
  have hinter : (S1 ∩ S2).card = (S2 ∩ S1).card := by rw [Finset.inter_comm]
  omega

theorem det_submatrix_iff {V R : Type} {hR : CommRing R} (A : Matrix V V R)
    {P Q : V → Prop} {hFP : Fintype {u // P u}} {hFQ : Fintype {u // Q u}}
    {hDP : DecidableEq {u // P u}} {hDQ : DecidableEq {u // Q u}}
    (h : ∀ v, P v ↔ Q v) :
    (A.submatrix (fun i : {u // P u} => i.val) (fun j : {v // P v} => j.val)).det =
    (A.submatrix (fun i : {u // Q u} => i.val) (fun j : {v // Q v} => j.val)).det :=
  @det_submatrix_equiv _ _ _ _ hFP hFQ hDP hDQ hR (Equiv.subtypeEquivRight h) (fun i : {u // Q u} => i.val) A

theorem proved :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let K := FractionRing (Polynomial ℚ)
    let inc := algebraMap (Polynomial ℚ) K
    let ord := fun (u : K) (v : Int) =>
      ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
        u * inc q = (inc Polynomial.X)^v * inc p
    ∀ t : Nat,
      let minor := fun (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) =>
        let diff := Finset.univ.filter (fun i : Fin t => x i ≠ b i)
        let use := fun a : Option (Fin t) => a.elim (diff.card % 2 = 1) (fun i => i ∈ diff)
        Matrix.det (A.submatrix (fun i : {u // use u} => i.val) (fun i : {v // use v} => i.val))
      ∀ (b : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
      (∀ i j, A i j = -A j i) →
      ∀ (x y : Fin t → Bool) (u v : Int),
      ord (minor b x A) (2*u) → ord (minor b y A) (2*v) →
      let diff := Finset.univ.filter (fun i : Fin t => x i ≠ y i)
      let D := Finset.univ.filter (fun i : Option (Fin t) =>
        i.elim (diff.card % 2 = 1) (fun j => j ∈ diff))
      ∀ i ∈ D, ∃ j ∈ D, j ≠ i ∧ ∃ u' v' : Int,
        let toggle := fun (w : Fin t → Bool) (a : Fin t) =>
          if some a = i ∨ some a = j then !(w a) else w a
        ord (minor b (toggle x) A) (2*u') ∧ ord (minor b (toggle y) A) (2*v') ∧
        u'+v' ≤ u+v := by
  classical
  intro K' inc' ord' t minor b A hskew x y u v hu hv diff D i hi
  let diffOf : (Fin t → Bool) → Finset (Fin t) := fun w => Finset.univ.filter fun a => w a ≠ b a
  let useSet : (Fin t → Bool) → Finset (Option (Fin t)) := fun w =>
    Finset.univ.filter fun a : Option (Fin t) => a.elim ((diffOf w).card % 2 = 1) (fun k => k ∈ diffOf w)
  have hminor_eq : ∀ w : Fin t → Bool,
      minor b w A = (A.submatrix (fun p : {c // c ∈ useSet w} => p.val)
                                 (fun q : {c // c ∈ useSet w} => q.val)).det := by
    intro w
    dsimp only [minor]
    have hdiff_eq : @Finset.filter (Fin t) (fun i => w i ≠ b i) (fun i => Classical.propDecidable _) Finset.univ = diffOf w := by
      ext a
      simp only [diffOf, Finset.mem_filter, Finset.mem_univ, true_and]
    refine det_submatrix_iff A fun a => ?_
    simp only [useSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdiff_eq]
    cases a <;> simp [diffOf]
  have hdiff_symm : symmDiff (diffOf x) (diffOf y) = diff := by
    ext a
    simp only [diffOf, diff, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x a <;> cases y a <;> cases b a <;> decide
  have hD_eq : symmDiff (useSet x) (useSet y) = D := by
    ext a
    simp only [useSet, D, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a with
    | none =>
      simp only [Option.elim_none]
      have hmod := card_symmDiff_mod_two (diffOf x) (diffOf y)
      rw [hdiff_symm] at hmod
      omega
    | some k =>
      simp only [Option.elim_some, diffOf, diff, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x k <;> cases y k <;> cases b k <;> decide
  have htoggle_use : ∀ (w : Fin t → Bool) (j : Option (Fin t)), j ≠ i →
      ∀ (w' : Fin t → Bool),
        (∀ a, w' a = if some a = i ∨ some a = j then !(w a) else w a) →
        useSet w' = symmDiff (useSet w) {i, j} := by
    intro w j hji w' hw'
    let T : Finset (Fin t) := Finset.univ.filter fun a => some a = i ∨ some a = j
    have hdiff_t : diffOf w' = symmDiff (diffOf w) T := by
      ext a
      simp only [diffOf, T, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw' a]
      by_cases h : some a = i ∨ some a = j
      · simp only [h, ↓reduceIte]
        cases w a <;> cases b a <;> simp
      · simp only [h, ↓reduceIte]
        tauto
    have hT_par : (T.card % 2 = 1) ↔ (none ∈ ({i, j} : Finset (Option (Fin t)))) := by
      cases i with
      | none =>
        cases j with
        | none => exact absurd rfl hji
        | some a0 =>
          have hT : T = {a0} := by
            ext a
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Option.some.injEq, false_or, reduceCtorEq]
          rw [hT]; simp
      | some a0 =>
        cases j with
        | none =>
          have hT : T = {a0} := by
            ext a
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Option.some.injEq, or_false, reduceCtorEq]
          rw [hT]; simp
        | some a1 =>
          have hne01 : a0 ≠ a1 := fun heq => hji (by rw [heq])
          have hT : T = {a0, a1} := by
            ext a
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Option.some.injEq]
          rw [hT, Finset.card_pair hne01]
          simp
    ext a
    simp only [useSet, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a with
    | none =>
      simp only [Option.elim_none]
      have hmod := card_symmDiff_mod_two (diffOf w) T
      rw [← hdiff_t] at hmod
      constructor
      · intro h1
        by_cases hmem : none ∈ ({i, j} : Finset (Option (Fin t)))
        · right; exact ⟨hmem, by have := hT_par.mpr hmem; omega⟩
        · left; exact ⟨by have : T.card % 2 ≠ 1 := fun ht => hmem (hT_par.mp ht); omega, hmem⟩
      · rintro (⟨hw1, hmem⟩ | ⟨hmem, hwn⟩)
        · have : T.card % 2 ≠ 1 := fun ht => hmem (hT_par.mp ht); omega
        · have := hT_par.mpr hmem; omega
    | some k =>
      simp only [Option.elim_some, Finset.mem_insert, Finset.mem_singleton]
      rw [hdiff_t, Finset.mem_symmDiff]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hminor_eq x] at hu
  rw [hminor_eq y] at hv
  have hi' : i ∈ symmDiff (useSet x) (useSet y) := hD_eq.symm ▸ hi
  obtain ⟨j, hj, hji, u', v', hu', hv', hle⟩ := skew_exchange A hskew (useSet x) (useSet y) u v hu hv i hi'
  refine ⟨j, hD_eq ▸ hj, hji, u', v', ?_, ?_, hle⟩
  · dsimp only
    rw [hminor_eq, htoggle_use x j hji _ (fun a => by by_cases h : some a = i ∨ some a = j <;> simp [h])]
    exact hu'
  · dsimp only
    rw [hminor_eq, htoggle_use y j hji _ (fun a => by by_cases h : some a = i ∨ some a = j <;> simp [h])]
    exact hv'

end

end PEqualNP.Outside.L_lib_2524_aux

theorem PEqualNP.Outside.L_lib_2524 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let K := FractionRing (Polynomial ℚ)
  let inc := algebraMap (Polynomial ℚ) K
  let ord := fun (u : K) (v : Int) =>
    ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
      u * inc q = (inc Polynomial.X)^v * inc p
  ∀ t : Nat,
    let minor := fun (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) =>
      let diff := Finset.univ.filter (fun i : Fin t => x i ≠ b i)
      let use := fun a : Option (Fin t) => a.elim (diff.card % 2 = 1) (fun i => i ∈ diff)
      Matrix.det (A.submatrix (fun i : {u // use u} => i.val) (fun i : {v // use v} => i.val))
    ∀ (b : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
    (∀ i j, A i j = -A j i) →
    ∀ (x y : Fin t → Bool) (u v : Int),
    ord (minor b x A) (2*u) → ord (minor b y A) (2*v) →
    let diff := Finset.univ.filter (fun i : Fin t => x i ≠ y i)
    let D := Finset.univ.filter (fun i : Option (Fin t) =>
      i.elim (diff.card % 2 = 1) (fun j => j ∈ diff))
    ∀ i ∈ D, ∃ j ∈ D, j ≠ i ∧ ∃ u' v' : Int,
      let toggle := fun (w : Fin t → Bool) (a : Fin t) =>
        if some a = i ∨ some a = j then !(w a) else w a
      ord (minor b (toggle x) A) (2*u') ∧ ord (minor b (toggle y) A) (2*v') ∧
      u'+v' ≤ u+v :=
  PEqualNP.Outside.L_lib_2524_aux.proved
