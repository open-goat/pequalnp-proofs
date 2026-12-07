import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_751

open MvPolynomial PEqualNP.ProofComplexity

section General

variable {V : Type}

def degM (m : V →₀ ℕ) : ℕ := m.sum (fun _ k => k)

lemma degM_zero : degM (0 : V →₀ ℕ) = 0 := by
  simp [degM]

lemma degM_single (v : V) (k : ℕ) : degM (Finsupp.single v k) = k := by
  simp [degM]

lemma degM_add (m₁ m₂ : V →₀ ℕ) : degM (m₁ + m₂) = degM m₁ + degM m₂ := by
  unfold degM
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma degM_eq_one_iff [DecidableEq V] (m : V →₀ ℕ) :
    degM m = 1 ↔ ∃ w : V, m = Finsupp.single w 1 := by
  constructor
  · intro h
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : degM m = 0 := by simp [degM, Finsupp.sum, hempty]
      omega
    rcases hne with ⟨w, hw⟩
    have hwpos : 1 ≤ m w := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw))
    have hle : m w ≤ degM m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
    have hmw : m w = 1 := by omega
    refine ⟨w, ?_⟩
    ext x
    by_cases hxw : x = w
    · subst hxw; simp [hmw]
    · have hwx : w ≠ x := fun h => hxw h.symm
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => (hwx heq).elim)]
      by_contra hx0
      have hx : x ∈ m.support := Finsupp.mem_support_iff.mpr hx0
      have hsub : ({w, x} : Finset V) ⊆ m.support := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hsum : ∑ y ∈ ({w, x} : Finset V), m y ≤ ∑ y ∈ m.support, m y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hwx] at hsum
      have hxpos : 1 ≤ m x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
      change m w + m x ≤ degM m at hsum
      omega
  · rintro ⟨w, rfl⟩
    exact degM_single w 1

noncomputable def linEval (f : (V →₀ ℕ) → ZMod 3) (p : MvPolynomial V (ZMod 3)) : ZMod 3 :=
  ∑ m ∈ p.support, p.coeff m * f m

lemma linEval_eq_sum_subset (f : (V →₀ ℕ) → ZMod 3) (p : MvPolynomial V (ZMod 3))
    (s : Finset (V →₀ ℕ)) (hs : p.support ⊆ s) :
    linEval f p = ∑ m ∈ s, p.coeff m * f m := by
  unfold linEval
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  have h0 : p.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
  rw [h0, zero_mul]

lemma linEval_zero (f : (V →₀ ℕ) → ZMod 3) : linEval f 0 = 0 := by
  simp [linEval]

variable [DecidableEq V]

lemma linEval_add (f : (V →₀ ℕ) → ZMod 3) (p q : MvPolynomial V (ZMod 3)) :
    linEval f (p + q) = linEval f p + linEval f q := by
  set s := p.support ∪ q.support
  have hsp : p.support ⊆ s := Finset.subset_union_left
  have hsq : q.support ⊆ s := Finset.subset_union_right
  have hspq : (p + q).support ⊆ s := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hnot
    have hp0 : p.coeff m = 0 := by
      by_contra hne
      exact hnot (hsp (MvPolynomial.mem_support_iff.mpr hne))
    have hq0 : q.coeff m = 0 := by
      by_contra hne
      exact hnot (hsq (MvPolynomial.mem_support_iff.mpr hne))
    have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [hadd, hp0, hq0, add_zero] at hm
    exact hm rfl
  rw [linEval_eq_sum_subset f (p + q) s hspq,
      linEval_eq_sum_subset f p s hsp,
      linEval_eq_sum_subset f q s hsq,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hadd, add_mul]

lemma linEval_sub (f : (V →₀ ℕ) → ZMod 3) (p q : MvPolynomial V (ZMod 3)) :
    linEval f (p - q) = linEval f p - linEval f q := by
  have h : p - q + q = p := sub_add_cancel p q
  have h1 := linEval_add f (p - q) q
  rw [h] at h1
  exact eq_sub_of_add_eq h1.symm

omit [DecidableEq V] in
lemma linEval_smul (f : (V →₀ ℕ) → ZMod 3) (c : ZMod 3) (p : MvPolynomial V (ZMod 3)) :
    linEval f (c • p) = c * linEval f p := by
  have hsub : (c • p).support ⊆ p.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, mul_zero] at hm
    exact hm rfl
  rw [linEval_eq_sum_subset f (c • p) p.support hsub, linEval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

lemma linEval_monomial (f : (V →₀ ℕ) → ZMod 3) (m : V →₀ ℕ) (c : ZMod 3) :
    linEval f (monomial m c) = c * f m := by
  have hsub : (monomial m c).support ⊆ {m} := by
    intro x hx
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
    rw [Finset.mem_singleton]
    by_contra hne
    have hmx : m ≠ x := fun h => hne h.symm
    rw [ite_eq_right_iff.mpr (fun h => (hmx h).elim)] at hx
    exact hx rfl
  rw [linEval_eq_sum_subset f (monomial m c) {m} hsub, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

lemma linEval_one (f : (V →₀ ℕ) → ZMod 3) : linEval f 1 = f 0 := by
  have h1 : (1 : MvPolynomial V (ZMod 3)) = monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', map_one]
  rw [h1, linEval_monomial, one_mul]

lemma linEval_X (f : (V →₀ ℕ) → ZMod 3) (v : V) :
    linEval f (X v) = f (Finsupp.single v 1) := by
  rw [MvPolynomial.X, linEval_monomial, one_mul]

omit [DecidableEq V] in
lemma edge_ax_expand (u v : V) :
    (X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1 =
      monomial (Finsupp.single u 2) 1 +
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 +
      monomial (Finsupp.single v 2) 1 -
      monomial 0 1 := by
  have h3 : (3 : MvPolynomial V (ZMod 3)) = 0 := by
    rw [← map_ofNat (C : ZMod 3 →+* MvPolynomial V (ZMod 3)) 3]
    have hz : (3 : ZMod 3) = 0 := by decide
    rw [hz, map_zero]
  have halg : (X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1 =
      X u ^ 2 + X u * X v + X v ^ 2 - 1 := by
    linear_combination -(X u * X v) * h3
  have hx2 : ∀ x : V, (X x : MvPolynomial V (ZMod 3)) ^ 2 = monomial (Finsupp.single x 2) 1 := by
    intro x
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hxy : (X u : MvPolynomial V (ZMod 3)) * X v =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have h1 : (1 : MvPolynomial V (ZMod 3)) = monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', map_one]
  rw [halg, hx2 u, hx2 v, hxy]
  conv_lhs => rw [h1]

omit [DecidableEq V] in
lemma mulX_edge_ax_expand (j u v : V) :
    X j * ((X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1) =
      monomial (Finsupp.single j 1 + Finsupp.single u 2) 1 +
      monomial (Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1) 1 +
      monomial (Finsupp.single j 1 + Finsupp.single v 2) 1 -
      monomial (Finsupp.single j 1) 1 := by
  rw [edge_ax_expand u v, mul_sub, mul_add, mul_add]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_zero, add_assoc]

def tMon (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (m : V →₀ ℕ) : ZMod 3 :=
  if degM m ≠ 3 then 0
  else if m w = 3 then 1
  else if m w = 1 then
    if ∃ a ∈ m.support, m a = 2 ∧ ¬ G.Adj a w then 1
    else if m.support.card = 3 ∧
            (∀ u ∈ m.support.erase w, ¬ G.Adj w u) ∧
            (∃ u ∈ m.support.erase w, ∃ v ∈ m.support.erase w, G.Adj u v) then 2
    else 0
  else 0

lemma tMon_single_three (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) :
    tMon G w (Finsupp.single v 3) = if w = v then 1 else 0 := by
  unfold tMon
  rw [degM_single]
  by_cases hwv : w = v
  · subst hwv
    simp
  · have hvw : v ≠ w := fun h => hwv h.symm
    have h0 : (Finsupp.single v 3) w = 0 := by
      simp [hvw]
    simp [hwv, h0]

lemma tMon_two_one (G : SimpleGraph V) [DecidableRel G.Adj] (w a b : V) (hab : a ≠ b) :
    tMon G w (Finsupp.single a 2 + Finsupp.single b 1) =
      if w = b ∧ ¬ G.Adj a b then 1 else 0 := by
  set m := Finsupp.single a 2 + Finsupp.single b 1
  have hdeg : degM m = 3 := by simp [m, degM_add, degM_single]
  have hma : m a = 2 := by simp [m, hab.symm]
  have hmb : m b = 1 := by simp [m, hab]
  have hsupp : m.support = {a, b} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · by_cases hxb : x = b
      · subst hxb; simp [hmb]
      · have hax : a ≠ x := fun h => hxa h.symm
        have hbx : b ≠ x := fun h => hxb h.symm
        have hmx : m x = 0 := by simp [m, hax, hbx]
        simp [hxa, hxb, hmx]
  have hcard : m.support.card = 2 := by rw [hsupp, Finset.card_pair hab]
  unfold tMon
  rw [hdeg]
  by_cases hwb : w = b
  · subst hwb
    rw [hmb]
    have hex : (∃ x ∈ m.support, m x = 2 ∧ ¬ G.Adj x w) ↔ ¬ G.Adj a w := by
      rw [hsupp]
      constructor
      · rintro ⟨x, hx, hx2, hna⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hna
        · omega
      · intro hna
        exact ⟨a, by simp, hma, hna⟩
    simp only [ne_eq, not_true_eq_false, ite_false, show (1 : ℕ) ≠ 3 by decide, ite_true, true_and]
    by_cases hna : ¬ G.Adj a w
    · rw [ite_eq_left_iff.mpr (fun h => (h (hex.mpr hna)).elim),
          ite_eq_left_iff.mpr (fun h => (h hna).elim)]
    · rw [ite_eq_right_iff.mpr (fun h => (hna (hex.mp h)).elim),
          ite_eq_right_iff.mpr (fun h => by omega),
          ite_eq_right_iff.mpr (fun h => (hna h).elim)]
  · by_cases hwa : w = a
    · subst hwa
      simp [hma, hwb]
    · have haw : a ≠ w := fun h => hwa h.symm
      have hbw : b ≠ w := fun h => hwb h.symm
      have hmw : m w = 0 := by simp [m, haw, hbw]
      simp [hmw, hwb]

lemma tMon_triple (G : SimpleGraph V) [DecidableRel G.Adj] (w j u v : V)
    (hju : j ≠ u) (hjv : j ≠ v) (huv : u ≠ v) (hadj : G.Adj u v) :
    tMon G w (Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1) =
      if w = j ∧ ¬ G.Adj j u ∧ ¬ G.Adj j v then 2 else 0 := by
  set m := Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1
  have hdeg : degM m = 3 := by simp [m, degM_add, degM_single]
  have hmj : m j = 1 := by simp [m, hju.symm, hjv.symm]
  have hmu : m u = 1 := by simp [m, hju, huv.symm]
  have hmv : m v = 1 := by simp [m, hjv, huv]
  have hsupp : m.support = {j, u, v} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxj : x = j
    · subst hxj; simp [hmj]
    · by_cases hxu : x = u
      · subst hxu; simp [hmu]
      · by_cases hxv : x = v
        · subst hxv; simp [hmv]
        · have hjx : j ≠ x := fun h => hxj h.symm
          have hux : u ≠ x := fun h => hxu h.symm
          have hvx : v ≠ x := fun h => hxv h.symm
          have hmx : m x = 0 := by simp [m, hjx, hux, hvx]
          simp [hxj, hxu, hxv, hmx]
  have hcard : m.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hju, hjv]), Finset.card_pair huv]
  have hno2 : ∀ x ∈ m.support, m x ≠ 2 := by
    intro x hx
    rw [hsupp] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hnotex : ∀ y, ¬ ∃ x ∈ m.support, m x = 2 ∧ ¬ G.Adj x y := by
    rintro y ⟨x, hx, hx2, _⟩
    exact hno2 x hx hx2
  unfold tMon
  rw [hdeg]
  by_cases hwj : w = j
  · subst hwj
    rw [hmj]
    have herase : m.support.erase w = {u, v} := by
      rw [hsupp]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact (hne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hju.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hjv.symm, Or.inr (Or.inr rfl)⟩
    have hexadj : ∃ x ∈ m.support.erase w, ∃ y ∈ m.support.erase w, G.Adj x y := by
      rw [herase]
      exact ⟨u, by simp, v, by simp, hadj⟩
    have hno : (∀ x ∈ m.support.erase w, ¬ G.Adj w x) ↔ (¬ G.Adj w u ∧ ¬ G.Adj w v) := by
      rw [herase]
      simp
    simp only [ne_eq, not_true_eq_false, ite_false, show (1 : ℕ) ≠ 3 by decide, ite_true, true_and]
    by_cases hna : ¬ G.Adj w u ∧ ¬ G.Adj w v
    · rw [ite_eq_right_iff.mpr (fun h => (hnotex w h).elim),
          ite_eq_left_iff.mpr (fun h => (h ⟨hcard, hno.mpr hna, hexadj⟩).elim),
          ite_eq_left_iff.mpr (fun h => (h hna).elim)]
    · rw [ite_eq_right_iff.mpr (fun h => (hnotex w h).elim),
          ite_eq_right_iff.mpr (fun h => (hna (hno.mp h.2.1)).elim),
          ite_eq_right_iff.mpr (fun h => (hna h).elim)]
  · by_cases hwu : w = u
    · subst hwu
      rw [hmu]
      have hvmem : v ∈ m.support.erase w := by
        rw [Finset.mem_erase, hsupp]
        exact ⟨huv.symm, by simp⟩
      have hbad : ¬ ∀ x ∈ m.support.erase w, ¬ G.Adj w x := by
        intro h
        exact h v hvmem hadj
      simp only [ne_eq, not_true_eq_false, ite_false, show (1 : ℕ) ≠ 3 by decide, ite_true,
        hwj, false_and]
      split_ifs with h1 h2
      · exact (hnotex w h1).elim
      · exact (hbad h2.2.1).elim
      · rfl
    · by_cases hwv : w = v
      · subst hwv
        rw [hmv]
        have humem : u ∈ m.support.erase w := by
          rw [Finset.mem_erase, hsupp]
          exact ⟨huv, by simp⟩
        have hbad : ¬ ∀ x ∈ m.support.erase w, ¬ G.Adj w x := by
          intro h
          exact h u humem hadj.symm
        simp only [ne_eq, not_true_eq_false, ite_false, show (1 : ℕ) ≠ 3 by decide, ite_true,
          hwj, false_and]
        split_ifs with h1 h2
        · exact (hnotex w h1).elim
        · exact (hbad h2.2.1).elim
        · rfl
      · have hjw : j ≠ w := fun h => hwj h.symm
        have huw : u ≠ w := fun h => hwu h.symm
        have hvw : v ≠ w := fun h => hwv h.symm
        have hmw : m w = 0 := by simp [m, hjw, huw, hvw]
        simp [hmw, hwj]

noncomputable def phi (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (p : MvPolynomial V (ZMod 3)) : ZMod 3 :=
  linEval (tMon G w) p + p.coeff (Finsupp.single w 1)

lemma phi_zero (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : phi G w 0 = 0 := by
  simp [phi, linEval_zero]

lemma phi_add (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (p q : MvPolynomial V (ZMod 3)) :
    phi G w (p + q) = phi G w p + phi G w q := by
  unfold phi
  have hadd : (p + q).coeff (Finsupp.single w 1) =
      p.coeff (Finsupp.single w 1) + q.coeff (Finsupp.single w 1) := by simp
  rw [linEval_add, hadd]
  ring

lemma phi_smul (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (c : ZMod 3)
    (p : MvPolynomial V (ZMod 3)) :
    phi G w (c • p) = c * phi G w p := by
  unfold phi
  rw [linEval_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  ring

lemma linEval_tMon_of_deg_le_two (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (p : MvPolynomial V (ZMod 3)) (hdeg : p.totalDegree ≤ 2) :
    linEval (tMon G w) p = 0 := by
  unfold linEval
  refine Finset.sum_eq_zero (fun m hm => ?_)
  have hle : degM m ≤ 2 := le_trans (MvPolynomial.le_totalDegree hm) hdeg
  have hne : degM m ≠ 3 := by omega
  simp [tMon, hne]

lemma phi_domain_ax (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) :
    phi G w (X v ^ 3 - X v) = 0 := by
  unfold phi
  rw [linEval_sub]
  have hX3 : (X v : MvPolynomial V (ZMod 3)) ^ 3 = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hX3, linEval_monomial, one_mul, tMon_single_three, linEval_X]
  have ht1 : tMon G w (Finsupp.single v 1) = 0 := by simp [tMon, degM_single]
  rw [ht1, sub_zero]
  have hsub : (monomial (Finsupp.single v 3) (1 : ZMod 3) - X v).coeff (Finsupp.single w 1) =
      (monomial (Finsupp.single v 3) (1 : ZMod 3)).coeff (Finsupp.single w 1) -
        (X v : MvPolynomial V (ZMod 3)).coeff (Finsupp.single w 1) := by simp
  rw [hsub, MvPolynomial.coeff_monomial, MvPolynomial.X, MvPolynomial.coeff_monomial]
  have hne : Finsupp.single v 3 ≠ Finsupp.single w 1 := by
    intro h; have := congrArg degM h; simp [degM_single] at this
  rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_sub]
  by_cases hwv : w = v
  · subst hwv; simp
  · have hne2 : Finsupp.single v 1 ≠ Finsupp.single w 1 := by
      intro h
      have := congrArg (fun f => f v) h
      simp [hwv] at this
    simp [hwv, hne2]

lemma phi_edge_ax (G : SimpleGraph V) [DecidableRel G.Adj] (w u v : V) :
    phi G w ((X u - X v) ^ 2 - 1) = 0 := by
  unfold phi
  have hdeg : ((X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1).totalDegree ≤ 2 := by
    have hsq : ((X u - X v : MvPolynomial V (ZMod 3)) ^ 2).totalDegree ≤ 2 := by
      calc ((X u - X v : MvPolynomial V (ZMod 3)) ^ 2).totalDegree
          ≤ 2 * (X u - X v : MvPolynomial V (ZMod 3)).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ 2 * 1 := by
          apply Nat.mul_le_mul_left
          exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])
        _ = 2 := by norm_num
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [hsq])
  rw [linEval_tMon_of_deg_le_two G w _ hdeg, zero_add, edge_ax_expand]
  have h1 : Finsupp.single u 2 ≠ Finsupp.single w 1 := by
    intro h; have := congrArg degM h; simp [degM_single] at this
  have h2 : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single w 1 := by
    intro h; have := congrArg degM h; simp [degM_add, degM_single] at this
  have h3 : Finsupp.single v 2 ≠ Finsupp.single w 1 := by
    intro h; have := congrArg degM h; simp [degM_single] at this
  have h4 : (0 : V →₀ ℕ) ≠ Finsupp.single w 1 := by
    intro h; have := congrArg degM h; simp [degM_zero, degM_single] at this
  have hsplit : ∀ a b c d : MvPolynomial V (ZMod 3),
      (a + b + c - d).coeff (Finsupp.single w 1) =
        a.coeff (Finsupp.single w 1) + b.coeff (Finsupp.single w 1) +
        c.coeff (Finsupp.single w 1) - d.coeff (Finsupp.single w 1) := by
    intro a b c d; simp
  rw [hsplit]
  have hc4 : (monomial (0 : V →₀ ℕ) (1 : ZMod 3)).coeff (Finsupp.single w 1) = 0 := by
    rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr (fun h => (h4 h).elim)
  rw [hc4]
  simp [MvPolynomial.coeff_monomial, h1, h2, h3]

lemma phi_mulX_edge_ax (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (w j u v : V) (hadj : G.Adj u v) :
    phi G w (X j * ((X u - X v) ^ 2 - 1)) = 0 := by
  have huv : u ≠ v := hadj.ne
  unfold phi
  rw [mulX_edge_ax_expand j u v, linEval_sub, linEval_add, linEval_add,
      linEval_monomial, linEval_monomial, linEval_monomial, linEval_monomial]
  simp only [one_mul]
  have ht1 : tMon G w (Finsupp.single j 1) = 0 := by simp [tMon, degM_single]
  rw [ht1, sub_zero]
  have hdeg3 : ∀ m : V →₀ ℕ, degM m = 3 → m ≠ Finsupp.single w 1 := by
    intro m hm heq
    have := congrArg degM heq
    rw [hm, degM_single] at this
    omega
  have hc1 : Finsupp.single j 1 + Finsupp.single u 2 ≠ Finsupp.single w 1 :=
    hdeg3 _ (by simp [degM_add, degM_single])
  have hc2 : Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single w 1 :=
    hdeg3 _ (by simp [degM_add, degM_single])
  have hc3 : Finsupp.single j 1 + Finsupp.single v 2 ≠ Finsupp.single w 1 :=
    hdeg3 _ (by simp [degM_add, degM_single])
  have hsplit : ∀ a b c d : MvPolynomial V (ZMod 3),
      (a + b + c - d).coeff (Finsupp.single w 1) =
        a.coeff (Finsupp.single w 1) + b.coeff (Finsupp.single w 1) +
        c.coeff (Finsupp.single w 1) - d.coeff (Finsupp.single w 1) := by
    intro a b c d; simp
  rw [hsplit]
  simp only [MvPolynomial.coeff_monomial, hc1, hc2, hc3, ite_false, add_zero, zero_sub]
  have hsingle_eq : (if Finsupp.single j 1 = Finsupp.single w 1 then (1 : ZMod 3) else 0) =
      if w = j then 1 else 0 := by
    by_cases hwj : w = j
    · subst hwj; simp
    · have hne : Finsupp.single j 1 ≠ Finsupp.single w 1 := by
        intro h
        have := congrArg (fun f => f j) h
        simp [hwj] at this
      simp [hwj, hne]
  rw [hsingle_eq]
  by_cases hju : j = u
  · subst hju
    have hm1 : Finsupp.single j 1 + Finsupp.single j 2 = Finsupp.single j 3 := by
      rw [← Finsupp.single_add]
    have hm2 : Finsupp.single j 1 + Finsupp.single j 1 + Finsupp.single v 1 =
        Finsupp.single j 2 + Finsupp.single v 1 := by
      rw [← Finsupp.single_add]
    have hm3 : Finsupp.single j 1 + Finsupp.single v 2 =
        Finsupp.single v 2 + Finsupp.single j 1 := add_comm _ _
    rw [hm1, hm2, hm3, tMon_single_three, tMon_two_one G w j v huv, tMon_two_one G w v j huv.symm]
    have hna1 : ¬ ¬ G.Adj j v := not_not.mpr hadj
    have hna2 : ¬ ¬ G.Adj v j := not_not.mpr hadj.symm
    simp [hna1, hna2]
  · by_cases hjv : j = v
    · subst hjv
      have hm1 : Finsupp.single j 1 + Finsupp.single u 2 =
          Finsupp.single u 2 + Finsupp.single j 1 := add_comm _ _
      have hm2 : Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single j 1 =
          Finsupp.single j 2 + Finsupp.single u 1 := by
        rw [add_right_comm, ← Finsupp.single_add]
      have hm3 : Finsupp.single j 1 + Finsupp.single j 2 = Finsupp.single j 3 := by
        rw [← Finsupp.single_add]
      rw [hm1, hm2, hm3, tMon_two_one G w u j huv, tMon_two_one G w j u huv.symm, tMon_single_three]
      have hna1 : ¬ ¬ G.Adj u j := not_not.mpr hadj
      have hna2 : ¬ ¬ G.Adj j u := not_not.mpr hadj.symm
      simp [hna1, hna2]
    · have hm1 : Finsupp.single j 1 + Finsupp.single u 2 =
          Finsupp.single u 2 + Finsupp.single j 1 := add_comm _ _
      have hm3 : Finsupp.single j 1 + Finsupp.single v 2 =
          Finsupp.single v 2 + Finsupp.single j 1 := add_comm _ _
      rw [hm1, hm3, tMon_two_one G w u j (Ne.symm hju),
          tMon_triple G w j u v hju hjv huv hadj,
          tMon_two_one G w v j (Ne.symm hjv)]
      by_cases hwj : w = j
      · subst hwj
        by_cases hau : G.Adj w u
        · have hav : ¬ G.Adj w v := fun h => htf w u v hau hadj h
          have hau' : G.Adj u w := hau.symm
          have hav' : ¬ G.Adj v w := fun h => hav h.symm
          simp [hau, hau', hav, hav']
        · by_cases hav : G.Adj w v
          · have hau' : ¬ G.Adj u w := fun h => hau h.symm
            have hav' : G.Adj v w := hav.symm
            simp [hau, hau', hav, hav']
          · have hau' : ¬ G.Adj u w := fun h => hau h.symm
            have hav' : ¬ G.Adj v w := fun h => hav h.symm
            simp [hau, hau', hav, hav']
            decide
      · simp [hwj]

noncomputable def evenPart (p : MvPolynomial V (ZMod 3)) : MvPolynomial V (ZMod 3) :=
  ∑ m ∈ p.support, if degM m % 2 = 0 then monomial m (p.coeff m) else 0

lemma evenPart_coeff (p : MvPolynomial V (ZMod 3)) (m : V →₀ ℕ) :
    (evenPart p).coeff m = if degM m % 2 = 0 then p.coeff m else 0 := by
  unfold evenPart
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial]
    · intro b _ hbm
      split_ifs <;> simp [MvPolynomial.coeff_monomial, hbm]
    · intro h; exact (h hm).elim
  · have h0 : p.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    rw [h0, ite_self]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    have hbm : b ≠ m := fun h => hm (h ▸ hb)
    split_ifs <;> simp [MvPolynomial.coeff_monomial, hbm]

lemma evenPart_zero : evenPart (0 : MvPolynomial V (ZMod 3)) = 0 := by
  ext m; simp [evenPart_coeff]

lemma evenPart_add (p q : MvPolynomial V (ZMod 3)) :
    evenPart (p + q) = evenPart p + evenPart q := by
  ext m
  have h1 : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  have h2 : (evenPart p + evenPart q).coeff m = (evenPart p).coeff m + (evenPart q).coeff m := by simp
  rw [evenPart_coeff, h2, evenPart_coeff, evenPart_coeff, h1]
  split_ifs <;> simp

lemma evenPart_smul (c : ZMod 3) (p : MvPolynomial V (ZMod 3)) :
    evenPart (c • p) = c • evenPart p := by
  ext m
  simp only [evenPart_coeff, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

lemma evenPart_one : evenPart (1 : MvPolynomial V (ZMod 3)) = 1 := by
  ext m
  rw [evenPart_coeff]
  by_cases hm : m = 0
  · subst hm; simp [degM_zero]
  · have h0m : (0 : V →₀ ℕ) ≠ m := fun h => hm h.symm
    have h1 : (1 : MvPolynomial V (ZMod 3)).coeff m = 0 := by
      rw [MvPolynomial.coeff_one]; exact ite_eq_right_iff.mpr (fun h => (h0m h).elim)
    rw [h1, ite_self]

lemma evenPart_domain_ax (v : V) :
    evenPart ((X v : MvPolynomial V (ZMod 3)) ^ 3 - X v) = 0 := by
  ext m
  rw [evenPart_coeff]
  have h0 : (0 : MvPolynomial V (ZMod 3)).coeff m = 0 := by simp
  rw [h0]
  have hX3 : (X v : MvPolynomial V (ZMod 3)) ^ 3 = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsub : ((X v : MvPolynomial V (ZMod 3)) ^ 3 - X v).coeff m =
      (monomial (Finsupp.single v 3) (1 : ZMod 3)).coeff m -
        (monomial (Finsupp.single v 1) (1 : ZMod 3)).coeff m := by
    rw [hX3, MvPolynomial.X]; simp
  rw [hsub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases hev : degM m % 2 = 0
  · have h1 : Finsupp.single v 3 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    have h2 : Finsupp.single v 1 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    simp [hev, h1, h2]
  · simp [hev]

lemma evenPart_edge_ax (u v : V) :
    evenPart (((X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1)) = (X u - X v) ^ 2 - 1 := by
  ext m
  rw [evenPart_coeff]
  split_ifs with hev
  · rfl
  · rw [edge_ax_expand]
    have h1 : Finsupp.single u 2 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    have h2 : Finsupp.single u 1 + Finsupp.single v 1 ≠ m := by
      intro h; subst h; simp [degM_add, degM_single] at hev
    have h3 : Finsupp.single v 2 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    have h4 : (0 : V →₀ ℕ) ≠ m := by
      intro h; subst h; simp [degM_zero] at hev
    have hsplit : ∀ a b c d : MvPolynomial V (ZMod 3),
        (a + b + c - d).coeff m = a.coeff m + b.coeff m + c.coeff m - d.coeff m := by
      intro a b c d; simp
    rw [hsplit]
    have hc4 : (monomial (0 : V →₀ ℕ) (1 : ZMod 3)).coeff m = 0 := by
      rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr (fun h => (h4 h).elim)
    rw [hc4]
    simp [MvPolynomial.coeff_monomial, h1, h2, h3]

lemma evenPart_mulX_of_even (j : V) (p : MvPolynomial V (ZMod 3)) (hp : evenPart p = p) :
    evenPart (X j * p) = 0 := by
  ext m
  rw [evenPart_coeff]
  have hz : (0 : MvPolynomial V (ZMod 3)).coeff m = 0 := by simp
  rw [hz]
  split_ifs with hev
  · rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · have hpcoeff := congrArg (fun q => q.coeff (m - Finsupp.single j 1)) hp
      rw [evenPart_coeff] at hpcoeff
      have hdeg : degM (m - Finsupp.single j 1) + 1 = degM m := by
        have hadd := tsub_add_cancel_of_le hle
        have := congrArg degM hadd
        rw [degM_add, degM_single] at this
        exact this
      have hodd : degM (m - Finsupp.single j 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hodd h).elim)] at hpcoeff
      rw [← hpcoeff, one_mul]
    · rfl
  · rfl

lemma eq_evenPart_of_deg_le_two (p : MvPolynomial V (ZMod 3)) (hdeg : p.totalDegree ≤ 2)
    (h1 : ∀ w : V, p.coeff (Finsupp.single w 1) = 0) :
    evenPart p = p := by
  ext m
  rw [evenPart_coeff]
  split_ifs with hev
  · rfl
  · by_cases hm : m ∈ p.support
    · have hle : degM m ≤ 2 := le_trans (MvPolynomial.le_totalDegree hm) hdeg
      have hdm : degM m = 1 := by omega
      rcases (degM_eq_one_iff m).mp hdm with ⟨w, rfl⟩
      exact (h1 w).symm
    · rw [MvPolynomial.mem_support_iff, not_not] at hm
      exact hm.symm

noncomputable def edgeSpan (G : SimpleGraph V) : Submodule (ZMod 3) (MvPolynomial V (ZMod 3)) :=
  Submodule.span (ZMod 3) { p | ∃ u v : V, G.Adj u v ∧ p = (X u - X v) ^ 2 - 1 }

omit [DecidableEq V] in
lemma totalDegree_le_two_of_mulX_le_three (j : V) (p : MvPolynomial V (ZMod 3))
    (h : (X j * p).totalDegree ≤ 3) : p.totalDegree ≤ 2 := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  have hne : p.coeff m ≠ 0 := (MvPolynomial.mem_support_iff).mp hm
  have hcoeff : (X j * p).coeff (Finsupp.single j 1 + m) = p.coeff m := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
  have hmem : Finsupp.single j 1 + m ∈ (X j * p).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hne
  have hle : degM (Finsupp.single j 1 + m) ≤ 3 :=
    le_trans (MvPolynomial.le_totalDegree hmem) h
  rw [degM_add, degM_single] at hle
  change degM m ≤ 2
  omega

lemma inv_of_derivable (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {p : MvPolynomial V (ZMod 3)} (hp : PC3Derivable (color3System G) 3 p) :
    evenPart p ∈ edgeSpan G ∧ ∀ w : V, phi G w p = 0 := by
  induction hp with
  | @ax p hp _ =>
    rcases hp with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · refine ⟨?_, fun w => phi_domain_ax G w v⟩
      rw [evenPart_domain_ax]
      exact Submodule.zero_mem _
    · refine ⟨?_, fun w => phi_edge_ax G w u v⟩
      rw [evenPart_edge_ax]
      exact Submodule.subset_span ⟨u, v, huv, rfl⟩
  | zero =>
    exact ⟨by rw [evenPart_zero]; exact Submodule.zero_mem _, fun w => phi_zero G w⟩
  | add _ _ ihp ihq =>
    exact ⟨by rw [evenPart_add]; exact Submodule.add_mem _ ihp.1 ihq.1,
           fun w => by rw [phi_add, ihp.2 w, ihq.2 w, add_zero]⟩
  | smul c _ ihp =>
    exact ⟨by rw [evenPart_smul]; exact Submodule.smul_mem _ c ihp.1,
           fun w => by rw [phi_smul, ihp.2 w, mul_zero]⟩
  | @mulX j p _ hdeg ihp =>
    have hpdeg : p.totalDegree ≤ 2 := totalDegree_le_two_of_mulX_le_three j p hdeg
    have h1 : ∀ w : V, p.coeff (Finsupp.single w 1) = 0 := by
      intro w
      have hphi := ihp.2 w
      unfold phi at hphi
      rw [linEval_tMon_of_deg_le_two G w p hpdeg, zero_add] at hphi
      exact hphi
    have hpeven : evenPart p = p := eq_evenPart_of_deg_le_two p hpdeg h1
    have hpspan : p ∈ edgeSpan G := hpeven ▸ ihp.1
    refine ⟨?_, ?_⟩
    · rw [evenPart_mulX_of_even j p hpeven]
      exact Submodule.zero_mem _
    · intro w
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hpspan
      · rintro _ ⟨u, v, huv, rfl⟩
        exact phi_mulX_edge_ax G htf w j u v huv
      · rw [mul_zero]; exact phi_zero G w
      · intro x y _ _ hx hy
        rw [mul_add, phi_add, hx, hy, add_zero]
      · intro c x _ hx
        rw [mul_smul_comm, phi_smul, hx, mul_zero]

def eMon (G : SimpleGraph V) [DecidableRel G.Adj] (m : V →₀ ℕ) : ZMod 3 :=
  if m = 0 then 1
  else if degM m = 2 ∧ m.support.card = 2 ∧
          (∃ u ∈ m.support, ∃ v ∈ m.support, G.Adj u v) then 1
  else 0

lemma eMon_edge_ax (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (hadj : G.Adj u v) :
    linEval (eMon G) ((X u - X v) ^ 2 - 1) = 0 := by
  have huv : u ≠ v := hadj.ne
  rw [edge_ax_expand u v, linEval_sub, linEval_add, linEval_add,
      linEval_monomial, linEval_monomial, linEval_monomial, linEval_monomial]
  simp only [one_mul]
  have he0 : eMon G 0 = 1 := by simp [eMon]
  have hesq : ∀ x : V, eMon G (Finsupp.single x 2) = 0 := by
    intro x
    have hne : Finsupp.single x 2 ≠ (0 : V →₀ ℕ) := by
      intro h; have := congrArg degM h; simp [degM_single, degM_zero] at this
    have hcard : (Finsupp.single x 2).support.card = 1 := by
      have hs : (Finsupp.single x 2).support = {x} := by
        ext y
        simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        by_cases h : y = x
        · subst h; simp
        · simp [h]
      rw [hs, Finset.card_singleton]
    unfold eMon
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim),
        ite_eq_right_iff.mpr (fun h => by omega)]
  have hemix : eMon G (Finsupp.single u 1 + Finsupp.single v 1) = 1 := by
    set m := Finsupp.single u 1 + Finsupp.single v 1
    have hdeg : degM m = 2 := by simp [m, degM_add, degM_single]
    have hne : m ≠ 0 := by
      intro h; have := congrArg degM h; rw [hdeg, degM_zero] at this; omega
    have hmu : m u = 1 := by simp [m, huv.symm]
    have hmv : m v = 1 := by simp [m, huv]
    have hsupp : m.support = {u, v} := by
      ext x
      simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [hmu]
      · by_cases hxv : x = v
        · subst hxv; simp [hmv]
        · have hux : u ≠ x := fun h => hxu h.symm
          have hvx : v ≠ x := fun h => hxv h.symm
          have hmx : m x = 0 := by simp [m, hux, hvx]
          simp [hxu, hxv, hmx]
    have hcard : m.support.card = 2 := by rw [hsupp, Finset.card_pair huv]
    have hex : ∃ a ∈ m.support, ∃ b ∈ m.support, G.Adj a b := by
      rw [hsupp]; exact ⟨u, by simp, v, by simp, hadj⟩
    unfold eMon
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim),
        ite_eq_left_iff.mpr (fun h => (h ⟨hdeg, hcard, hex⟩).elim)]
  rw [he0, hesq u, hesq v, hemix]
  ring

lemma not_refutable_of_triangle_free (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ¬ PC3Refutable (color3System G) 3 := by
  intro href
  have h1 := (inv_of_derivable G htf href).1
  rw [evenPart_one] at h1
  have hzero : linEval (eMon G) 1 = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨u, v, huv, rfl⟩
      exact eMon_edge_ax G u v huv
    · exact linEval_zero _
    · intro x y _ _ hx hy
      rw [linEval_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [linEval_smul, hx, mul_zero]
  rw [linEval_one] at hzero
  have hone : eMon G 0 = 1 := by simp [eMon]
  rw [hone] at hzero
  exact one_ne_zero hzero

end General

lemma gm52_triangle_free :
    ∀ a b c : Fin 11,
      (genMycielski 5 2).Adj a b → (genMycielski 5 2).Adj b c → ¬ (genMycielski 5 2).Adj a c := by
  decide

end PEqualNP.Outside.L_pcx_751

theorem PEqualNP.Outside.L_pcx_751 :
  ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 3 := by
  exact PEqualNP.Outside.L_pcx_751.not_refutable_of_triangle_free
    (PEqualNP.ProofComplexity.genMycielski 5 2)
    PEqualNP.Outside.L_pcx_751.gm52_triangle_free
