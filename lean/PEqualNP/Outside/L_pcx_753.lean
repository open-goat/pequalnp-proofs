import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_753

open MvPolynomial PEqualNP.ProofComplexity

section Basic

variable {V : Type}

def degM (m : V →₀ ℕ) : ℕ := m.sum (fun _ k => k)

lemma degM_zero : degM (0 : V →₀ ℕ) = 0 := by
  simp [degM]

lemma degM_single (v : V) (k : ℕ) : degM (Finsupp.single v k) = k := by
  simp [degM]

lemma degM_add (m₁ m₂ : V →₀ ℕ) : degM (m₁ + m₂) = degM m₁ + degM m₂ := by
  unfold degM
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma char3_mv : (3 : MvPolynomial V (ZMod 3)) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  rw [← map_ofNat (MvPolynomial.C (σ := V) (R := ZMod 3)) 3, h, map_zero]

lemma two_smul_two (p : MvPolynomial V (ZMod 3)) :
    (2 : ZMod 3) • (p + p) = p := by
  rw [← two_smul (ZMod 3), smul_smul]
  have h4 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [h4, one_smul]

lemma edge_ax_expand (u v : V) :
    (X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1 =
      monomial (Finsupp.single u 2) 1 +
      monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 +
      monomial (Finsupp.single v 2) 1 -
      monomial 0 1 := by
  have halg : (X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1 =
      X u ^ 2 + X u * X v + X v ^ 2 - 1 := by
    linear_combination -(X u * X v) * (char3_mv (V := V))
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

lemma mul_edge_ax_expand (i j u v : V) :
    X i * (X j * ((X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1)) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single u 2) 1 +
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1) 1 +
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single v 2) 1 -
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [edge_ax_expand u v, mul_sub, mul_add, mul_add, mul_sub, mul_add, mul_add]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_zero, add_assoc]

end Basic

section Retraction

variable {V : Type} [DecidableEq V]

lemma erase_pair_left {a b : V} (hab : a ≠ b) : ({a, b} : Finset V).erase a = {b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact (hne rfl).elim
    · rfl
  · rintro rfl
    exact ⟨hab.symm, Or.inr rfl⟩

lemma erase_pair_right {a b : V} (hab : a ≠ b) : ({a, b} : Finset V).erase b = {a} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · rfl
    · exact (hne rfl).elim
  · rintro rfl
    exact ⟨hab, Or.inl rfl⟩

noncomputable def linMap (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3))
    (p : MvPolynomial V (ZMod 3)) : MvPolynomial V (ZMod 3) :=
  ∑ m ∈ p.support, p.coeff m • f m

lemma linMap_eq_sum_subset (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3))
    (p : MvPolynomial V (ZMod 3)) (s : Finset (V →₀ ℕ)) (hs : p.support ⊆ s) :
    linMap f p = ∑ m ∈ s, p.coeff m • f m := by
  unfold linMap
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  have h0 : p.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
  rw [h0, zero_smul]

lemma linMap_zero (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3)) : linMap f 0 = 0 := by
  simp [linMap]

lemma linMap_add (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3))
    (p q : MvPolynomial V (ZMod 3)) :
    linMap f (p + q) = linMap f p + linMap f q := by
  set s := p.support ∪ q.support
  have hsp : p.support ⊆ s := Finset.subset_union_left
  have hsq : q.support ⊆ s := Finset.subset_union_right
  have hspq : (p + q).support ⊆ s := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hnot
    have hp0 : p.coeff m = 0 := by
      by_contra h
      exact hnot (hsp ((MvPolynomial.mem_support_iff).mpr h))
    have hq0 : q.coeff m = 0 := by
      by_contra h
      exact hnot (hsq ((MvPolynomial.mem_support_iff).mpr h))
    have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [hadd, hp0, hq0, add_zero] at hm
    exact hm rfl
  rw [linMap_eq_sum_subset f (p + q) s hspq,
      linMap_eq_sum_subset f p s hsp,
      linMap_eq_sum_subset f q s hsq,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hadd, add_smul]

lemma linMap_sub (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3))
    (p q : MvPolynomial V (ZMod 3)) :
    linMap f (p - q) = linMap f p - linMap f q := by
  have h : p - q + q = p := sub_add_cancel p q
  have h1 := linMap_add f (p - q) q
  rw [h] at h1
  exact eq_sub_of_add_eq h1.symm

lemma linMap_smul (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3)) (c : ZMod 3)
    (p : MvPolynomial V (ZMod 3)) :
    linMap f (c • p) = c • linMap f p := by
  have hsub : (c • p).support ⊆ p.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, mul_zero] at hm
    exact hm rfl
  rw [linMap_eq_sum_subset f (c • p) p.support hsub, linMap, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma linMap_monomial (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3)) (m : V →₀ ℕ) (c : ZMod 3) :
    linMap f (monomial m c) = c • f m := by
  have hsub : (monomial m c).support ⊆ {m} := by
    intro x hx
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
    rw [Finset.mem_singleton]
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h => (hne h.symm).elim)] at hx
    exact hx rfl
  rw [linMap_eq_sum_subset f (monomial m c) {m} hsub, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

lemma linMap_one (f : (V →₀ ℕ) → MvPolynomial V (ZMod 3)) : linMap f 1 = f 0 := by
  have h1 : (1 : MvPolynomial V (ZMod 3)) = monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', map_one]
  rw [h1, linMap_monomial, one_smul]

section GraphDefs

variable (G : SimpleGraph V)

def dist2 (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ ∃ z : V, G.Adj a z ∧ G.Adj z b

lemma dist2_symm {a b : V} (h : dist2 G a b) : dist2 G b a := by
  rcases h with ⟨hne, hna, z, haz, hzb⟩
  exact ⟨hne.symm, fun hba => hna hba.symm, z, hzb.symm, haz.symm⟩

noncomputable def q2 (a b : V) : MvPolynomial V (ZMod 3) := by
  classical
  exact if a = b then X a ^ 2
        else if G.Adj a b then 1 - X a ^ 2 - X b ^ 2
        else X a * X b

lemma q2_symm (a b : V) : q2 G a b = q2 G b a := by
  classical
  unfold q2
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false]
    by_cases hadj : G.Adj a b
    · simp only [hadj, hadj.symm, ite_true]; ring
    · have hna : ¬ G.Adj b a := fun h => hadj h.symm
      simp only [hadj, hna, ite_false]; ring

lemma q2_self (a : V) : q2 G a a = X a ^ 2 := by
  classical
  simp [q2]

lemma q2_of_adj {a b : V} (h : G.Adj a b) : q2 G a b = 1 - X a ^ 2 - X b ^ 2 := by
  classical
  simp [q2, h.ne, h]

lemma q2_of_nonadj {a b : V} (hne : a ≠ b) (hna : ¬ G.Adj a b) : q2 G a b = X a * X b := by
  classical
  simp [q2, hne, hna]

noncomputable def r22 (a b : V) : MvPolynomial V (ZMod 3) := by
  classical
  exact if G.Adj a b then X a ^ 2 + X b ^ 2 - 1
        else if dist2 G a b then 0
        else X a ^ 2 + X a * X b + X b ^ 2

lemma r22_symm (a b : V) : r22 G a b = r22 G b a := by
  classical
  unfold r22
  by_cases hadj : G.Adj a b
  · simp only [hadj, hadj.symm, ite_true]; ring
  · have hna : ¬ G.Adj b a := fun h => hadj h.symm
    simp only [hadj, hna, ite_false]
    by_cases hd : dist2 G a b
    · simp [hd, dist2_symm G hd]
    · have hnd : ¬ dist2 G b a := fun h => hd (dist2_symm G h)
      simp only [hd, hnd, ite_false]; ring

lemma r22_of_adj {a b : V} (h : G.Adj a b) : r22 G a b = X a ^ 2 + X b ^ 2 - 1 := by
  classical
  simp [r22, h]

lemma r22_of_dist2 {a b : V} (h : dist2 G a b) : r22 G a b = 0 := by
  classical
  simp [r22, h.2.1, h]

lemma r22_of_far {a b : V} (hna : ¬ G.Adj a b) (hnd : ¬ dist2 G a b) :
    r22 G a b = X a ^ 2 + X a * X b + X b ^ 2 := by
  classical
  simp [r22, hna, hnd]

noncomputable def r211 (c a b : V) : MvPolynomial V (ZMod 3) := by
  classical
  exact if G.Adj a b then X c ^ 2 - r22 G c a - r22 G c b
        else if G.Adj c a ∧ G.Adj c b then X c ^ 2 - 1
        else if G.Adj c a ∨ G.Adj c b then 0
        else X a * X b

lemma r211_symm (c a b : V) : r211 G c a b = r211 G c b a := by
  classical
  unfold r211
  by_cases hab : G.Adj a b
  · simp only [hab, hab.symm, ite_true]; ring
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp only [hab, hba, ite_false]
    by_cases hboth : G.Adj c a ∧ G.Adj c b
    · simp [hboth.1, hboth.2]
    · have hboth' : ¬ (G.Adj c b ∧ G.Adj c a) := fun h => hboth ⟨h.2, h.1⟩
      simp only [hboth, hboth', ite_false]
      by_cases hor : G.Adj c a ∨ G.Adj c b
      · have hor' : G.Adj c b ∨ G.Adj c a := hor.symm
        simp [hor, hor']
      · have hor' : ¬ (G.Adj c b ∨ G.Adj c a) := fun h => hor h.symm
        simp only [hor, hor', ite_false]; ring

noncomputable def r4Edge (u v x y : V) : MvPolynomial V (ZMod 3) :=
  q2 G x y - r211 G u x y - r211 G v x y

lemma r4Edge_symm_uv (u v x y : V) : r4Edge G u v x y = r4Edge G v u x y := by
  unfold r4Edge; ring

lemma r4Edge_symm_xy (u v x y : V) : r4Edge G u v x y = r4Edge G u v y x := by
  unfold r4Edge
  rw [q2_symm G x y, r211_symm G u x y, r211_symm G v x y]

lemma r4Edge_disjoint_eq {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    r4Edge G a b c d = r4Edge G c d a b := by
  classical
  unfold r4Edge
  rw [q2_of_adj G hcd, q2_of_adj G hab]
  simp only [r211, hcd, hab, ite_true]
  rw [r22_symm G c a, r22_symm G c b, r22_symm G d a, r22_symm G d b]
  ring

lemma r4Edge_adj_eq
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    {a b c d : V}
    (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) :
    r4Edge G a b c d = r4Edge G b c a d := by
  classical
  have hac : ¬ G.Adj a c := htf a b c hab hbc
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  by_cases hdb : G.Adj d b
  · have hda : ¬ G.Adj d a := fun h => htf d b a hdb hab.symm h
    have hdc : ¬ G.Adj d c := fun h => htf d b c hdb hbc h
    have hcd : ¬ G.Adj c d := fun h => hdc h.symm
    have had : ¬ G.Adj a d := fun h => hda h.symm
    have hbd : G.Adj b d := hdb.symm
    have h1 : r4Edge G a b c d = 1 - X b ^ 2 := by
      unfold r4Edge
      rw [q2_of_nonadj G hcd_ne hcd]
      simp only [r211, hcd, hac, had, hbc, hbd, and_self, or_self, ite_false, ite_true]
      ring
    have h2 : r4Edge G b c a d = 1 - X b ^ 2 := by
      unfold r4Edge
      rw [q2_of_nonadj G had_ne had]
      simp only [r211, had, hab.symm, hbd, hca, hcd, and_self, or_self, ite_false, ite_true]
      ring
    rw [h1, h2]
  · have hbd : ¬ G.Adj b d := fun h => hdb h.symm
    by_cases hcd : G.Adj c d
    · by_cases had : G.Adj a d
      · have hd2_ac : dist2 G a c := ⟨hac_ne, hac, b, hab, hbc⟩
        have hd2_bd : dist2 G b d := ⟨hbd_ne, hbd, a, hab.symm, had⟩
        have h1 : r4Edge G a b c d = -1 := by
          unfold r4Edge
          rw [q2_of_adj G hcd]
          simp only [r211, hcd, ite_true]
          rw [r22_of_dist2 G hd2_ac, r22_of_adj G had, r22_of_adj G hbc, r22_of_dist2 G hd2_bd]
          ring
        have h2 : r4Edge G b c a d = -1 := by
          unfold r4Edge
          rw [q2_of_adj G had]
          simp only [r211, had, ite_true]
          rw [r22_of_adj G hab.symm, r22_of_dist2 G hd2_bd, r22_of_dist2 G (dist2_symm G hd2_ac),
              r22_of_adj G hcd]
          ring
        rw [h1, h2]
      · have hd2_ac : dist2 G a c := ⟨hac_ne, hac, b, hab, hbc⟩
        have hd2_bd : dist2 G b d := ⟨hbd_ne, hbd, c, hbc, hcd⟩
        have hnd2_ad : ¬ dist2 G a d := by
          rintro ⟨_, _, z, haz, hzd⟩
          exact hno5 a b c d z hab hbc hcd hzd.symm haz.symm
        have h1 : r4Edge G a b c d = X a * X d := by
          unfold r4Edge
          rw [q2_of_adj G hcd]
          simp only [r211, hcd, ite_true]
          rw [r22_of_dist2 G hd2_ac, r22_of_far G had hnd2_ad,
              r22_of_adj G hbc, r22_of_dist2 G hd2_bd]
          ring
        have h2 : r4Edge G b c a d = X a * X d := by
          unfold r4Edge
          rw [q2_of_nonadj G had_ne had]
          have hba : G.Adj b a := hab.symm
          simp only [r211, had, hba, hbd, hca, hcd, ite_false, ite_true,
                     and_false, false_and, true_or, or_true]
          ring
        rw [h1, h2]
    · by_cases had : G.Adj a d
      · have hd2_ca : dist2 G c a := ⟨hac_ne.symm, hca, b, hbc.symm, hab.symm⟩
        have hd2_bd : dist2 G b d := ⟨hbd_ne, hbd, a, hab.symm, had⟩
        have hnd2_cd : ¬ dist2 G c d := by
          rintro ⟨_, _, z, hcz, hzd⟩
          exact hno5 c b a d z hbc.symm hab.symm had hzd.symm hcz.symm
        have h1 : r4Edge G a b c d = X c * X d := by
          unfold r4Edge
          rw [q2_of_nonadj G hcd_ne hcd]
          simp only [r211, hcd, hac, had, hbc, hbd, ite_false, ite_true,
                     and_false, false_and, true_or, or_true]
          ring
        have h2 : r4Edge G b c a d = X c * X d := by
          unfold r4Edge
          rw [q2_of_adj G had]
          simp only [r211, had, ite_true]
          rw [r22_of_adj G hab.symm, r22_of_dist2 G hd2_bd,
              r22_of_dist2 G hd2_ca, r22_of_far G hcd hnd2_cd]
          ring
        rw [h1, h2]
      · have h1 : r4Edge G a b c d = 0 := by
          unfold r4Edge
          rw [q2_of_nonadj G hcd_ne hcd]
          simp only [r211, hcd, hac, had, hbc, hbd, ite_false, ite_true,
                     and_false, or_self, true_or]
          ring
        have h2 : r4Edge G b c a d = 0 := by
          unfold r4Edge
          rw [q2_of_nonadj G had_ne had]
          have hba : G.Adj b a := hab.symm
          simp only [r211, had, hba, hbd, hca, hcd, ite_false, ite_true,
                     and_false, or_self, true_or]
          ring
        rw [h1, h2]

lemma r4Edge_indep
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    {s : Finset V} (hcard : s.card = 4)
    {u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : V}
    (hs1 : s = {u₁, v₁, x₁, y₁}) (hs2 : s = {u₂, v₂, x₂, y₂})
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂) :
    r4Edge G u₁ v₁ x₁ y₁ = r4Edge G u₂ v₂ x₂ y₂ := by
  have hpair_distinct : ∀ {a b c d : V}, ({a, b, c, d} : Finset V).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro a b c d hc
    have h1 : a ∉ ({b, c, d} : Finset V) := by
      intro hmem
      have heq : ({a, b, c, d} : Finset V) = {b, c, d} := Finset.insert_eq_of_mem hmem
      have hle : ({b, c, d} : Finset V).card ≤ 3 := by
        calc ({b, c, d} : Finset V).card ≤ ({c, d} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({d} : Finset V).card + 1 + 1 := by
            have := Finset.card_insert_le c ({d} : Finset V); omega
          _ = 3 := by simp
      rw [heq] at hc
      omega
    have hc3 : ({b, c, d} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem h1] at hc; omega
    have h2 : b ∉ ({c, d} : Finset V) := by
      intro hmem
      have heq : ({b, c, d} : Finset V) = {c, d} := Finset.insert_eq_of_mem hmem
      have hle : ({c, d} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [heq] at hc3
      omega
    have hc2 : ({c, d} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem h2] at hc3; omega
    have h3 : c ≠ d := by
      intro hcd; subst hcd; simp at hc2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩
  have hd1 := hpair_distinct (hs1 ▸ hcard)
  have hd2 := hpair_distinct (hs2 ▸ hcard)
  have hmem_eq : ∀ z, z ∈ ({u₁, v₁, x₁, y₁} : Finset V) ↔ z ∈ ({u₂, v₂, x₂, y₂} : Finset V) := by
    intro z; rw [← hs1, ← hs2]
  have hmem_u2 : u₂ = u₁ ∨ u₂ = v₁ ∨ u₂ = x₁ ∨ u₂ = y₁ := by
    have := (hmem_eq u₂).mpr (by simp)
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hmem_v2 : v₂ = u₁ ∨ v₂ = v₁ ∨ v₂ = x₁ ∨ v₂ = y₁ := by
    have := (hmem_eq v₂).mpr (by simp)
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hrem : ∀ {p q a b c d : V}, s = {p, q, a, b} → s = {p, q, c, d} →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro p q a b c d hsp1 hsp2
    have hda := hpair_distinct (hsp1 ▸ hcard)
    have hma : a ∈ ({p, q, c, d} : Finset V) := by
      rw [← hsp2, hsp1]; simp
    have hmb : b ∈ ({p, q, c, d} : Finset V) := by
      rw [← hsp2, hsp1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
    rcases hma with rfl | rfl | rfl | rfl
    · exact (hda.2.1 rfl).elim
    · exact (hda.2.2.2.1 rfl).elim
    · rcases hmb with rfl | rfl | rfl | rfl
      · exact (hda.2.2.1 rfl).elim
      · exact (hda.2.2.2.2.1 rfl).elim
      · exact (hda.2.2.2.2.2 rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hmb with rfl | rfl | rfl | rfl
      · exact (hda.2.2.1 rfl).elim
      · exact (hda.2.2.2.2.1 rfl).elim
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hda.2.2.2.2.2 rfl).elim
  have hsame_edge : ∀ {p q a b c d : V}, s = {p, q, a, b} → s = {p, q, c, d} →
      r4Edge G p q a b = r4Edge G p q c d := by
    intro p q a b c d hsp1 hsp2
    rcases hrem hsp1 hsp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact r4Edge_symm_xy G p q a b
  have hperm4 : ∀ (a b c d : V), ({a, b, c, d} : Finset V) = {b, a, c, d} :=
    fun a b c d => Finset.insert_comm a b {c, d}
  have hp_uxvy : ({u₁, v₁, x₁, y₁} : Finset V) = {u₁, x₁, v₁, y₁} :=
    congrArg (insert u₁) (Finset.insert_comm v₁ x₁ {y₁})
  have hp_uyvx : ({u₁, v₁, x₁, y₁} : Finset V) = {u₁, y₁, v₁, x₁} := by
    rw [congrArg (insert u₁) (congrArg (insert v₁) (Finset.pair_comm x₁ y₁)),
        congrArg (insert u₁) (Finset.insert_comm v₁ y₁ {x₁})]
  have hp_vxuy : ({u₁, v₁, x₁, y₁} : Finset V) = {v₁, x₁, u₁, y₁} := by
    rw [Finset.insert_comm u₁ v₁ {x₁, y₁}, congrArg (insert v₁) (Finset.insert_comm u₁ x₁ {y₁})]
  have hp_vyux : ({u₁, v₁, x₁, y₁} : Finset V) = {v₁, y₁, u₁, x₁} := by
    rw [Finset.insert_comm u₁ v₁ {x₁, y₁},
        congrArg (insert v₁) (congrArg (insert u₁) (Finset.pair_comm x₁ y₁)),
        congrArg (insert v₁) (Finset.insert_comm u₁ y₁ {x₁})]
  have hp_xyuv : ({u₁, v₁, x₁, y₁} : Finset V) = {x₁, y₁, u₁, v₁} := by
    rw [hp_uxvy, Finset.insert_comm u₁ x₁ {v₁, y₁},
        congrArg (insert x₁) (congrArg (insert u₁) (Finset.pair_comm v₁ y₁)),
        congrArg (insert x₁) (Finset.insert_comm u₁ y₁ {v₁})]
  have hperm_pair : ∀ {p q a b c d : V}, s = {p, q, a, b} → s = {q, p, c, d} →
      r4Edge G p q a b = r4Edge G q p c d := by
    intro p q a b c d hsp1 hsp2
    rw [r4Edge_symm_uv]
    exact hsame_edge (by rw [hsp1, hperm4]) hsp2
  rcases hmem_u2 with hu2 | hu2 | hu2 | hu2
  · subst u₂
    rcases hmem_v2 with hv2 | hv2 | hv2 | hv2
    · exact (hd2.1 hv2.symm).elim
    · subst v₂; exact hsame_edge hs1 hs2
    · subst v₂
      rw [r4Edge_symm_uv G u₁ v₁, r4Edge_adj_eq G htf hno5 hd1.2.2.2.1 hd1.2.2.2.2.1
          hd1.2.2.1 hd1.2.2.2.2.2 h1.symm h2]
      exact hsame_edge (hs1.trans hp_uxvy) hs2
    · subst v₂
      rw [r4Edge_symm_uv G u₁ v₁, r4Edge_symm_xy G v₁ u₁,
          r4Edge_adj_eq G htf hno5 hd1.2.2.2.2.1 hd1.2.2.2.1
          hd1.2.1 hd1.2.2.2.2.2.symm h1.symm h2]
      exact hsame_edge (hs1.trans hp_uyvx) hs2
  · subst u₂
    rcases hmem_v2 with hv2 | hv2 | hv2 | hv2
    · subst v₂; exact hperm_pair hs1 hs2
    · exact (hd2.1 hv2.symm).elim
    · subst v₂
      rw [r4Edge_adj_eq G htf hno5 hd1.2.1 hd1.2.2.1
          hd1.2.2.2.2.1 hd1.2.2.2.2.2 h1 h2]
      exact hsame_edge (hs1.trans hp_vxuy) hs2
    · subst v₂
      rw [r4Edge_symm_xy G u₁ v₁,
          r4Edge_adj_eq G htf hno5 hd1.2.2.1 hd1.2.1
          hd1.2.2.2.1 hd1.2.2.2.2.2.symm h1 h2]
      exact hsame_edge (hs1.trans hp_vyux) hs2
  · subst u₂
    rcases hmem_v2 with hv2 | hv2 | hv2 | hv2
    · subst v₂
      rw [r4Edge_symm_uv G u₁ v₁, r4Edge_adj_eq G htf hno5 hd1.2.2.2.1 hd1.2.2.2.2.1
          hd1.2.2.1 hd1.2.2.2.2.2 h1.symm h2.symm]
      exact hperm_pair (hs1.trans hp_uxvy) hs2
    · subst v₂
      rw [r4Edge_adj_eq G htf hno5 hd1.2.1 hd1.2.2.1
          hd1.2.2.2.2.1 hd1.2.2.2.2.2 h1 h2.symm]
      exact hperm_pair (hs1.trans hp_vxuy) hs2
    · exact (hd2.1 hv2.symm).elim
    · subst v₂
      rw [r4Edge_disjoint_eq G h1 h2]
      exact hsame_edge (hs1.trans hp_xyuv) hs2
  · subst u₂
    rcases hmem_v2 with hv2 | hv2 | hv2 | hv2
    · subst v₂
      rw [r4Edge_symm_uv G u₁ v₁, r4Edge_symm_xy G v₁ u₁,
          r4Edge_adj_eq G htf hno5 hd1.2.2.2.2.1 hd1.2.2.2.1
          hd1.2.1 hd1.2.2.2.2.2.symm h1.symm h2.symm]
      exact hperm_pair (hs1.trans hp_uyvx) hs2
    · subst v₂
      rw [r4Edge_symm_xy G u₁ v₁,
          r4Edge_adj_eq G htf hno5 hd1.2.2.1 hd1.2.1
          hd1.2.2.2.1 hd1.2.2.2.2.2.symm h1 h2.symm]
      exact hperm_pair (hs1.trans hp_vyux) hs2
    · subst v₂
      rw [r4Edge_disjoint_eq G h1 h2.symm]
      exact hperm_pair (hs1.trans hp_xyuv) hs2
    · exact (hd2.1 hv2.symm).elim

noncomputable def rMon (m : V →₀ ℕ) : MvPolynomial V (ZMod 3) := by
  classical
  exact
    if degM m = 0 then 1
    else if degM m = 2 then
      if m.support.card = 1 then
        ∑ v ∈ m.support, X v ^ 2
      else
        (2 : ZMod 3) • ∑ a ∈ m.support, ∑ b ∈ m.support.erase a, q2 G a b
    else if degM m = 4 then
      if m.support.card = 1 then
        ∑ v ∈ m.support, X v ^ 2
      else if m.support.card = 2 then
        if ∃ v ∈ m.support, m v = 3 then
          ∑ v ∈ m.support, ∑ w ∈ m.support, if m v = 3 ∧ m w = 1 then q2 G v w else 0
        else
          (2 : ZMod 3) • ∑ a ∈ m.support, ∑ b ∈ m.support.erase a, r22 G a b
      else if m.support.card = 3 then
        (2 : ZMod 3) • ∑ c ∈ m.support,
          if m c = 2 then
            ∑ a ∈ m.support.erase c, ∑ b ∈ (m.support.erase c).erase a, r211 G c a b
          else 0
      else if h : ∃ u ∈ m.support, ∃ v ∈ m.support, G.Adj u v then
        let u := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h).2
        let rem := (m.support.erase u).erase v
        (2 : ZMod 3) • ∑ x ∈ rem, ∑ y ∈ rem.erase x, r4Edge G u v x y
      else 0
    else 0

lemma rMon_zero : rMon G 0 = 1 := by
  classical
  simp [rMon, degM_zero]

lemma rMon_single_two (a : V) : rMon G (Finsupp.single a 2) = X a ^ 2 := by
  classical
  have hsupp : (Finsupp.single a 2).support = {a} := by
    rw [Finsupp.support_single]; simp
  have hcard : (Finsupp.single a 2).support.card = 1 := by rw [hsupp]; simp
  unfold rMon
  rw [degM_single, hcard]
  simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true]
  rw [hsupp, Finset.sum_singleton]

lemma rMon_one_one {a b : V} (hab : a ≠ b) :
    rMon G (Finsupp.single a 1 + Finsupp.single b 1) = q2 G a b := by
  classical
  set m := Finsupp.single a 1 + Finsupp.single b 1
  have hdeg : degM m = 2 := by simp [m, degM_add, degM_single]
  have hma : m a = 1 := by simp [m, hab.symm]
  have hmb : m b = 1 := by simp [m, hab]
  have hsupp : m.support = {a, b} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · by_cases hxb : x = b
      · subst hxb; simp [hmb]
      · have hmx : m x = 0 := by
          simp [m, Ne.symm hxa, Ne.symm hxb]
        simp [hxa, hxb, hmx]
  have hcard : m.support.card = 2 := by rw [hsupp, Finset.card_pair hab]
  unfold rMon
  rw [hdeg, hcard]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
  rw [hsupp, Finset.sum_pair hab, erase_pair_left hab, erase_pair_right hab,
      Finset.sum_singleton, Finset.sum_singleton, q2_symm G b a, two_smul_two]

lemma rMon_single_add_single (a b : V) :
    rMon G (Finsupp.single a 1 + Finsupp.single b 1) = q2 G a b := by
  by_cases hab : a = b
  · subst hab
    rw [← Finsupp.single_add, rMon_single_two, q2_self]
  · exact rMon_one_one G hab

lemma rMon_single_four (a : V) : rMon G (Finsupp.single a 4) = X a ^ 2 := by
  classical
  have hsupp : (Finsupp.single a 4).support = {a} := by
    rw [Finsupp.support_single]; simp
  have hcard : (Finsupp.single a 4).support.card = 1 := by rw [hsupp]; simp
  unfold rMon
  rw [degM_single, hcard]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide, ite_false, ite_true]
  rw [hsupp, Finset.sum_singleton]

lemma rMon_three_one {a b : V} (hab : a ≠ b) :
    rMon G (Finsupp.single a 3 + Finsupp.single b 1) = q2 G a b := by
  classical
  set m := Finsupp.single a 3 + Finsupp.single b 1
  have hdeg : degM m = 4 := by simp [m, degM_add, degM_single]
  have hma : m a = 3 := by simp [m, hab.symm]
  have hmb : m b = 1 := by simp [m, hab]
  have hsupp : m.support = {a, b} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · by_cases hxb : x = b
      · subst hxb; simp [hmb]
      · have hmx : m x = 0 := by
          simp [m, Ne.symm hxa, Ne.symm hxb]
        simp [hxa, hxb, hmx]
  have hcard : m.support.card = 2 := by rw [hsupp, Finset.card_pair hab]
  have hex : ∃ v ∈ m.support, m v = 3 := ⟨a, hsupp ▸ by simp, hma⟩
  unfold rMon
  rw [hdeg, hcard]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide,
             show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, hex]
  rw [hsupp, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
  simp [hma, hmb]

lemma rMon_two_two {a b : V} (hab : a ≠ b) :
    rMon G (Finsupp.single a 2 + Finsupp.single b 2) = r22 G a b := by
  classical
  set m := Finsupp.single a 2 + Finsupp.single b 2
  have hdeg : degM m = 4 := by simp [m, degM_add, degM_single]
  have hma : m a = 2 := by simp [m, hab.symm]
  have hmb : m b = 2 := by simp [m, hab]
  have hsupp : m.support = {a, b} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · by_cases hxb : x = b
      · subst hxb; simp [hmb]
      · have hmx : m x = 0 := by
          simp [m, Ne.symm hxa, Ne.symm hxb]
        simp [hxa, hxb, hmx]
  have hcard : m.support.card = 2 := by rw [hsupp, Finset.card_pair hab]
  have hno3 : ¬ ∃ v ∈ m.support, m v = 3 := by
    rintro ⟨v, hv, hv3⟩
    rw [hsupp] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> omega
  unfold rMon
  rw [hdeg, hcard]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide,
             show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, hno3]
  rw [hsupp, Finset.sum_pair hab, erase_pair_left hab, erase_pair_right hab,
      Finset.sum_singleton, Finset.sum_singleton, r22_symm G b a, two_smul_two]

lemma rMon_two_one_one {c a b : V} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    rMon G (Finsupp.single c 2 + Finsupp.single a 1 + Finsupp.single b 1) = r211 G c a b := by
  classical
  set m := Finsupp.single c 2 + Finsupp.single a 1 + Finsupp.single b 1
  have hdeg : degM m = 4 := by simp [m, degM_add, degM_single]
  have hmc : m c = 2 := by simp [m, hca.symm, hcb.symm]
  have hma : m a = 1 := by simp [m, hca, hab.symm]
  have hmb : m b = 1 := by simp [m, hcb, hab]
  have hsupp : m.support = {c, a, b} := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxc : x = c
    · subst hxc; simp [hmc]
    · by_cases hxa : x = a
      · subst hxa; simp [hma]
      · by_cases hxb : x = b
        · subst hxb; simp [hmb]
        · have hmx : m x = 0 := by
            simp [m, Ne.symm hxc, Ne.symm hxa, Ne.symm hxb]
          simp [hxc, hxa, hxb, hmx]
  have hcard : m.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  unfold rMon
  rw [hdeg, hcard]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide,
             show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
  rw [hsupp]
  have hsum3 : ∀ f : V → MvPolynomial V (ZMod 3),
      ∑ x ∈ ({c, a, b} : Finset V), f x = f c + f a + f b := by
    intro f
    rw [Finset.sum_insert (by simp [hca, hcb]), Finset.sum_pair hab, add_assoc]
  rw [hsum3]
  simp only [hmc, hma, hmb, ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false, add_zero]
  have hec : ({c, a, b} : Finset V).erase c = {a, b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hca.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcb.symm, Or.inr (Or.inr rfl)⟩
  rw [hec, Finset.sum_pair hab, erase_pair_left hab, erase_pair_right hab,
      Finset.sum_singleton, Finset.sum_singleton, r211_symm G c b a, two_smul_two]

lemma rMon_four_distinct_of_adj
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    {u v x y : V}
    (huv_ne : u ≠ v) (hux_ne : u ≠ x) (huy_ne : u ≠ y)
    (hvx_ne : v ≠ x) (hvy_ne : v ≠ y) (hxy_ne : x ≠ y)
    (hadj : G.Adj u v) :
    rMon G (Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single u 1 + Finsupp.single v 1) =
      r4Edge G u v x y := by
  classical
  set m := Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single u 1 + Finsupp.single v 1
  have hdeg : degM m = 4 := by simp [m, degM_add, degM_single]
  have hmu : m u = 1 := by simp [m, hux_ne, huy_ne, huv_ne.symm]
  have hmv : m v = 1 := by simp [m, hvx_ne, hvy_ne, huv_ne]
  have hmx : m x = 1 := by simp [m, hux_ne.symm, hvx_ne.symm, hxy_ne.symm]
  have hmy : m y = 1 := by simp [m, huy_ne.symm, hvy_ne.symm, hxy_ne]
  have hsupp : m.support = {u, v, x, y} := by
    ext z
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hzu : z = u
    · subst hzu; simp [hmu]
    · by_cases hzv : z = v
      · subst hzv; simp [hmv]
      · by_cases hzx : z = x
        · subst hzx; simp [hmx]
        · by_cases hzy : z = y
          · subst hzy; simp [hmy]
          · have hmz : m z = 0 := by
              simp [m, Ne.symm hzu, Ne.symm hzv, Ne.symm hzx, Ne.symm hzy]
            simp [hzu, hzv, hzx, hzy, hmz]
  have hcard : m.support.card = 4 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [huv_ne, hux_ne, huy_ne]),
        Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne]), Finset.card_pair hxy_ne]
  have hex : ∃ a ∈ m.support, ∃ b ∈ m.support, G.Adj a b :=
    ⟨u, hsupp ▸ by simp, v, hsupp ▸ by simp, hadj⟩
  unfold rMon
  rw [hdeg, hcard]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide,
             show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 3 by decide, ite_false, ite_true, hex,
             dite_eq_left_iff]
  set u' := Classical.choose hex
  have hu'_spec := Classical.choose_spec hex
  have hu'_mem : u' ∈ m.support := hu'_spec.1
  set v' := Classical.choose hu'_spec.2
  have hv'_spec := Classical.choose_spec hu'_spec.2
  have hv'_mem : v' ∈ m.support := hv'_spec.1
  have hadj' : G.Adj u' v' := hv'_spec.2
  have huv'_ne : u' ≠ v' := hadj'.ne
  set rem := (m.support.erase u').erase v'
  have hv'_mem_erase : v' ∈ m.support.erase u' := Finset.mem_erase.mpr ⟨huv'_ne.symm, hv'_mem⟩
  have hrem_card : rem.card = 2 := by
    rw [Finset.card_erase_of_mem hv'_mem_erase, Finset.card_erase_of_mem hu'_mem, hcard]
  rcases Finset.card_eq_two.mp hrem_card with ⟨x', y', hxy'_ne, hrem_eq⟩
  have hsupp2 : m.support = {u', v', x', y'} := by
    have h1 : insert v' rem = m.support.erase u' := Finset.insert_erase hv'_mem_erase
    have h2 : insert u' (m.support.erase u') = m.support := Finset.insert_erase hu'_mem
    rw [← h2, ← h1, hrem_eq]
  have hsum : (2 : ZMod 3) • ∑ a ∈ rem, ∑ b ∈ rem.erase a, r4Edge G u' v' a b =
      r4Edge G u' v' x' y' := by
    rw [hrem_eq, Finset.sum_pair hxy'_ne, erase_pair_left hxy'_ne, erase_pair_right hxy'_ne,
        Finset.sum_singleton, Finset.sum_singleton, r4Edge_symm_xy G u' v' y' x', two_smul_two]
  change (2 : ZMod 3) • ∑ a ∈ rem, ∑ b ∈ rem.erase a, r4Edge G u' v' a b = r4Edge G u v x y
  rw [hsum]
  exact (r4Edge_indep G htf hno5 hcard hsupp hsupp2 hadj hadj').symm

lemma rMap_edge_ax {u v : V} (hadj : G.Adj u v) :
    linMap (rMon G) ((X u - X v) ^ 2 - 1) = 0 := by
  rw [edge_ax_expand u v, linMap_sub, linMap_add, linMap_add,
      linMap_monomial, linMap_monomial, linMap_monomial, linMap_monomial]
  simp only [one_smul]
  rw [rMon_single_two, rMon_one_one G hadj.ne, rMon_single_two, rMon_zero, q2_of_adj G hadj]
  ring

lemma rMap_mulX_domain_ax (j v : V) :
    linMap (rMon G) (X j * (X v ^ 3 - X v)) = 0 := by
  have hX3 : (X v : MvPolynomial V (ZMod 3)) ^ 3 = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hexp : X j * ((X v : MvPolynomial V (ZMod 3)) ^ 3 - X v) =
      monomial (Finsupp.single v 3 + Finsupp.single j 1) 1 -
      monomial (Finsupp.single v 1 + Finsupp.single j 1) 1 := by
    rw [mul_sub, hX3, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, add_comm (Finsupp.single j 1) (Finsupp.single v 3), add_comm (Finsupp.single j 1) (Finsupp.single v 1)]
  rw [hexp, linMap_sub, linMap_monomial, linMap_monomial]
  simp only [one_smul]
  by_cases hvj : v = j
  · subst hvj
    rw [← Finsupp.single_add, ← Finsupp.single_add, rMon_single_four, rMon_single_two, sub_self]
  · rw [rMon_three_one G hvj, rMon_one_one G hvj, sub_self]

lemma r211_pair_cancel (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {u v w : V} (hadj : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    r211 G u v w + r211 G v u w = 0 := by
  classical
  by_cases hvw : G.Adj v w
  · have huw : ¬ G.Adj u w := htf u v w hadj hvw
    have hd2 : dist2 G u w := ⟨Ne.symm hwu, huw, v, hadj, hvw⟩
    simp only [r211, hvw, huw, hadj.symm, and_self, ite_true, ite_false]
    rw [r22_of_adj G hadj, r22_of_dist2 G hd2]
    ring
  · by_cases huw : G.Adj u w
    · have hd2 : dist2 G v w := ⟨Ne.symm hwv, hvw, u, hadj.symm, huw⟩
      simp only [r211, hvw, huw, hadj, and_self, ite_true, ite_false]
      rw [r22_of_adj G hadj.symm, r22_of_dist2 G hd2]
      ring
    · simp only [r211, hvw, huw, hadj, hadj.symm, ite_false, ite_true,
                 and_false, true_or, or_true]
      ring

lemma rMap_mulXX_edge_ax
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (i j : V) {u v : V} (hadj : G.Adj u v) :
    linMap (rMon G) (X i * (X j * ((X u - X v) ^ 2 - 1))) = 0 := by
  have huv : u ≠ v := hadj.ne
  rw [mul_edge_ax_expand i j u v, linMap_sub, linMap_add, linMap_add,
      linMap_monomial, linMap_monomial, linMap_monomial, linMap_monomial]
  simp only [one_smul]
  rw [rMon_single_add_single]
  by_cases hiu : i = u
  · subst i
    by_cases hju : j = u
    · subst j
      have hm1 : Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single u 2 = Finsupp.single u 4 := by
        rw [← Finsupp.single_add, ← Finsupp.single_add]
      have hm2 : Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single v 1 =
          Finsupp.single u 3 + Finsupp.single v 1 := by
        rw [← Finsupp.single_add, ← Finsupp.single_add]
      have hm3 : Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single v 2 =
          Finsupp.single u 2 + Finsupp.single v 2 := by
        rw [← Finsupp.single_add]
      rw [hm1, hm2, hm3, rMon_single_four, rMon_three_one G huv, rMon_two_two G huv,
          q2_self, q2_of_adj G hadj, r22_of_adj G hadj]
      ring
    · by_cases hjv : j = v
      · subst j
        have hm1 : Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single u 2 =
            Finsupp.single u 3 + Finsupp.single v 1 := by
          rw [add_right_comm, ← Finsupp.single_add]
        have hm2 : Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single v 1 =
            Finsupp.single u 2 + Finsupp.single v 2 := by
          rw [add_right_comm (Finsupp.single u 1) (Finsupp.single v 1) (Finsupp.single u 1),
              ← Finsupp.single_add, add_assoc, ← Finsupp.single_add]
        have hm3 : Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single v 2 =
            Finsupp.single v 3 + Finsupp.single u 1 := by
          rw [add_assoc, ← Finsupp.single_add, add_comm]
        rw [hm1, hm2, hm3, rMon_three_one G huv, rMon_two_two G huv, rMon_three_one G huv.symm,
            q2_of_adj G hadj, q2_of_adj G hadj.symm, r22_of_adj G hadj]
        ring
      · have hm1 : Finsupp.single u 1 + Finsupp.single j 1 + Finsupp.single u 2 =
            Finsupp.single u 3 + Finsupp.single j 1 := by
          rw [add_right_comm, ← Finsupp.single_add]
        have hm2 : Finsupp.single u 1 + Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1 =
            Finsupp.single u 2 + Finsupp.single v 1 + Finsupp.single j 1 := by
          rw [add_right_comm (Finsupp.single u 1) (Finsupp.single j 1) (Finsupp.single u 1),
              ← Finsupp.single_add, add_right_comm]
        have hm3 : Finsupp.single u 1 + Finsupp.single j 1 + Finsupp.single v 2 =
            Finsupp.single v 2 + Finsupp.single u 1 + Finsupp.single j 1 := by
          rw [add_comm (Finsupp.single u 1 + Finsupp.single j 1) (Finsupp.single v 2), ← add_assoc]
        rw [hm1, hm2, hm3, rMon_three_one G (Ne.symm hju),
            rMon_two_one_one G huv (Ne.symm hju) (Ne.symm hjv),
            rMon_two_one_one G huv.symm (Ne.symm hjv) (Ne.symm hju)]
        have hc := r211_pair_cancel G htf hadj hju hjv
        rw [show q2 G u j + r211 G u v j + r211 G v u j - q2 G u j = r211 G u v j + r211 G v u j by ring, hc]
  · by_cases hiv : i = v
    · subst i
      by_cases hju : j = u
      · subst j
        have hm1 : Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single u 2 =
            Finsupp.single u 3 + Finsupp.single v 1 := by
          rw [add_assoc, ← Finsupp.single_add, add_comm]
        have hm2 : Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single v 1 =
            Finsupp.single u 2 + Finsupp.single v 2 := by
          rw [add_assoc (Finsupp.single v 1), ← Finsupp.single_add, add_comm (Finsupp.single v 1), add_assoc, ← Finsupp.single_add]
        have hm3 : Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single v 2 =
            Finsupp.single v 3 + Finsupp.single u 1 := by
          rw [add_right_comm, ← Finsupp.single_add]
        rw [hm1, hm2, hm3, rMon_three_one G huv, rMon_two_two G huv, rMon_three_one G huv.symm,
            q2_of_adj G hadj, q2_of_adj G hadj.symm, r22_of_adj G hadj]
        ring
      · by_cases hjv : j = v
        · subst j
          have hm1 : Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single u 2 =
              Finsupp.single u 2 + Finsupp.single v 2 := by
            rw [← Finsupp.single_add, add_comm]
          have hm2 : Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single v 1 =
              Finsupp.single v 3 + Finsupp.single u 1 := by
            rw [← Finsupp.single_add, add_right_comm, ← Finsupp.single_add]
          have hm3 : Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single v 2 =
              Finsupp.single v 4 := by
            rw [← Finsupp.single_add, ← Finsupp.single_add]
          rw [hm1, hm2, hm3, rMon_two_two G huv, rMon_three_one G huv.symm, rMon_single_four,
              q2_self, q2_of_adj G hadj.symm, r22_of_adj G hadj]
          ring
        · have hm1 : Finsupp.single v 1 + Finsupp.single j 1 + Finsupp.single u 2 =
              Finsupp.single u 2 + Finsupp.single v 1 + Finsupp.single j 1 := by
            rw [add_comm (Finsupp.single v 1 + Finsupp.single j 1) (Finsupp.single u 2), ← add_assoc]
          have hm2 : Finsupp.single v 1 + Finsupp.single j 1 + Finsupp.single u 1 + Finsupp.single v 1 =
              Finsupp.single v 2 + Finsupp.single u 1 + Finsupp.single j 1 := by
            rw [add_right_comm (Finsupp.single v 1 + Finsupp.single j 1), add_right_comm (Finsupp.single v 1) (Finsupp.single j 1) (Finsupp.single v 1),
                ← Finsupp.single_add, add_right_comm]
          have hm3 : Finsupp.single v 1 + Finsupp.single j 1 + Finsupp.single v 2 =
              Finsupp.single v 3 + Finsupp.single j 1 := by
            rw [add_right_comm, ← Finsupp.single_add]
          rw [hm1, hm2, hm3, rMon_two_one_one G huv (Ne.symm hju) (Ne.symm hjv),
              rMon_two_one_one G huv.symm (Ne.symm hjv) (Ne.symm hju),
              rMon_three_one G (Ne.symm hjv)]
          have hc := r211_pair_cancel G htf hadj hju hjv
          rw [show r211 G u v j + r211 G v u j + q2 G v j - q2 G v j = r211 G u v j + r211 G v u j by ring, hc]
    · by_cases hju : j = u
      · subst j
        have hm1 : Finsupp.single i 1 + Finsupp.single u 1 + Finsupp.single u 2 =
            Finsupp.single u 3 + Finsupp.single i 1 := by
          rw [add_assoc, ← Finsupp.single_add, add_comm]
        have hm2 : Finsupp.single i 1 + Finsupp.single u 1 + Finsupp.single u 1 + Finsupp.single v 1 =
            Finsupp.single u 2 + Finsupp.single v 1 + Finsupp.single i 1 := by
          rw [add_assoc (Finsupp.single i 1), ← Finsupp.single_add, add_comm (Finsupp.single i 1), add_right_comm]
        have hm3 : Finsupp.single i 1 + Finsupp.single u 1 + Finsupp.single v 2 =
            Finsupp.single v 2 + Finsupp.single u 1 + Finsupp.single i 1 := by
          rw [add_comm (Finsupp.single i 1) (Finsupp.single u 1), add_comm (Finsupp.single u 1 + Finsupp.single i 1) (Finsupp.single v 2), ← add_assoc]
        rw [hm1, hm2, hm3, rMon_three_one G (Ne.symm hiu),
            rMon_two_one_one G huv (Ne.symm hiu) (Ne.symm hiv),
            rMon_two_one_one G huv.symm (Ne.symm hiv) (Ne.symm hiu), q2_symm G i u]
        have hc := r211_pair_cancel G htf hadj hiu hiv
        rw [show q2 G u i + r211 G u v i + r211 G v u i - q2 G u i = r211 G u v i + r211 G v u i by ring, hc]
      · by_cases hjv : j = v
        · subst j
          have hm1 : Finsupp.single i 1 + Finsupp.single v 1 + Finsupp.single u 2 =
              Finsupp.single u 2 + Finsupp.single v 1 + Finsupp.single i 1 := by
            rw [add_comm (Finsupp.single i 1) (Finsupp.single v 1), add_comm (Finsupp.single v 1 + Finsupp.single i 1) (Finsupp.single u 2), ← add_assoc]
          have hm2 : Finsupp.single i 1 + Finsupp.single v 1 + Finsupp.single u 1 + Finsupp.single v 1 =
              Finsupp.single v 2 + Finsupp.single u 1 + Finsupp.single i 1 := by
            rw [add_right_comm (Finsupp.single i 1 + Finsupp.single v 1), add_assoc (Finsupp.single i 1), ← Finsupp.single_add, add_comm (Finsupp.single i 1), add_right_comm]
          have hm3 : Finsupp.single i 1 + Finsupp.single v 1 + Finsupp.single v 2 =
              Finsupp.single v 3 + Finsupp.single i 1 := by
            rw [add_assoc, ← Finsupp.single_add, add_comm]
          rw [hm1, hm2, hm3, rMon_two_one_one G huv (Ne.symm hiu) (Ne.symm hiv),
              rMon_two_one_one G huv.symm (Ne.symm hiv) (Ne.symm hiu),
              rMon_three_one G (Ne.symm hiv), q2_symm G i v]
          have hc := r211_pair_cancel G htf hadj hiu hiv
          rw [show r211 G u v i + r211 G v u i + q2 G v i - q2 G v i = r211 G u v i + r211 G v u i by ring, hc]
        · by_cases hij : i = j
          · subst j
            have hm1 : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single u 2 =
                Finsupp.single i 2 + Finsupp.single u 2 := by
              rw [← Finsupp.single_add]
            have hm2 : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single u 1 + Finsupp.single v 1 =
                Finsupp.single i 2 + Finsupp.single u 1 + Finsupp.single v 1 := by
              rw [← Finsupp.single_add]
            have hm3 : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single v 2 =
                Finsupp.single i 2 + Finsupp.single v 2 := by
              rw [← Finsupp.single_add]
            rw [hm1, hm2, hm3, rMon_two_two G hiu, rMon_two_one_one G hiu hiv huv,
                rMon_two_two G hiv, q2_self]
            classical
            simp only [r211, hadj, ite_true]
            ring
          · have hm1 : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single u 2 =
                Finsupp.single u 2 + Finsupp.single i 1 + Finsupp.single j 1 := by
              rw [add_comm (Finsupp.single i 1 + Finsupp.single j 1) (Finsupp.single u 2), ← add_assoc]
            have hm3 : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single v 2 =
                Finsupp.single v 2 + Finsupp.single i 1 + Finsupp.single j 1 := by
              rw [add_comm (Finsupp.single i 1 + Finsupp.single j 1) (Finsupp.single v 2), ← add_assoc]
            rw [hm1, hm3, rMon_two_one_one G (Ne.symm hiu) (Ne.symm hju) hij,
                rMon_four_distinct_of_adj G htf hno5 huv (Ne.symm hiu) (Ne.symm hju)
                  (Ne.symm hiv) (Ne.symm hjv) hij hadj,
                rMon_two_one_one G (Ne.symm hiv) (Ne.symm hjv) hij]
            unfold r4Edge
            ring

noncomputable def evenPart (p : MvPolynomial V (ZMod 3)) : MvPolynomial V (ZMod 3) :=
  ∑ m ∈ p.support, if degM m % 2 = 0 then monomial m (p.coeff m) else 0

noncomputable def oddPart (p : MvPolynomial V (ZMod 3)) : MvPolynomial V (ZMod 3) :=
  ∑ m ∈ p.support, if degM m % 2 = 1 then monomial m (p.coeff m) else 0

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

lemma oddPart_coeff (p : MvPolynomial V (ZMod 3)) (m : V →₀ ℕ) :
    (oddPart p).coeff m = if degM m % 2 = 1 then p.coeff m else 0 := by
  unfold oddPart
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

lemma oddPart_zero : oddPart (0 : MvPolynomial V (ZMod 3)) = 0 := by
  ext m; simp [oddPart_coeff]

lemma evenPart_add (p q : MvPolynomial V (ZMod 3)) :
    evenPart (p + q) = evenPart p + evenPart q := by
  ext m
  have h1 : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  have h2 : (evenPart p + evenPart q).coeff m = (evenPart p).coeff m + (evenPart q).coeff m := by simp
  rw [evenPart_coeff, h2, evenPart_coeff, evenPart_coeff, h1]
  split_ifs <;> simp

lemma oddPart_add (p q : MvPolynomial V (ZMod 3)) :
    oddPart (p + q) = oddPart p + oddPart q := by
  ext m
  have h1 : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  have h2 : (oddPart p + oddPart q).coeff m = (oddPart p).coeff m + (oddPart q).coeff m := by simp
  rw [oddPart_coeff, h2, oddPart_coeff, oddPart_coeff, h1]
  split_ifs <;> simp

lemma evenPart_smul (c : ZMod 3) (p : MvPolynomial V (ZMod 3)) :
    evenPart (c • p) = c • evenPart p := by
  ext m
  simp only [evenPart_coeff, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

lemma oddPart_smul (c : ZMod 3) (p : MvPolynomial V (ZMod 3)) :
    oddPart (c • p) = c • oddPart p := by
  ext m
  simp only [oddPart_coeff, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

lemma evenPart_one : evenPart (1 : MvPolynomial V (ZMod 3)) = 1 := by
  ext m
  rw [evenPart_coeff]
  by_cases hm : m = 0
  · subst hm; simp [degM_zero]
  · have h1 : (1 : MvPolynomial V (ZMod 3)).coeff m = 0 := by
      rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr (fun h => (hm h.symm).elim)]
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
  split_ifs with hev
  · rw [hsub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single v 3 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    have h2 : Finsupp.single v 1 ≠ m := by
      intro h; subst h; simp [degM_single] at hev
    simp [h1, h2]
  · rfl

lemma oddPart_domain_ax (v : V) :
    oddPart ((X v : MvPolynomial V (ZMod 3)) ^ 3 - X v) = X v ^ 3 - X v := by
  ext m
  rw [oddPart_coeff]
  have hX3 : (X v : MvPolynomial V (ZMod 3)) ^ 3 = monomial (Finsupp.single v 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsub : ((X v : MvPolynomial V (ZMod 3)) ^ 3 - X v).coeff m =
      (monomial (Finsupp.single v 3) (1 : ZMod 3)).coeff m -
        (monomial (Finsupp.single v 1) (1 : ZMod 3)).coeff m := by
    rw [hX3, MvPolynomial.X]; simp
  split_ifs with hodd
  · rfl
  · rw [hsub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single v 3 ≠ m := by
      intro h; subst h; simp [degM_single] at hodd
    have h2 : Finsupp.single v 1 ≠ m := by
      intro h; subst h; simp [degM_single] at hodd
    simp [h1, h2]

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
    rw [hsplit, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [h1, h2, h3, h4]

lemma oddPart_edge_ax (u v : V) :
    oddPart (((X u - X v : MvPolynomial V (ZMod 3)) ^ 2 - 1)) = 0 := by
  ext m
  rw [oddPart_coeff]
  have hz : (0 : MvPolynomial V (ZMod 3)).coeff m = 0 := by simp
  rw [hz]
  split_ifs with hodd
  · rw [edge_ax_expand]
    have h1 : Finsupp.single u 2 ≠ m := by
      intro h; subst h; simp [degM_single] at hodd
    have h2 : Finsupp.single u 1 + Finsupp.single v 1 ≠ m := by
      intro h; subst h; simp [degM_add, degM_single] at hodd
    have h3 : Finsupp.single v 2 ≠ m := by
      intro h; subst h; simp [degM_single] at hodd
    have h4 : (0 : V →₀ ℕ) ≠ m := by
      intro h; subst h; simp [degM_zero] at hodd
    have hsplit : ∀ a b c d : MvPolynomial V (ZMod 3),
        (a + b + c - d).coeff m = a.coeff m + b.coeff m + c.coeff m - d.coeff m := by
      intro a b c d; simp
    rw [hsplit, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [h1, h2, h3, h4]
  · rfl

lemma evenPart_mulX (j : V) (p : MvPolynomial V (ZMod 3)) :
    evenPart (X j * p) = X j * oddPart p := by
  ext m
  rw [evenPart_coeff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
      MvPolynomial.coeff_monomial_mul']
  by_cases hle : Finsupp.single j 1 ≤ m
  · simp only [hle, ite_true, one_mul]
    have hdeg : degM (m - Finsupp.single j 1) + 1 = degM m := by
      have hadd := tsub_add_cancel_of_le hle
      have := congrArg degM hadd
      rw [degM_add, degM_single] at this
      exact this
    rw [oddPart_coeff]
    by_cases hev : degM m % 2 = 0
    · have hodd : degM (m - Finsupp.single j 1) % 2 = 1 := by omega
      simp [hev, hodd]
    · have hnot : degM (m - Finsupp.single j 1) % 2 ≠ 1 := by omega
      simp [hev, hnot]
  · simp [hle]

lemma oddPart_mulX (j : V) (p : MvPolynomial V (ZMod 3)) :
    oddPart (X j * p) = X j * evenPart p := by
  ext m
  rw [oddPart_coeff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
      MvPolynomial.coeff_monomial_mul']
  by_cases hle : Finsupp.single j 1 ≤ m
  · simp only [hle, ite_true, one_mul]
    have hdeg : degM (m - Finsupp.single j 1) + 1 = degM m := by
      have hadd := tsub_add_cancel_of_le hle
      have := congrArg degM hadd
      rw [degM_add, degM_single] at this
      exact this
    rw [evenPart_coeff]
    by_cases hodd : degM m % 2 = 1
    · have hev : degM (m - Finsupp.single j 1) % 2 = 0 := by omega
      simp [hodd, hev]
    · have hnot : degM (m - Finsupp.single j 1) % 2 ≠ 0 := by omega
      simp [hodd, hnot]
  · simp [hle]

lemma totalDegree_le_three_of_mulX_le_four (j : V) (p : MvPolynomial V (ZMod 3))
    (h : (X j * p).totalDegree ≤ 4) : p.totalDegree ≤ 3 := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  have hne : p.coeff m ≠ 0 := (MvPolynomial.mem_support_iff).mp hm
  have hcoeff : (X j * p).coeff (Finsupp.single j 1 + m) = p.coeff m := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
  have hmem : Finsupp.single j 1 + m ∈ (X j * p).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact hne
  have hle : degM (Finsupp.single j 1 + m) ≤ 4 :=
    le_trans (MvPolynomial.le_totalDegree hmem) h
  rw [degM_add, degM_single] at hle
  change degM m ≤ 3
  omega

noncomputable def edgeSpan : Submodule (ZMod 3) (MvPolynomial V (ZMod 3)) :=
  Submodule.span (ZMod 3) { p | ∃ u v : V, G.Adj u v ∧ p = (X u - X v) ^ 2 - 1 }

noncomputable def oddSpan : Submodule (ZMod 3) (MvPolynomial V (ZMod 3)) :=
  Submodule.span (ZMod 3)
    ({ p | ∃ v : V, p = X v ^ 3 - X v } ∪
     { p | ∃ j u v : V, G.Adj u v ∧ p = X j * ((X u - X v) ^ 2 - 1) })

lemma degM_eq_zero_iff (m : V →₀ ℕ) : degM m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext x
    rw [Finsupp.zero_apply]
    by_contra hx
    have hxmem : x ∈ m.support := Finsupp.mem_support_iff.mpr hx
    have hle : m x ≤ degM m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxmem
    omega
  · rintro rfl; exact degM_zero

lemma degM_eq_two_iff (m : V →₀ ℕ) :
    degM m = 2 ↔ (∃ a : V, m = Finsupp.single a 2) ∨
      ∃ a b : V, a ≠ b ∧ m = Finsupp.single a 1 + Finsupp.single b 1 := by
  constructor
  · intro h
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : degM m = 0 := by simp [degM, Finsupp.sum, hempty]
      omega
    rcases hne with ⟨a, ha⟩
    have hapos : 1 ≤ m a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
    have hale : m a ≤ 2 := h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
    by_cases ha2 : m a = 2
    · left
      refine ⟨a, ?_⟩
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [ha2]
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun he => (hxa he.symm).elim)]
        by_contra hx0
        have hx : x ∈ m.support := Finsupp.mem_support_iff.mpr hx0
        have hsub : ({a, x} : Finset V) ⊆ m.support := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hsum : ∑ y ∈ ({a, x} : Finset V), m y ≤ degM m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (fun he => hxa he.symm)] at hsum
        have hxpos : 1 ≤ m x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
        omega
    · have ha1 : m a = 1 := by omega
      have hne2 : (m.support.erase a).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum : degM m = m a := by
          unfold degM Finsupp.sum
          rw [← Finset.add_sum_erase m.support (fun x => m x) ha, hempty, Finset.sum_empty, add_zero]
        omega
      rcases hne2 with ⟨b, hb⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbmem : b ∈ m.support := (Finset.mem_erase.mp hb).2
      have hbpos : 1 ≤ m b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hbmem))
      have hsub : ({a, b} : Finset V) ⊆ m.support := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hsum : ∑ y ∈ ({a, b} : Finset V), m y ≤ degM m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hba.symm] at hsum
      have hb1 : m b = 1 := by omega
      right
      refine ⟨a, b, hba.symm, ?_⟩
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [hba, ha1]
      · by_cases hxb : x = b
        · subst hxb; simp [hba.symm, hb1]
        · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
              ite_eq_right_iff.mpr (fun he => (hxa he.symm).elim),
              ite_eq_right_iff.mpr (fun he => (hxb he.symm).elim), add_zero]
          by_contra hx0
          have hx : x ∈ m.support := Finsupp.mem_support_iff.mpr hx0
          have hsub3 : ({a, b, x} : Finset V) ⊆ m.support := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have hsum3 : ∑ y ∈ ({a, b, x} : Finset V), m y ≤ degM m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => Nat.zero_le _)
          have hax : a ≠ x := Ne.symm hxa
          have hbx : b ≠ x := Ne.symm hxb
          rw [Finset.sum_insert (by simp [hba.symm, hax]), Finset.sum_pair hbx] at hsum3
          have hxpos : 1 ≤ m x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
          omega
  · rintro (⟨a, rfl⟩ | ⟨a, b, _, rfl⟩) <;> simp [degM_add, degM_single]

lemma mon_sub_rMon_mem_edgeSpan (m : V →₀ ℕ) (hdeg : degM m ≤ 3) (hev : degM m % 2 = 0) :
    monomial m (1 : ZMod 3) - rMon G m ∈ edgeSpan G := by
  have hcases : degM m = 0 ∨ degM m = 2 := by omega
  rcases hcases with h0 | h2
  · rw [(degM_eq_zero_iff m).mp h0, rMon_zero]
    have h1 : monomial (0 : V →₀ ℕ) (1 : ZMod 3) = 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    rw [h1, sub_self]
    exact Submodule.zero_mem _
  · rcases (degM_eq_two_iff m).mp h2 with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
    · rw [rMon_single_two]
      have hx2 : monomial (Finsupp.single a 2) (1 : ZMod 3) = X a ^ 2 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hx2, sub_self]
      exact Submodule.zero_mem _
    · rw [rMon_one_one G hab]
      have hxy : monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ZMod 3) = X a * X b := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hxy]
      by_cases hadj : G.Adj a b
      · rw [q2_of_adj G hadj]
        have heq : X a * X b - (1 - X a ^ 2 - X b ^ 2 : MvPolynomial V (ZMod 3)) =
            (X a - X b) ^ 2 - 1 := by
          linear_combination (X a * X b) * (char3_mv (V := V))
        rw [heq]
        exact Submodule.subset_span ⟨a, b, hadj, rfl⟩
      · rw [q2_of_nonadj G hab hadj, sub_self]
        exact Submodule.zero_mem _

lemma evenPart_mem_edgeSpan_of_rMap_zero {p : MvPolynomial V (ZMod 3)}
    (hpdeg : p.totalDegree ≤ 3) (hr : linMap (rMon G) (evenPart p) = 0) :
    evenPart p ∈ edgeSpan G := by
  have heq : evenPart p = evenPart p - linMap (rMon G) (evenPart p) := by rw [hr, sub_zero]
  rw [heq]
  have hsum : evenPart p - linMap (rMon G) (evenPart p) =
      ∑ m ∈ (evenPart p).support, (evenPart p).coeff m • (monomial m 1 - rMon G m) := by
    have h1 : evenPart p = ∑ m ∈ (evenPart p).support, (evenPart p).coeff m • monomial m (1 : ZMod 3) := by
      conv_lhs => rw [MvPolynomial.as_sum (evenPart p)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => arg 1; rw [h1]
    unfold linMap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [smul_sub]
  rw [hsum]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  have hcoeff := (MvPolynomial.mem_support_iff).mp hm
  rw [evenPart_coeff] at hcoeff
  have hev : degM m % 2 = 0 := by
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)] at hcoeff
    exact hcoeff rfl
  rw [ite_eq_left_iff.mpr (fun h => (h hev).elim)] at hcoeff
  have hpmem : m ∈ p.support := (MvPolynomial.mem_support_iff).mpr hcoeff
  have hmdeg : degM m ≤ 3 := le_trans (MvPolynomial.le_totalDegree hpmem) hpdeg
  exact Submodule.smul_mem _ _ (mon_sub_rMon_mem_edgeSpan G m hmdeg hev)

lemma inv_of_derivable
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    {p : MvPolynomial V (ZMod 3)} (hp : PC3Derivable (color3System G) 4 p) :
    linMap (rMon G) (evenPart p) = 0 ∧ oddPart p ∈ oddSpan G := by
  induction hp with
  | @ax p hp _ =>
    rcases hp with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [evenPart_domain_ax, linMap_zero]
      · rw [oddPart_domain_ax]
        exact Submodule.subset_span (Or.inl ⟨v, rfl⟩)
    · refine ⟨?_, ?_⟩
      · rw [evenPart_edge_ax]
        exact rMap_edge_ax G huv
      · rw [oddPart_edge_ax]
        exact Submodule.zero_mem _
  | zero =>
    exact ⟨by rw [evenPart_zero, linMap_zero], by rw [oddPart_zero]; exact Submodule.zero_mem _⟩
  | add _ _ ihp ihq =>
    exact ⟨by rw [evenPart_add, linMap_add, ihp.1, ihq.1, add_zero],
           by rw [oddPart_add]; exact Submodule.add_mem _ ihp.2 ihq.2⟩
  | smul c _ ihp =>
    exact ⟨by rw [evenPart_smul, linMap_smul, ihp.1, smul_zero],
           by rw [oddPart_smul]; exact Submodule.smul_mem _ c ihp.2⟩
  | @mulX j p _ hdeg ihp =>
    have hpdeg : p.totalDegree ≤ 3 := totalDegree_le_three_of_mulX_le_four j p hdeg
    refine ⟨?_, ?_⟩
    · rw [evenPart_mulX]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ihp.2
      · rintro _ (⟨v, rfl⟩ | ⟨k, u, v, huv, rfl⟩)
        · exact rMap_mulX_domain_ax G j v
        · exact rMap_mulXX_edge_ax G htf hno5 j k huv
      · rw [mul_zero, linMap_zero]
      · intro x y _ _ hx hy
        rw [mul_add, linMap_add, hx, hy, add_zero]
      · intro c x _ hx
        rw [mul_smul_comm, linMap_smul, hx, smul_zero]
    · rw [oddPart_mulX]
      have hev_mem : evenPart p ∈ edgeSpan G := evenPart_mem_edgeSpan_of_rMap_zero G hpdeg ihp.1
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hev_mem
      · rintro _ ⟨u, v, huv, rfl⟩
        exact Submodule.subset_span (Or.inr ⟨j, u, v, huv, rfl⟩)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

lemma not_refutable_of_odd_girth_ge_7
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno5 : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) :
    ¬ PC3Refutable (color3System G) 4 := by
  intro href
  have h1 := (inv_of_derivable G htf hno5 href).1
  rw [evenPart_one, linMap_one, rMon_zero] at h1
  exact one_ne_zero h1

end GraphDefs

end Retraction

section NonColorable


def step (a b : ZMod 3) : ℤ :=
  if b - a = 1 then 1 else -1

lemma step_antisymm (a b : ZMod 3) (h : a ≠ b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma step_four_cycle (a b c d : ZMod 3)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    step a b + step b c + step c d + step d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | contradiction | decide

lemma step_mod2 (a b : ZMod 3) : ((step a b : ℤ) : ZMod 2) = 1 := by
  fin_cases a <;> fin_cases b <;> decide

def vtx (r l : ℕ) (hl : l < r) (i : ZMod (2 * r + 1)) : Fin (r * (2 * r + 1) + 1) :=
  ⟨l * (2 * r + 1) + i.val, by
    have hmul : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) :=
      Nat.mul_le_mul_right (2 * r + 1) hl
    have hi : i.val < 2 * r + 1 := ZMod.val_lt i
    linarith⟩

def apex (r : ℕ) : Fin (r * (2 * r + 1) + 1) :=
  ⟨r * (2 * r + 1), by omega⟩

lemma cycleAdj_add_one {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    cycleAdj (2 * r + 1) i.val (i + (1 : ZMod (2 * r + 1))).val := by
  left
  have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]

lemma add_one_ne {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    i ≠ i + (1 : ZMod (2 * r + 1)) := by
  intro h
  have h0 : (0 : ZMod (2 * r + 1)) = 1 := by
    have := congrArg (fun x => x - i) h
    simpa using this
  have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_one] at hv
  omega

lemma adj_base {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r 0 hr i) (vtx r 0 hr (i + 1)) := by
  refine ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [vtx, zero_mul, zero_add] at hv
    exact add_one_ne hr i (ZMod.val_injective (2 * r + 1) hv)
  · simp only [vtx, zero_mul, zero_add]; exact ZMod.val_lt i
  · simp only [vtx, zero_mul, zero_add]; exact ZMod.val_lt (i + 1)
  · simp only [vtx, zero_mul, zero_add]; exact cycleAdj_add_one hr i

lemma adj_up_right {r l : ℕ} (hl : l + 1 < r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r l (by omega) i) (vtx r (l + 1) hl (i + 1)) := by
  have hr : 1 ≤ r := by omega
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi1 : i.val < 2 * r + 1 := ZMod.val_lt i
  have hi2 : (i + 1).val < 2 * r + 1 := ZMod.val_lt (i + 1)
  have hdiv1 : (vtx r l (by omega) i).val / (2 * r + 1) = l := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi1, add_zero]
  have hmod1 : (vtx r l (by omega) i).val % (2 * r + 1) = i.val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hdiv2 : (vtx r (l + 1) hl (i + 1)).val / (2 * r + 1) = l + 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi2, add_zero]
  have hmod2 : (vtx r (l + 1) hl (i + 1)).val % (2 * r + 1) = (i + 1).val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
  have hne : vtx r l (by omega) i ≠ vtx r (l + 1) hl (i + 1) := by
    intro h
    have := congrArg (fun x => x.val / (2 * r + 1)) h
    rw [hdiv1, hdiv2] at this
    omega
  refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
  · dsimp [vtx]
    have : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  · dsimp [vtx]
    have : (l + 2) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ hl
    linarith
  · left; rw [hdiv1, hdiv2]
  · rw [hmod1, hmod2]; exact cycleAdj_add_one hr i

lemma adj_up_left {r l : ℕ} (hl : l + 1 < r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r l (by omega) (i + 1)) (vtx r (l + 1) hl i) := by
  have hr : 1 ≤ r := by omega
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi1 : (i + 1).val < 2 * r + 1 := ZMod.val_lt (i + 1)
  have hi2 : i.val < 2 * r + 1 := ZMod.val_lt i
  have hdiv1 : (vtx r l (by omega) (i + 1)).val / (2 * r + 1) = l := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi1, add_zero]
  have hmod1 : (vtx r l (by omega) (i + 1)).val % (2 * r + 1) = (i + 1).val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hdiv2 : (vtx r (l + 1) hl i).val / (2 * r + 1) = l + 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi2, add_zero]
  have hmod2 : (vtx r (l + 1) hl i).val % (2 * r + 1) = i.val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
  have hne : vtx r l (by omega) (i + 1) ≠ vtx r (l + 1) hl i := by
    intro h
    have := congrArg (fun x => x.val / (2 * r + 1)) h
    rw [hdiv1, hdiv2] at this
    omega
  refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
  · dsimp [vtx]
    have : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  · dsimp [vtx]
    have : (l + 2) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ hl
    linarith
  · left; rw [hdiv1, hdiv2]
  · rw [hmod1, hmod2]; exact Or.symm (cycleAdj_add_one hr i)

lemma adj_apex {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r (r - 1) (by omega) i) (apex r) := by
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi : i.val < 2 * r + 1 := ZMod.val_lt i
  have hlt : (vtx r (r - 1) (by omega) i).val < r * (2 * r + 1) := by
    dsimp [vtx]
    have : (r - 1 + 1) * (2 * r + 1) = r * (2 * r + 1) := by congr 1; omega
    linarith
  have hdiv : (vtx r (r - 1) (by omega) i).val / (2 * r + 1) = r - 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi, add_zero]
  have hne : vtx r (r - 1) (by omega) i ≠ apex r := by
    intro h
    have hv := congrArg Fin.val h
    have ha : (apex r).val = r * (2 * r + 1) := rfl
    omega
  refine ⟨hne, Or.inr (Or.inr (Or.inr ⟨rfl, hlt, ?_⟩))⟩
  rw [hdiv]; omega

def wBase (r : ℕ) (hr : 1 ≤ r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) : ℤ :=
  ∑ i : ZMod (2 * r + 1), step (c (vtx r 0 hr i)) (c (vtx r 0 hr (i + 1)))

def wLev (r l : ℕ) (hl : l + 1 < r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) : ℤ :=
  ∑ i : ZMod (2 * r + 1),
    (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) hl (i + 1))) +
     step (c (vtx r (l + 1) hl (i + 1))) (c (vtx r l (by omega) (i + 2))))

lemma wBase_ne_zero (r : ℕ) (hr : 1 ≤ r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) :
    wBase r hr c ≠ 0 := by
  intro h0
  have hz : ((wBase r hr c : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
  unfold wBase at hz
  rw [Int.cast_sum] at hz
  have hsum : (∑ i : ZMod (2 * r + 1),
      ((step (c (vtx r 0 hr i)) (c (vtx r 0 hr (i + 1))) : ℤ) : ZMod 2)) =
      ((2 * r + 1 : ℕ) : ZMod 2) := by
    simp [step_mod2, ZMod.card]
  rw [hsum] at hz
  have hodd : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hodd] at hz
  exact one_ne_zero hz

lemma wLev_zero {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r 0 (by omega) c = 2 * wBase r (by omega) c := by
  have hr1 : 1 ≤ r := by omega
  have hterm : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r 0 hr1 i)) (c (vtx r 1 (by omega) (i + 1))) +
      step (c (vtx r 1 (by omega) (i + 1))) (c (vtx r 0 hr1 (i + 2))) =
      step (c (vtx r 0 hr1 i)) (c (vtx r 0 hr1 (i + 1))) +
      step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2))) := by
    intro i
    have h1 : c (vtx r 0 hr1 i) ≠ c (vtx r 1 (by omega) (i + 1)) :=
      hc _ _ (adj_up_right (by omega) i)
    have h2 : c (vtx r 1 (by omega) (i + 1)) ≠ c (vtx r 0 hr1 (i + 2)) := by
      have ha := adj_up_left (r := r) (l := 0) (by omega) (i + 1)
      have heq : (i + 1) + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h3 : c (vtx r 0 hr1 (i + 2)) ≠ c (vtx r 0 hr1 (i + 1)) := by
      have ha := adj_base hr1 (i + 1)
      have heq : (i + 1) + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h4 : c (vtx r 0 hr1 (i + 1)) ≠ c (vtx r 0 hr1 i) :=
      (hc _ _ (adj_base hr1 i)).symm
    have hcyc := step_four_cycle _ _ _ _ h1 h2 h3 h4
    have ha3 := step_antisymm _ _ h3
    have ha4 := step_antisymm _ _ h4
    linarith
  unfold wLev
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have hshift :
      (∑ i : ZMod (2 * r + 1), step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2)))) =
      wBase r hr1 c := by
    unfold wBase
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r 0 hr1 j)) (c (vtx r 0 hr1 (j + 1)))))
    have heq : i + (2 : ZMod (2 * r + 1)) = (i + 1) + 1 := by ring
    change step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2))) =
      step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 ((i + 1) + 1)))
    rw [heq]
  rw [hshift]
  unfold wBase
  ring

lemma wLev_step {r l : ℕ} (hl2 : l + 2 < r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r l (by omega) c = wLev r (l + 1) hl2 c := by
  have hdia : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
      step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)) =
      step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
      step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))) := by
    intro i
    have h1 : c (vtx r l (by omega) i) ≠ c (vtx r (l + 1) (by omega) (i + 1)) :=
      hc _ _ (adj_up_right (by omega) i)
    have h2 : c (vtx r (l + 1) (by omega) (i + 1)) ≠ c (vtx r (l + 2) hl2 i) :=
      hc _ _ (adj_up_left hl2 i)
    have h3 : c (vtx r (l + 2) hl2 i) ≠ c (vtx r (l + 1) (by omega) (i - 1)) := by
      have ha := adj_up_right (r := r) (l := l + 1) hl2 (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h4 : c (vtx r (l + 1) (by omega) (i - 1)) ≠ c (vtx r l (by omega) i) := by
      have ha := adj_up_left (r := r) (l := l) (by omega) (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have hcyc := step_four_cycle _ _ _ _ h1 h2 h3 h4
    have ha2 := step_antisymm _ _ h2
    have ha3 := step_antisymm _ _ h3
    linarith
  have hsum :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
         step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)))) =
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
         step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))))) :=
    Finset.sum_congr rfl (fun i _ => hdia i)
  have hlhs :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
         step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)))) =
      wLev r l (by omega) c := by
    rw [Finset.sum_add_distrib]
    unfold wLev
    rw [Finset.sum_add_distrib]
    congr 1
    refine (Equiv.sum_comp (Equiv.addRight (2 : ZMod (2 * r + 1))) (fun j =>
      step (c (vtx r (l + 1) (by omega) (j - 1))) (c (vtx r l (by omega) j)))).symm.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heq : i + 2 - (1 : ZMod (2 * r + 1)) = i + 1 := by ring
    change step (c (vtx r (l + 1) (by omega) (i + 2 - 1))) (c (vtx r l (by omega) (i + 2))) = _
    rw [heq]
  have hrhs :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
         step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))))) =
      wLev r (l + 1) hl2 c := by
    unfold wLev
    refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
      step (c (vtx r (l + 1) (by omega) (j - 1))) (c (vtx r (l + 2) hl2 j)) +
      step (c (vtx r (l + 2) hl2 j)) (c (vtx r (l + 1) (by omega) (j + 1))))).symm.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heq1 : i + 1 - (1 : ZMod (2 * r + 1)) = i := by ring
    have heq2 : i + 1 + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
    change step (c (vtx r (l + 1) (by omega) (i + 1 - 1))) (c (vtx r (l + 2) hl2 (i + 1))) +
      step (c (vtx r (l + 2) hl2 (i + 1))) (c (vtx r (l + 1) (by omega) (i + 1 + 1))) = _
    rw [heq1, heq2]
  rw [← hlhs, ← hrhs]
  exact hsum

lemma wLev_const {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    ∀ l : ℕ, (hl : l + 1 < r) → wLev r l hl c = wLev r 0 (by omega) c := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ m ih =>
    intro hl
    rw [← wLev_step hl c hc, ih (by omega)]

lemma wLev_top {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r (r - 2) (by omega) c = 0 := by
  have hr1 : 1 ≤ r := by omega
  have htop_eq : r - 2 + 1 = r - 1 := by omega
  have hcyc : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
      step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
      step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))) +
      step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)) = 0 := by
    intro i
    have h1 : c (vtx r (r - 2) (by omega) i) ≠ c (vtx r (r - 1) (by omega) (i + 1)) := by
      have ha := adj_up_right (r := r) (l := r - 2) (by omega) i
      simpa [vtx, htop_eq] using hc _ _ ha
    have h2 : c (vtx r (r - 1) (by omega) (i + 1)) ≠ c (apex r) :=
      hc _ _ (adj_apex hr1 (i + 1))
    have h3 : c (apex r) ≠ c (vtx r (r - 1) (by omega) (i - 1)) :=
      (hc _ _ (adj_apex hr1 (i - 1))).symm
    have h4 : c (vtx r (r - 1) (by omega) (i - 1)) ≠ c (vtx r (r - 2) (by omega) i) := by
      have ha := adj_up_left (r := r) (l := r - 2) (by omega) (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      simpa [vtx, htop_eq] using (hc _ _ ha).symm
    exact step_four_cycle _ _ _ _ h1 h2 h3 h4
  have hsum0 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
         step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)))) +
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
         step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    linarith [hcyc i]
  have hpart1 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
         step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)))) =
      wLev r (r - 2) (by omega) c := by
    rw [Finset.sum_add_distrib]
    unfold wLev
    rw [Finset.sum_add_distrib]
    have h1eq :
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1)))) =
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 2 + 1) (by omega) (i + 1)))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [vtx, htop_eq]
    have h2eq :
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i))) =
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2 + 1) (by omega) (i + 1))) (c (vtx r (r - 2) (by omega) (i + 2)))) := by
      refine (Equiv.sum_comp (Equiv.addRight (2 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r (r - 1) (by omega) (j - 1))) (c (vtx r (r - 2) (by omega) j)))).symm.trans ?_
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have heq : i + 2 - (1 : ZMod (2 * r + 1)) = i + 1 := by ring
      change step (c (vtx r (r - 1) (by omega) (i + 2 - 1))) (c (vtx r (r - 2) (by omega) (i + 2))) = _
      rw [heq]
      simp [vtx, htop_eq]
    rw [h1eq, h2eq]
  have hpart2 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
         step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))))) = 0 := by
    rw [Finset.sum_add_distrib]
    have hs1 :
        (∑ i : ZMod (2 * r + 1), step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r))) =
        (∑ j : ZMod (2 * r + 1), step (c (vtx r (r - 1) (by omega) j)) (c (apex r))) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r (r - 1) (by omega) j)) (c (apex r)))
    have hs2 :
        (∑ i : ZMod (2 * r + 1), step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1)))) =
        (∑ j : ZMod (2 * r + 1), step (c (apex r)) (c (vtx r (r - 1) (by omega) j))) :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (apex r)) (c (vtx r (r - 1) (by omega) j)))
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    exact step_antisymm _ _ (hc _ _ (adj_apex hr1 j))
  linarith

lemma no_col_one (c : Fin (1 * (2 * 1 + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * 1 + 1) 1).Adj u v → c u ≠ c v) : False := by
  have h01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := hc _ _ (by decide)
  have h02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := hc _ _ (by decide)
  have h03 : c ⟨0, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  have h12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := hc _ _ (by decide)
  have h13 : c ⟨1, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  have h23 : c ⟨2, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  generalize c ⟨0, by omega⟩ = a at h01 h02 h03
  generalize c ⟨1, by omega⟩ = b at h01 h12 h13
  generalize c ⟨2, by omega⟩ = d at h02 h12 h23
  generalize c ⟨3, by omega⟩ = e at h03 h13 h23
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    first | exact h01 rfl | exact h02 rfl | exact h03 rfl | exact h12 rfl | exact h13 rfl | exact h23 rfl

end NonColorable

section GM73Girth

lemma gm73_triangle_free :
    ∀ a b c : Fin 22,
      (genMycielski 7 3).Adj a b → (genMycielski 7 3).Adj b c → ¬ (genMycielski 7 3).Adj a c := by
  decide

lemma gm73_adj_mod7 {u v : Fin 22} (hu : u.val < 21) (hv : v.val < 21)
    (h : (genMycielski 7 3).Adj u v) :
    ((v.val : ZMod 7) - (u.val : ZMod 7) = 1 ∨ (v.val : ZMod 7) - (u.val : ZMod 7) = -1) := by
  change genMycielskiAdj 7 3 u v at h
  unfold genMycielskiAdj at h
  have hcast : ∀ a b : ℕ, (a % 7 + 1) % 7 = b % 7 → (b : ZMod 7) - (a : ZMod 7) = 1 := by
    intro a b hab
    have h1 : ((a % 7 + 1) % 7 : ℕ) = (b % 7 : ℕ) := hab
    have hz : (((a % 7 + 1) % 7 : ℕ) : ZMod 7) = ((b % 7 : ℕ) : ZMod 7) := congrArg Nat.cast h1
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hz
    linear_combination -hz
  rcases h with ⟨_, h1 | h2 | h3⟩
  · rcases h1 with ⟨hu7, hv7, hc⟩
    rw [← Nat.mod_eq_of_lt hu7, ← Nat.mod_eq_of_lt hv7] at hc
    rcases hc with hc1 | hc2
    · left; exact hcast u.val v.val hc1
    · right; have := hcast v.val u.val hc2; linear_combination -this
  · rcases h2.2.2.2 with hc1 | hc2
    · left; exact hcast u.val v.val hc1
    · right; have := hcast v.val u.val hc2; linear_combination -this
  · rcases h3 with ⟨h21, _, _⟩ | ⟨h21, _, _⟩ <;> omega

lemma gm73_adj_apex {a u : Fin 22} (ha : a.val = 21) (h : (genMycielski 7 3).Adj a u) :
    u.val < 21 ∧ u.val / 7 = 2 := by
  change genMycielskiAdj 7 3 a u at h
  unfold genMycielskiAdj at h
  rcases h with ⟨_, h1 | h2 | h3⟩
  · omega
  · omega
  · rcases h3 with ⟨_, hu, hdiv⟩ | ⟨hu, _, _⟩
    · exact ⟨hu, by omega⟩
    · omega

lemma gm73_adj_level2 {u v : Fin 22} (hu : u.val < 21 ∧ u.val / 7 = 2)
    (h : (genMycielski 7 3).Adj u v) :
    v.val = 21 ∨ (v.val < 21 ∧ v.val / 7 = 1) := by
  change genMycielskiAdj 7 3 u v at h
  unfold genMycielskiAdj at h
  rcases h with ⟨_, h1 | h2 | h3⟩
  · omega
  · rcases h2 with ⟨_, hv, hdiv, _⟩
    right; exact ⟨hv, by omega⟩
  · rcases h3 with ⟨h21, _, _⟩ | ⟨h21, _, _⟩
    · omega
    · left; exact h21

lemma gm73_no_edge_level1_apex {c d : Fin 22}
    (hc : c.val = 21 ∨ (c.val < 21 ∧ c.val / 7 = 1))
    (hd : d.val = 21 ∨ (d.val < 21 ∧ d.val / 7 = 1)) :
    ¬ (genMycielski 7 3).Adj c d := by
  intro h
  change genMycielskiAdj 7 3 c d at h
  unfold genMycielskiAdj at h
  rcases h with ⟨_, h1 | h2 | h3⟩
  · rcases hc with hc21 | ⟨_, hc1⟩ <;> omega
  · rcases hc with hc21 | ⟨_, hc1⟩ <;> rcases hd with hd21 | ⟨_, hd1⟩ <;> omega
  · rcases h3 with ⟨hc21, hd21, hdiv⟩ | ⟨hd21, hc21, hdiv⟩
    · rcases hd with hd21' | ⟨_, hd1⟩ <;> omega
    · rcases hc with hc21' | ⟨_, hc1⟩ <;> omega

lemma gm73_no_pentagon_at_apex {a b c d e : Fin 22}
    (ha : a.val = 21)
    (hab : (genMycielski 7 3).Adj a b) (hbc : (genMycielski 7 3).Adj b c)
    (hcd : (genMycielski 7 3).Adj c d) (hde : (genMycielski 7 3).Adj d e)
    (hea : (genMycielski 7 3).Adj e a) : False := by
  have hb := gm73_adj_apex ha hab
  have he := gm73_adj_apex ha hea.symm
  have hc := gm73_adj_level2 hb hbc
  have hd := gm73_adj_level2 he hde.symm
  exact gm73_no_edge_level1_apex hc hd hcd

lemma zmod7_five_pm1_ne_zero {s0 s1 s2 s3 s4 : ZMod 7}
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) : s0 + s1 + s2 + s3 + s4 ≠ 0 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases h4 with rfl | rfl <;> decide

lemma gm73_no_pentagon :
    ∀ a b c d e : Fin 22,
      (genMycielski 7 3).Adj a b → (genMycielski 7 3).Adj b c →
      (genMycielski 7 3).Adj c d → (genMycielski 7 3).Adj d e →
      ¬ (genMycielski 7 3).Adj e a := by
  intro a b c d e hab hbc hcd hde hea
  by_cases ha : a.val = 21
  · exact gm73_no_pentagon_at_apex ha hab hbc hcd hde hea
  · by_cases hb : b.val = 21
    · exact gm73_no_pentagon_at_apex hb hbc hcd hde hea hab
    · by_cases hc : c.val = 21
      · exact gm73_no_pentagon_at_apex hc hcd hde hea hab hbc
      · by_cases hd : d.val = 21
        · exact gm73_no_pentagon_at_apex hd hde hea hab hbc hcd
        · by_cases he : e.val = 21
          · exact gm73_no_pentagon_at_apex he hea hab hbc hcd hde
          · have ha' : a.val < 21 := by omega
            have hb' : b.val < 21 := by omega
            have hc' : c.val < 21 := by omega
            have hd' : d.val < 21 := by omega
            have he' : e.val < 21 := by omega
            have hne := zmod7_five_pm1_ne_zero
              (gm73_adj_mod7 ha' hb' hab)
              (gm73_adj_mod7 hb' hc' hbc)
              (gm73_adj_mod7 hc' hd' hcd)
              (gm73_adj_mod7 hd' he' hde)
              (gm73_adj_mod7 he' ha' hea)
            apply hne
            ring

end GM73Girth

end PEqualNP.Outside.L_pcx_753

theorem PEqualNP.Outside.L_pcx_753 :
  (¬ ∃ c : Fin 22 → ZMod 3, ∀ u v, (PEqualNP.ProofComplexity.genMycielski 7 3).Adj u v → c u ≠ c v) ∧ ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 7 3)) 4 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := PEqualNP.Outside.L_pcx_753.wLev_zero (r := 3) (by omega) c hc
    have hconst := PEqualNP.Outside.L_pcx_753.wLev_const (r := 3) (by omega) c hc (3 - 2) (by omega)
    have htop := PEqualNP.Outside.L_pcx_753.wLev_top (r := 3) (by omega) c hc
    have hne := PEqualNP.Outside.L_pcx_753.wBase_ne_zero 3 (by omega) c
    omega
  · exact PEqualNP.Outside.L_pcx_753.not_refutable_of_odd_girth_ge_7
      (PEqualNP.ProofComplexity.genMycielski 7 3)
      PEqualNP.Outside.L_pcx_753.gm73_triangle_free
      PEqualNP.Outside.L_pcx_753.gm73_no_pentagon
