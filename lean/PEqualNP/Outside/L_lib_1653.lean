import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1653

open Finset

def Cov {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def Mat {p : Nat} (f : Fin p → Fin p) : Prop := ∀ i, f (f i) = i ∧ f i ≠ i

def Tr {p : Nat} (f : Fin p → Fin p) (X : Finset (Fin p)) : Prop := ∀ i, i ∈ X ↔ f i ∉ X

def Matchings (p q k : Nat) : Prop :=
  ∃ f : Fin k → Fin p → Fin p,
    (∀ j i, f j (f j i)=i ∧ f j i ≠ i) ∧
    ∀ X : Finset (Fin p), X.card=q → ∃ j, ∀ i, i ∈ X ↔ f j i ∉ X

def Joined {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, Cov G C ∧ Cov F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b

def Ideal {p n : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, Cov G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, Cov G C ∧ C.sum w+q ≤ b)

def Elig {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i

def SafeOn {p n t : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) : Prop :=
  ∀ b, Joined G s w A F b → Ideal q G s w (b+r)

def Suites (p q m d : Nat) : Prop :=
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat),
    (∀ j, Elig (G j) (s j) (w j) (fun _ => 1)) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ e ∈ G j,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, SafeOn q (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         Elig H z c (fun _ => 1) → SafeOn q H z c A F r)

/-- the base matching -/
def base (q : Nat) (i : Fin (2*q)) : Fin (2*q) :=
  if h : i.val < q then ⟨i.val + q, by omega⟩ else ⟨i.val - q, by omega⟩

lemma base_mat (q : Nat) : Mat (base q) := by
  intro i
  have hi := i.isLt
  by_cases h : i.val < q
  · have h1 : base q i = ⟨i.val + q, by omega⟩ := dif_pos h
    constructor
    · rw [h1]
      unfold base
      rw [dif_neg (by simp)]
      apply Fin.ext; simp
    · rw [h1]; intro hc
      have := congrArg Fin.val hc
      simp at this; omega
  · have h1 : base q i = ⟨i.val - q, by omega⟩ := dif_neg h
    constructor
    · rw [h1]
      unfold base
      rw [dif_pos (show i.val - q < q by omega)]
      apply Fin.ext; simp; omega
    · rw [h1]; intro hc
      have := congrArg Fin.val hc
      simp at this; omega

lemma mat_inj {p : Nat} {f : Fin p → Fin p} (hf : Mat f) : Function.Injective f := by
  intro a b h
  have := congrArg f h
  rwa [(hf a).1, (hf b).1] at this

def half {p : Nat} (f : Fin p → Fin p) : Finset (Fin p) := univ.filter (fun i => i < f i)

lemma half_flip {p : Nat} {f : Fin p → Fin p} (hf : Mat f) (i : Fin p) :
    f i ∈ half f ↔ i ∉ half f := by
  simp only [half, mem_filter, mem_univ, true_and, (hf i).1, not_lt]
  constructor
  · intro h; exact le_of_lt h
  · intro h; exact lt_of_le_of_ne h (hf i).2

lemma tr_card {q : Nat} {f : Fin (2*q) → Fin (2*q)} (hf : Mat f) {X : Finset (Fin (2*q))}
    (hX : Tr f X) : X.card = q := by
  have h : X.card = (univ \ X).card := by
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro a ha
      simp only [mem_sdiff, mem_univ, true_and]
      exact (hX a).1 ha
    · intro a _ b _ h; exact mat_inj hf h
    · intro b hb
      simp only [mem_sdiff, mem_univ, true_and] at hb
      refine ⟨f b, ?_, (hf b).1⟩
      by_contra hc
      exact hb ((hX b).2 hc)
  rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin] at h
  have := card_le_univ X
  rw [Fintype.card_fin] at this
  omega

lemma half_tr {p : Nat} {f : Fin p → Fin p} (hf : Mat f) : Tr f (half f) := by
  intro i
  rw [half_flip hf]
  exact not_not.symm

lemma half_card {q : Nat} {f : Fin (2*q) → Fin (2*q)} (hf : Mat f) : (half f).card = q :=
  tr_card hf (half_tr hf)

noncomputable def trs (q : Nat) (f : Fin (2*q) → Fin (2*q)) : Finset (Finset (Fin (2*q))) := by
  classical
  exact (univ.powersetCard q).filter (fun X => Tr f X)

lemma mem_trs {q : Nat} {f : Fin (2*q) → Fin (2*q)} {X : Finset (Fin (2*q))} :
    X ∈ trs q f ↔ X.card = q ∧ Tr f X := by
  classical
  simp [trs, mem_powersetCard]

lemma trs_card {q : Nat} {f : Fin (2*q) → Fin (2*q)} (hf : Mat f) :
    (trs q f).card = 2^q := by
  have h : (trs q f).card = (half f).powerset.card := by
    refine card_bij (fun X _ => X ∩ half f) ?_ ?_ ?_
    · intro X _
      exact mem_powerset.2 inter_subset_right
    · intro X hX Y hY h
      have hX' := (mem_trs.1 hX).2
      have hY' := (mem_trs.1 hY).2
      have key : ∀ i ∈ half f, (i ∈ X ↔ i ∈ Y) := by
        intro i hi
        have := Finset.ext_iff.1 h i
        simpa [hi] using this
      ext i
      by_cases hi : i ∈ half f
      · exact key i hi
      · have hfi := (half_flip hf i).2 hi
        rw [hX' i, hY' i, key _ hfi]
    · intro A hA
      rw [mem_powerset] at hA
      let X := A ∪ (half f \ A).image f
      have htr : Tr f X := by
        have m1 : ∀ i ∈ half f, (i ∈ X ↔ i ∈ A) := by
          intro i hi
          simp only [X, mem_union, mem_image, mem_sdiff]
          constructor
          · rintro (h | ⟨a, ⟨ha, _⟩, rfl⟩)
            · exact h
            · exact absurd ha ((half_flip hf a).1 hi)
          · exact Or.inl
        have m2 : ∀ i ∈ half f, (f i ∈ X ↔ i ∉ A) := by
          intro i hi
          simp only [X, mem_union, mem_image, mem_sdiff]
          constructor
          · rintro (h | ⟨a, ⟨_, ha⟩, hai⟩)
            · exact absurd hi ((half_flip hf i).1 (hA h))
            · rw [mat_inj hf hai] at ha; exact ha
          · intro h
            exact Or.inr ⟨i, ⟨hi, h⟩, rfl⟩
        intro i
        by_cases hi : i ∈ half f
        · rw [m1 i hi, m2 i hi, not_not]
        · have hfi := (half_flip hf i).2 hi
          have a := m1 _ hfi
          have b := m2 _ hfi
          rw [(hf i).1] at b
          rw [a, b]
      refine ⟨X, mem_trs.2 ⟨tr_card hf htr, htr⟩, ?_⟩
      ext i
      simp only [mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [X, mem_union, mem_image, mem_sdiff] at h1
        rcases h1 with h1 | ⟨a, ⟨ha, _⟩, rfl⟩
        · exact h1
        · exact absurd ha ((half_flip hf a).1 h2)
      · intro h
        exact ⟨mem_union_left _ h, hA h⟩
  rw [h, card_powerset, half_card hf]

/-- two matchings have a common transversal -/
lemma common_tr {p : Nat} {f g : Fin p → Fin p} (hf : Mat f) (hg : Mat g) :
    ∃ X : Finset (Fin p), Tr f X ∧ Tr g X := by
  classical
  let F : Equiv.Perm (Fin p) := ⟨f, f, fun i => (hf i).1, fun i => (hf i).1⟩
  let G : Equiv.Perm (Fin p) := ⟨g, g, fun i => (hg i).1, fun i => (hg i).1⟩
  let σ : Equiv.Perm (Fin p) := G * F
  have hF : ∀ i, F i = f i := fun _ => rfl
  have hσ : ∀ i, σ i = g (f i) := fun _ => rfl
  have hFF : F * F = 1 := by
    ext i; simp [hF, (hf i).1]
  have hGG : G * G = 1 := by
    apply Equiv.ext; intro i
    show g (g i) = i
    exact (hg i).1
  have hFinv : F⁻¹ = F := inv_eq_of_mul_eq_one_right hFF
  have hGinv : G⁻¹ = G := inv_eq_of_mul_eq_one_right hGG
  have hconj : F * σ * F⁻¹ = σ⁻¹ := by
    have : σ⁻¹ = F * G := by simp only [σ, mul_inv_rev, hFinv, hGinv]
    rw [this, hFinv]
    simp only [σ, mul_assoc, hFF, mul_one]
  have hz : ∀ (k : ℤ) i, f ((σ^k) i) = (σ^(-k)) (f i) := by
    intro k i
    have h1 : F * σ^k * F⁻¹ = σ^(-k) := by
      rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
    have h2 : F * σ^k = σ^(-k) * F := by
      rw [← h1, inv_mul_cancel_right]
    have := congrArg (fun e : Equiv.Perm (Fin p) => e i) h2
    simpa [Equiv.Perm.mul_apply, hF] using this
  have hadd : ∀ (a b : ℤ) i, (σ^a) ((σ^b) i) = (σ^(a+b)) i := by
    intro a b i
    rw [zpow_add, Equiv.Perm.mul_apply]
  have hno : ∀ i, ¬ σ.SameCycle i (f i) := by
    rintro i ⟨n, hn⟩
    rcases Int.even_or_odd' n with ⟨m, hm | hm⟩
    · apply (hf ((σ^m) i)).2
      rw [hz, ← hn, hadd]
      congr 2; omega
    · apply (hg (f ((σ^m) i))).2
      rw [← hσ]
      have e1 : f ((σ^m) i) = (σ^(m+1)) i := by
        rw [hz, ← hn, hadd]
        congr 2; omega
      have e2 : σ ((σ^m) i) = (σ^(m+1)) i := by
        have := hadd 1 m i
        rw [zpow_one] at this
        rw [this, add_comm]
      rw [e1, ← e2]
  let cls : Fin p → Finset (Fin p) := fun i => univ.filter (fun j => σ.SameCycle i j)
  have hne : ∀ i, (cls i).Nonempty := fun i => ⟨i, by simp [cls, Equiv.Perm.SameCycle.refl]⟩
  let rep : Fin p → Fin p := fun i => (cls i).min' (hne i)
  have hrep : ∀ a b, σ.SameCycle a b → rep a = rep b := by
    intro a b h
    have : cls a = cls b := by
      ext j
      simp only [cls, mem_filter, mem_univ, true_and]
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    simp only [rep, this]
  have hrm : ∀ i, σ.SameCycle i (rep i) := by
    intro i
    have := (cls i).min'_mem (hne i)
    simpa [cls, rep] using this
  have hrne : ∀ i, rep i ≠ rep (f i) := by
    intro i h
    apply hno i
    exact (hrm i).trans (h ▸ (hrm (f i)).symm)
  refine ⟨univ.filter (fun i => rep i < rep (f i)), ?_, ?_⟩
  · intro i
    simp only [mem_filter, mem_univ, true_and, (hf i).1, not_lt]
    exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (hrne i)⟩
  · intro i
    have h1 : rep (g i) = rep (f i) := by
      have : σ (f i) = g i := by rw [hσ, (hf i).1]
      have hc : σ.SameCycle (f i) (g i) := ⟨1, by rw [zpow_one, this]⟩
      exact (hrep _ _ hc).symm
    have h2 : rep (f (g i)) = rep i := by
      have : σ (f (g i)) = i := by rw [hσ, (hf (g i)).1, (hg i).1]
      have hc : σ.SameCycle (f (g i)) i := ⟨1, by rw [zpow_one, this]⟩
      exact hrep _ _ hc
    simp only [mem_filter, mem_univ, true_and, h1, h2, not_lt]
    exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (hrne i)⟩

lemma counting {q k : Nat} (hq : 0 < q) (h : Matchings (2*q) q k) :
    Nat.choose (2*q) q ≤ k*2^q ∧ Nat.choose (2*q) q ≤ 2+k*(2^q-2) := by
  classical
  obtain ⟨f, hf, hc⟩ := h
  have hall : (univ : Finset (Fin (2*q))).powersetCard q = univ.biUnion (fun j => trs q (f j)) := by
    ext X
    simp only [mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_univ, mem_trs]
    constructor
    · intro hX
      obtain ⟨j, hj⟩ := hc X hX
      exact ⟨j, hX, hj⟩
    · rintro ⟨_, hX, _⟩
      exact hX
  have hcard : ((univ : Finset (Fin (2*q))).powersetCard q).card = Nat.choose (2*q) q := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hm : ∀ j, Mat (f j) := fun j => hf j
  constructor
  · rw [← hcard, hall]
    refine le_trans card_biUnion_le ?_
    rw [sum_congr rfl (fun j _ => trs_card (hm j))]
    simp
  · cases k with
    | zero =>
      have : (univ : Finset (Fin (2*q))).powersetCard q = ∅ := by
        rw [hall]; simp
      rw [← hcard, this]; simp
    | succ k =>
      have h2 : 2 ≤ 2^q := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^q := Nat.pow_le_pow_right (by omega) hq
      have hsub : univ.biUnion (fun j => trs q (f j)) ⊆
          trs q (f 0) ∪ univ.biUnion (fun j : Fin k => trs q (f j.succ) \ trs q (f 0)) := by
        intro X hX
        simp only [mem_biUnion, mem_univ, true_and] at hX
        obtain ⟨j, hj⟩ := hX
        by_cases h0 : X ∈ trs q (f 0)
        · exact mem_union_left _ h0
        · apply mem_union_right
          simp only [mem_biUnion, mem_univ, true_and, mem_sdiff]
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · exact absurd hj h0
          · exact ⟨i, hj, h0⟩
      have hd : ∀ j : Fin k, (trs q (f j.succ) \ trs q (f 0)).card ≤ 2^q - 2 := by
        intro j
        have hinter : 2 ≤ (trs q (f 0) ∩ trs q (f j.succ)).card := by
          obtain ⟨X, h1, h3⟩ := common_tr (hm 0) (hm j.succ)
          have c1 : Tr (f 0) (univ \ X) := by
            intro i
            simp only [mem_sdiff, mem_univ, true_and, not_not]
            rw [h1 i, not_not]
          have c2 : Tr (f j.succ) (univ \ X) := by
            intro i
            simp only [mem_sdiff, mem_univ, true_and, not_not]
            rw [h3 i, not_not]
          have hne : X ≠ univ \ X := by
            intro he
            have i0 : Fin (2*q) := ⟨0, by omega⟩
            have := Finset.ext_iff.1 he i0
            simp only [mem_sdiff, mem_univ, true_and] at this
            exact iff_not_self this
          have : ({X, univ \ X} : Finset _) ⊆ trs q (f 0) ∩ trs q (f j.succ) := by
            intro Y hY
            simp only [mem_insert, mem_singleton] at hY
            rw [mem_inter, mem_trs, mem_trs]
            rcases hY with rfl | rfl
            · exact ⟨⟨tr_card (hm 0) h1, h1⟩, ⟨tr_card (hm 0) h1, h3⟩⟩
            · exact ⟨⟨tr_card (hm 0) c1, c1⟩, ⟨tr_card (hm 0) c1, c2⟩⟩
          have := card_le_card this
          rwa [card_pair hne] at this
        have := card_sdiff_add_card_inter (trs q (f j.succ)) (trs q (f 0))
        rw [trs_card (hm j.succ), inter_comm] at this
        omega
      have htot : Nat.choose (2*q) q ≤ 2^q + k*(2^q-2) := by
        rw [← hcard, hall]
        refine le_trans (card_le_card hsub) (le_trans (card_union_le _ _) ?_)
        rw [trs_card (hm 0)]
        apply Nat.add_le_add_left
        refine le_trans card_biUnion_le ?_
        refine le_trans (sum_le_sum (fun j _ => hd j)) ?_
        simp
      have : (k+1)*(2^q-2) = k*(2^q-2) + (2^q-2) := by ring
      omega

/-- one greedy step by averaging over permutations -/
lemma average {q : Nat} (U : Finset (Finset (Fin (2*q)))) (hU : ∀ X ∈ U, X.card = q) :
    ∃ g : Fin (2*q) → Fin (2*q), Mat g ∧
      U.card * 2^q ≤ (U ∩ trs q g).card * Nat.choose (2*q) q := by
  classical
  let f := base q
  have hf : Mat f := base_mat q
  let g : Equiv.Perm (Fin (2*q)) → Fin (2*q) → Fin (2*q) := fun σ i => σ (f (σ.symm i))
  have hg : ∀ σ, Mat (g σ) := by
    intro σ i
    constructor
    · simp [g, (hf _).1]
    · intro h
      apply (hf (σ.symm i)).2
      apply σ.injective
      rw [Equiv.apply_symm_apply]; exact h
  let N : Finset (Fin (2*q)) → Nat := fun X => (univ.filter (fun σ => X ∈ trs q (g σ))).card
  have hsum : ∀ V : Finset (Finset (Fin (2*q))),
      ∑ X ∈ V, N X = ∑ σ : Equiv.Perm (Fin (2*q)), (V ∩ trs q (g σ)).card := by
    intro V
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := V) (t := (univ : Finset (Equiv.Perm (Fin (2*q)))))
      (fun X σ => X ∈ trs q (g σ))
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] at this
    exact this
  have hle : ∀ X Y : Finset (Fin (2*q)), X.card = q → Y.card = q → N X ≤ N Y := by
    intro X Y hX hY
    have e : {x // x ∈ X} ≃ {x // x ∈ Y} := Finset.equivOfCardEq (by rw [hX, hY])
    let τ : Equiv.Perm (Fin (2*q)) := e.extendSubtype
    have hτ : ∀ a, a ∈ X ↔ τ a ∈ Y := by
      intro a
      constructor
      · intro h; exact e.extendSubtype_mem a h
      · intro h
        by_contra hc
        exact e.extendSubtype_not_mem a hc h
    refine card_le_card_of_injOn (fun σ => σ.trans τ) ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
      rw [mem_trs] at hσ ⊢
      refine ⟨hY, fun i => ?_⟩
      have key := hσ.2 (τ.symm i)
      rw [hτ, hτ, Equiv.apply_symm_apply] at key
      exact key
    · intro a _ b _ h
      apply Equiv.ext
      intro x
      have := congrArg (fun e : Equiv.Perm (Fin (2*q)) => e x) h
      exact τ.injective this
  let all : Finset (Finset (Fin (2*q))) := univ.powersetCard q
  have hall : all.card = Nat.choose (2*q) q := by
    simp only [all]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hmemall : ∀ X, X ∈ all ↔ X.card = q := by
    intro X; simp [all, mem_powersetCard]
  have hNC : ∀ X, X.card = q → N X * Nat.choose (2*q) q
      = Fintype.card (Equiv.Perm (Fin (2*q))) * 2^q := by
    intro X hX
    have h1 : ∑ Y ∈ all, N Y = Nat.choose (2*q) q * N X := by
      rw [sum_congr rfl (g := fun _ => N X), sum_const, hall, smul_eq_mul]
      intro Y hY
      have hY' := (hmemall Y).1 hY
      exact le_antisymm (hle Y X hY' hX) (hle X Y hX hY')
    rw [mul_comm, ← h1, hsum]
    have h2 : ∀ σ : Equiv.Perm (Fin (2*q)), (all ∩ trs q (g σ)).card = 2^q := by
      intro σ
      have : all ∩ trs q (g σ) = trs q (g σ) := by
        apply inter_eq_right.2
        intro Y hY
        exact (hmemall Y).2 (mem_trs.1 hY).1
      rw [this, trs_card (hg σ)]
    rw [sum_congr rfl (fun σ _ => h2 σ), sum_const, card_univ, smul_eq_mul]
  have key : ∃ σ : Equiv.Perm (Fin (2*q)),
      U.card * 2^q ≤ (U ∩ trs q (g σ)).card * Nat.choose (2*q) q := by
    have : ∑ _σ : Equiv.Perm (Fin (2*q)), U.card * 2^q
        ≤ ∑ σ : Equiv.Perm (Fin (2*q)), (U ∩ trs q (g σ)).card * Nat.choose (2*q) q := by
      apply le_of_eq
      calc ∑ _σ : Equiv.Perm (Fin (2*q)), U.card * 2^q
          = ∑ X ∈ U, N X * Nat.choose (2*q) q := by
            rw [sum_congr rfl (fun X hX => hNC X (hU X hX)), sum_const, sum_const, card_univ,
              smul_eq_mul, smul_eq_mul]
            ring
        _ = ∑ σ : Equiv.Perm (Fin (2*q)), (U ∩ trs q (g σ)).card * Nat.choose (2*q) q := by
            rw [← sum_mul, hsum, sum_mul]
    obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty this
    exact ⟨σ, hσ⟩
  obtain ⟨σ, hσ⟩ := key
  exact ⟨g σ, hg σ, hσ⟩

lemma greedy (q : Nat) :
    Matchings (2*q) q ((2*q+1)*((Nat.choose (2*q) q + 2^q-1)/2^q)) := by
  classical
  set C := Nat.choose (2*q) q with hC
  set n := (C + 2^q-1)/2^q with hn
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  have h2pos : 0 < 2^q := Nat.pow_pos (by omega)
  have hnC : C ≤ n * 2^q := by
    have h1 := Nat.div_add_mod (C + 2^q-1) (2^q)
    have h2 := Nat.mod_lt (C + 2^q-1) h2pos
    rw [← hn, mul_comm] at h1
    omega
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hnC; omega
    · exact h
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnpos
  have hx0 : (0:ℝ) ≤ 1 - 1/(n:ℝ) := by
    have : 1/(n:ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hnR
    linarith
  let all : Finset (Finset (Fin (2*q))) := univ.powersetCard q
  have hall : all.card = C := by
    simp only [all]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have step : ∀ k, ∃ f : Fin k → Fin (2*q) → Fin (2*q), (∀ j, Mat (f j)) ∧
      ((all.filter (fun X => ∀ j, ¬ Tr (f j) X)).card : ℝ) ≤ C * (1 - 1/(n:ℝ))^k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
      rw [pow_zero, mul_one, ← hall]
      exact_mod_cast card_filter_le _ _
    | succ k ih =>
      obtain ⟨f, hf, hb⟩ := ih
      set U := all.filter (fun X => ∀ j, ¬ Tr (f j) X) with hUdef
      have hU : ∀ X ∈ U, X.card = q := by
        intro X hX
        have := (mem_filter.1 hX).1
        exact (mem_powersetCard.1 this).2
      obtain ⟨g, hg, hav⟩ := average U hU
      refine ⟨Fin.cons g f, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hg
        · simpa using hf i
      · have hsub : all.filter (fun X => ∀ j : Fin (k+1), ¬ Tr ((Fin.cons g f : Fin (k+1) → _) j) X)
            ⊆ U \ trs q g := by
          intro X hX
          rw [mem_filter] at hX
          rw [mem_sdiff, hUdef, mem_filter]
          refine ⟨⟨hX.1, fun j => by simpa using hX.2 j.succ⟩, fun h => ?_⟩
          exact hX.2 0 (by simpa using (mem_trs.1 h).2)
        have h1 := card_le_card hsub
        have h2 := card_sdiff_add_card_inter U (trs q g)
        have h3 : U.card ≤ (U ∩ trs q g).card * n := by
          have a : U.card * 2^q ≤ ((U ∩ trs q g).card * n) * 2^q := by
            refine le_trans hav ?_
            rw [← hC, mul_assoc]
            exact Nat.mul_le_mul_left _ hnC
          exact Nat.le_of_mul_le_mul_right a h2pos
        have h3R : (U.card : ℝ) / n ≤ ((U ∩ trs q g).card : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          exact_mod_cast h3
        have h4 : ((all.filter (fun X => ∀ j : Fin (k+1),
              ¬ Tr ((Fin.cons g f : Fin (k+1) → _) j) X)).card : ℝ)
            ≤ (U.card : ℝ) * (1 - 1/(n:ℝ)) := by
          have : (all.filter (fun X => ∀ j : Fin (k+1),
              ¬ Tr ((Fin.cons g f : Fin (k+1) → _) j) X)).card + (U ∩ trs q g).card ≤ U.card := by
            omega
          have this' : ((all.filter (fun X => ∀ j : Fin (k+1),
              ¬ Tr ((Fin.cons g f : Fin (k+1) → _) j) X)).card : ℝ)
              + ((U ∩ trs q g).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast this
          have e : (U.card : ℝ) * (1 - 1/(n:ℝ)) = U.card - U.card / n := by ring
          rw [e]; linarith
        refine le_trans h4 ?_
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb hx0
  obtain ⟨f, hf, hb⟩ := step ((2*q+1)*n)
  have hhalf : (1 - 1/(n:ℝ))^n ≤ 1/2 := by
    have h1 := Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1) hnR
    refine le_trans h1 ?_
    rw [Real.exp_neg, one_div]
    have h2 : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    exact inv_anti₀ (by norm_num) h2
  have hlt : (C:ℝ) * (1 - 1/(n:ℝ))^((2*q+1)*n) < 1 := by
    have h1 : (1 - 1/(n:ℝ))^((2*q+1)*n) ≤ (1/2)^(2*q+1) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hx0 _) hhalf _
    have h2 : (C:ℝ) ≤ 2^(2*q) := by
      have : C ≤ 2^(2*q) := Nat.choose_le_two_pow _ _
      exact_mod_cast this
    have h3 : (C:ℝ) * (1 - 1/(n:ℝ))^((2*q+1)*n) ≤ 2^(2*q) * (1/2)^(2*q+1) :=
      mul_le_mul h2 h1 (pow_nonneg hx0 _) (pow_nonneg (by norm_num) _)
    have h4 : (2:ℝ)^(2*q) * (1/2)^(2*q+1) = 1/2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    linarith
  have hempty : (all.filter (fun X => ∀ j, ¬ Tr (f j) X)).card = 0 := by
    have := lt_of_le_of_lt hb hlt
    have : (all.filter (fun X => ∀ j, ¬ Tr (f j) X)).card < 1 := by exact_mod_cast this
    omega
  refine ⟨f, fun j i => hf j i, fun X hX => ?_⟩
  by_contra hc
  rw [card_eq_zero] at hempty
  have : X ∈ all.filter (fun X => ∀ j, ¬ Tr (f j) X) := by
    rw [mem_filter]
    exact ⟨mem_powersetCard.2 ⟨subset_univ _, hX⟩, fun j h => hc ⟨j, h⟩⟩
  rw [hempty] at this
  exact (notMem_empty _) this

def edges {p : Nat} (f : Fin p → Fin p) : Finset (Fin p × Fin p) :=
  univ.filter (fun e => e.1 < e.2 ∧ e.2 = f e.1)

lemma mem_edges {p : Nat} {f : Fin p → Fin p} {e : Fin p × Fin p} :
    e ∈ edges f ↔ e.1 < e.2 ∧ e.2 = f e.1 := by
  simp [edges]

lemma cov_edges {p : Nat} {f : Fin p → Fin p} (hf : Mat f) {C : Finset (Fin p)}
    (hC : Cov (edges f) C) (i : Fin p) : i ∈ C ∨ f i ∈ C := by
  rcases lt_or_gt_of_ne (hf i).2 with h | h
  · have := hC (f i, i) (mem_edges.2 ⟨h, (hf i).1.symm⟩)
    exact this.symm
  · exact hC (i, f i) (mem_edges.2 ⟨h, rfl⟩)

lemma cov_edges_tr {p : Nat} {f : Fin p → Fin p} {X : Finset (Fin p)}
    (hX : Tr f X) : Cov (edges f) X := by
  intro e he
  rw [mem_edges] at he
  by_cases h : e.1 ∈ X
  · exact Or.inl h
  · right
    rw [he.2]
    by_contra hc
    exact h ((hX e.1).2 hc)

lemma cov_card {q : Nat} {f : Fin (2*q) → Fin (2*q)} (hf : Mat f) {C : Finset (Fin (2*q))}
    (hC : Cov (edges f) C) : q ≤ C.card := by
  have h : (univ : Finset (Fin (2*q))) ⊆ C ∪ C.image f := by
    intro i _
    rcases cov_edges hf hC i with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.2 ⟨f i, h, (hf i).1⟩)
  have h1 := card_le_card h
  have h2 := card_union_le C (C.image f)
  have h3 := card_image_le (s := C) (f := f)
  rw [card_univ, Fintype.card_fin] at h1
  omega

lemma sum_one {α : Type} (C : Finset α) : C.sum (fun _ => 1) = C.card := by
  simp

lemma suites_of_matchings {q k : Nat} (h : Matchings (2*q) q k) : Suites (2*q) q k 0 := by
  classical
  obtain ⟨f, hf, hc⟩ := h
  have hm : ∀ j, Mat (f j) := fun j => hf j
  refine ⟨fun _ => 2*q, fun j => edges (f j), fun _ => id, fun _ _ => 1, ?_, ?_, ?_⟩
  · intro j
    exact ⟨fun e he => (mem_edges.1 he).1, Function.injective_id, fun _ => rfl⟩
  · intro j
    refine ⟨∅, half (f j), by simp, fun e he _ _ => ?_⟩
    rw [(mem_edges.1 he).2, half_flip (hm j), not_not]
  · intro t A F _ r
    constructor
    swap
    · intro hu j
      exact hu _ _ _ _ ⟨fun e he => (mem_edges.1 he).1, Function.injective_id, fun _ => rfl⟩
    · intro hs h H z c hel b hj
      obtain ⟨C, I, hC, hI, hA, hb⟩ := hj
      by_contra hid
      let U : Finset (Fin (2*q)) := univ.filter (fun i => z i ∉ C)
      have h1 : q + C.sum c > b + r := by
        by_contra hcon
        exact hid (Or.inr ⟨C, hC, by omega⟩)
      have h2 : C.sum c + U.card > b + r := by
        by_contra hcon
        apply hid
        refine Or.inl ⟨C ∪ U.image z, ?_, ?_, ?_⟩
        · intro e he
          rcases hC e he with h | h
          · exact Or.inl (mem_union_left _ h)
          · exact Or.inr (mem_union_left _ h)
        · intro i
          by_cases hi : z i ∈ C
          · exact mem_union_left _ hi
          · exact mem_union_right _ (mem_image.2 ⟨i, by simp [U, hi], rfl⟩)
        · have hd : Disjoint C (U.image z) := by
            rw [disjoint_left]
            intro a ha ha'
            obtain ⟨i, hi, rfl⟩ := mem_image.1 ha'
            simp only [U, mem_filter, mem_univ, true_and] at hi
            exact hi ha
          rw [sum_union hd, sum_image (fun a _ b _ e => hel.2.1 e)]
          rw [sum_congr rfl (fun i _ => hel.2.2 i), sum_one]
          exact le_of_not_gt hcon
      have hIq : I.card + r < q := by omega
      have hIU : I.card + r < U.card := by omega
      have hY : ∃ Y : Finset (Fin (2*q)), Y.card = q ∧ (Y ∩ U).card = min q U.card := by
        rcases le_total q U.card with hh | hh
        · obtain ⟨Y, hYU, hYc⟩ := exists_subset_card_eq hh
          refine ⟨Y, hYc, ?_⟩
          rw [inter_eq_left.2 hYU, hYc, min_eq_left hh]
        · obtain ⟨Y, hYU, _, hYc⟩ := exists_subsuperset_card_eq (subset_univ U) hh
            (by rw [card_univ, Fintype.card_fin]; omega)
          refine ⟨Y, hYc, ?_⟩
          rw [inter_eq_right.2 hYU, min_eq_right hh]
      obtain ⟨Y, hYc, hYU⟩ := hY
      have hXc : (univ \ Y).card = q := by
        rw [card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := hc _ hXc
      have hXtr : Tr (f j) (univ \ Y) := hj
      let Cj : Finset (Fin (2*q)) := univ \ (Y ∩ U)
      have hXC : univ \ Y ⊆ Cj := sdiff_subset_sdiff (subset_refl _) inter_subset_left
      have hCj : Cov (edges (f j)) Cj := by
        intro e he
        rcases cov_edges_tr hXtr e he with h | h
        · exact Or.inl (hXC h)
        · exact Or.inr (hXC h)
      have hCjc : Cj.card = 2*q - min q U.card := by
        simp only [Cj]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hYU]
      have hjoin : Joined (edges (f j)) id (fun _ => 1) A F (Cj.card + I.card) := by
        refine ⟨Cj, I, hCj, hI, ?_, by rw [sum_one]⟩
        intro e he
        rcases hA e he with h | h
        · left
          simp only [Cj, id, mem_sdiff, mem_univ, true_and, mem_inter, not_and]
          intro _ hU
          simp only [U, mem_filter, mem_univ, true_and] at hU
          exact hU h
        · exact Or.inr h
      rcases hs j _ hjoin with ⟨D, _, hall, hD⟩ | ⟨D, hD, hDw⟩
      · have : D = univ := eq_univ_iff_forall.2 hall
        rw [sum_one, this, card_univ, Fintype.card_fin] at hD
        change 2*q ≤ _ at hD
        omega
      · have := cov_card (hm j) hD
        rw [sum_one] at hDw
        omega

/-- pairing elements with equally sized dual fibres -/
lemma pairing {α κ : Type} [DecidableEq α] [DecidableEq κ] (key : α → κ) (τ : κ → κ)
    (hτ : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x) (V : Finset α)
    (hV : ∀ x, (V.filter (fun i => key i = x)).card = (V.filter (fun i => key i = τ x)).card) :
    ∃ f : α → α, ∀ i ∈ V, f i ∈ V ∧ f (f i) = i ∧ key (f i) = τ (key i) := by
  induction V using Finset.strongInduction with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨id, by simp⟩
    have : (V.filter (fun i => key i = τ (key a))).Nonempty := by
      rw [← card_pos, ← hV, card_pos]
      exact ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
    obtain ⟨b, hb⟩ := this
    rw [mem_filter] at hb
    obtain ⟨hbV, hbk⟩ := hb
    have hab : b ≠ a := by
      intro h; rw [h] at hbk; exact hne _ hbk.symm
    let W := (V.erase a).erase b
    have hmemW : ∀ i, i ∈ W ↔ i ≠ b ∧ i ≠ a ∧ i ∈ V := by
      intro i; simp [W, mem_erase]
    have hWV : W ⊂ V := by
      refine ssubset_iff_of_subset (fun i hi => ((hmemW i).1 hi).2.2) |>.2 ⟨a, ha, ?_⟩
      rw [hmemW]; simp
    have hcount : ∀ x, (W.filter (fun i => key i = x)).card
        + ((if key a = x then 1 else 0) + (if key b = x then 1 else 0))
        = (V.filter (fun i => key i = x)).card := by
      intro x
      have hVW : V = insert a (insert b W) := by
        ext i
        simp only [mem_insert, hmemW]
        constructor
        · intro hi
          by_cases h1 : i = a
          · exact Or.inl h1
          by_cases h2 : i = b
          · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr ⟨h2, h1, hi⟩)
        · rintro (rfl | rfl | h)
          · exact ha
          · exact hbV
          · exact h.2.2
      have hbW : b ∉ W := by rw [hmemW]; simp
      have haW : a ∉ insert b W := by
        rw [mem_insert, hmemW]
        rintro (h | h)
        · exact hab h.symm
        · exact h.2.1 rfl
      conv_rhs => rw [hVW]
      rw [card_filter, card_filter, sum_insert haW, sum_insert hbW]
      omega
    have hW : ∀ x, (W.filter (fun i => key i = x)).card
        = (W.filter (fun i => key i = τ x)).card := by
      intro x
      have h1 := hcount x
      have h2 := hcount (τ x)
      have h3 := hV x
      have e1 : (key a = τ x) = (key b = x) := by
        apply propext
        rw [hbk]
        constructor
        · intro h; rw [h, hτ]
        · intro h; rw [← h, hτ]
      have e2 : (key b = τ x) = (key a = x) := by
        apply propext
        rw [hbk]
        constructor
        · intro h
          have := congrArg τ h
          rwa [hτ, hτ] at this
        · intro h; rw [h]
      simp only [e1, e2] at h2
      omega
    obtain ⟨f, hf⟩ := ih W hWV hW
    refine ⟨fun i => if i = a then b else if i = b then a else f i, fun i hi => ?_⟩
    by_cases h1 : i = a
    · subst h1
      simp only [if_true, if_neg hab]
      exact ⟨hbV, trivial, hbk⟩
    by_cases h2 : i = b
    · subst h2
      simp only [if_neg h1, if_true]
      exact ⟨ha, trivial, by rw [hbk, hτ]⟩
    have hiW : i ∈ W := (hmemW i).2 ⟨h2, h1, hi⟩
    obtain ⟨k1, k2, k3⟩ := hf i hiW
    have k1' := (hmemW _).1 k1
    simp only [if_neg h1, if_neg h2, if_neg k1'.2.1, if_neg k1'.1]
    exact ⟨k1'.2.2, k2, k3⟩

/-- ring of oriented rows with a constant port count has one matching -/
lemma ring_matching {q : Nat} (side : Fin (2*q) → Prop) (R : Finset (Finset (Fin (2*q))))
    (hi : ∀ a ∈ R, ∀ b ∈ R, a ∩ b ∈ R) (hu : ∀ a ∈ R, ∀ b ∈ R, a ∪ b ∈ R)
    (Q : Finset (Fin (2*q)) → Finset (Fin (2*q)))
    (hQ : ∀ b i, i ∈ Q b ↔ (i ∈ b ↔ side i))
    (hc : ∀ b ∈ R, (Q b).card = q) :
    ∃ f : Fin (2*q) → Fin (2*q), Mat f ∧ ∀ b ∈ R, Tr f (Q b) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · exact ⟨base q, base_mat q, by simp⟩
  let σ : Fin (2*q) → ℤ := fun i => if side i then 1 else -1
  have hbal : ∀ b : Finset (Fin (2*q)), ((Q b).card : ℤ)
      = ∑ i ∈ b, σ i + ((univ.filter (fun i => ¬ side i)).card : ℤ) := by
    intro b
    have e1 : ((Q b).card : ℤ) = ∑ i, (if i ∈ Q b then (1:ℤ) else 0) := by
      rw [sum_boole]; congr 2; ext i; simp
    have e2 : ∑ i ∈ b, σ i = ∑ i, (if i ∈ b then σ i else 0) := by
      rw [sum_ite_mem, univ_inter]
    have e3 : ((univ.filter (fun i => ¬ side i)).card : ℤ)
        = ∑ i, (if ¬ side i then (1:ℤ) else 0) := by
      rw [sum_boole]
    rw [e1, e2, e3, ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases h1 : i ∈ b <;> by_cases h2 : side i <;> simp [hQ, σ, h1, h2]
  have hsum : ∀ a ∈ R, ∀ b ∈ R, ∑ i ∈ a, σ i = ∑ i ∈ b, σ i := by
    intro a ha b hb
    have h1 := hbal a
    have h2 := hbal b
    rw [hc a ha] at h1
    rw [hc b hb] at h2
    omega
  let col : Fin (2*q) → Finset (Finset (Fin (2*q))) := fun i => R.filter (fun b => i ∈ b)
  have hcol : ∀ i j, col i = col j → ∀ b ∈ R, (i ∈ b ↔ j ∈ b) := by
    intro i j h b hb
    have := Finset.ext_iff.1 h b
    simpa [col, hb] using this
  let const : Fin (2*q) → Prop := fun i => ∀ b ∈ R, (i ∈ b ↔ i ∈ b0)
  have hconstcol : ∀ i j, col i = col j → (const i ↔ const j) := by
    intro i j h
    constructor
    · intro hh b hb
      rw [← hcol i j h b hb, ← hcol i j h b0 hb0]; exact hh b hb
    · intro hh b hb
      rw [hcol i j h b hb, hcol i j h b0 hb0]; exact hh b hb
  have hclass : ∀ i, ¬ const i →
      ((univ.filter (fun j => col j = col i)).filter (fun j => side j)).card
      = ((univ.filter (fun j => col j = col i)).filter (fun j => ¬ side j)).card := by
    intro i hnc
    have hex1 : (R.filter (fun b => i ∈ b)).Nonempty := by
      by_contra hcon
      apply hnc
      intro b hb
      have : ∀ b ∈ R, i ∉ b := by
        intro b hb h
        exact hcon ⟨b, mem_filter.2 ⟨hb, h⟩⟩
      simp [this b hb, this b0 hb0]
    have hex0 : ∃ b ∈ R, i ∉ b := by
      by_contra hcon
      apply hnc
      intro b hb
      have : ∀ b ∈ R, i ∈ b := by
        intro b hb
        by_contra h
        exact hcon ⟨b, hb, h⟩
      simp [this b hb, this b0 hb0]
    let m := (R.filter (fun b => i ∈ b)).inf' hex1 id
    have hm : m ∈ R ∧ i ∈ m := by
      refine inf'_induction (p := fun x => x ∈ R ∧ i ∈ x) hex1 id ?_ ?_
      · intro a ha b hb
        exact ⟨hi a ha.1 b hb.1, mem_inter.2 ⟨ha.2, hb.2⟩⟩
      · intro b hb
        exact mem_filter.1 hb
    have hmle : ∀ b ∈ R, i ∈ b → m ⊆ b := by
      intro b hb h
      exact inf'_le (f := id) (mem_filter.2 ⟨hb, h⟩)
    have hex2 : (R.filter (fun b => b ⊆ m ∧ i ∉ b)).Nonempty := by
      obtain ⟨b, hb, h⟩ := hex0
      refine ⟨b ∩ m, mem_filter.2 ⟨hi b hb m hm.1, inter_subset_right, ?_⟩⟩
      intro hc'
      exact h (mem_inter.1 hc').1
    let m' := (R.filter (fun b => b ⊆ m ∧ i ∉ b)).sup' hex2 id
    have hm' : m' ∈ R ∧ m' ⊆ m ∧ i ∉ m' := by
      refine sup'_induction (p := fun x => x ∈ R ∧ x ⊆ m ∧ i ∉ x) hex2 id ?_ ?_
      · intro a ha b hb
        refine ⟨hu a ha.1 b hb.1, union_subset ha.2.1 hb.2.1, ?_⟩
        intro h
        rcases mem_union.1 h with h | h
        · exact ha.2.2 h
        · exact hb.2.2 h
      · intro b hb
        exact mem_filter.1 hb
    have hm'ge : ∀ b ∈ R, b ⊆ m → i ∉ b → b ⊆ m' := by
      intro b hb h1 h2
      exact le_sup' (f := id) (mem_filter.2 ⟨hb, h1, h2⟩)
    have hdiff : m \ m' = univ.filter (fun j => col j = col i) := by
      ext j
      simp only [mem_sdiff, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hjm, hjm'⟩
        apply Finset.ext
        intro b
        simp only [col, mem_filter]
        refine and_congr_right (fun hb => ?_)
        constructor
        · intro hjb
          by_contra hib
          apply hjm'
          refine hm'ge (b ∩ m) (hi b hb m hm.1) inter_subset_right ?_
            (mem_inter.2 ⟨hjb, hjm⟩)
          intro h
          exact hib (mem_inter.1 h).1
        · intro hib
          exact hmle b hb hib hjm
      · intro h
        refine ⟨(hcol j i h m hm.1).2 hm.2, fun hj => ?_⟩
        exact hm'.2.2 ((hcol j i h m' hm'.1).1 hj)
    have hz : ∑ j ∈ univ.filter (fun j => col j = col i), σ j = 0 := by
      rw [← hdiff]
      have h1 := sum_sdiff (f := σ) hm'.2.1
      have h2 := hsum m hm.1 m' hm'.1
      omega
    simp only [σ] at hz
    rw [sum_ite, sum_const, sum_const] at hz
    simp only [nsmul_eq_mul, mul_one, mul_neg] at hz
    omega
  -- pair the varying columns
  let V1 : Finset (Fin (2*q)) := univ.filter (fun i => ¬ const i)
  let key1 : Fin (2*q) → Finset (Finset (Fin (2*q))) × Bool := fun i => (col i, decide (side i))
  let τ1 : Finset (Finset (Fin (2*q))) × Bool → Finset (Finset (Fin (2*q))) × Bool :=
    fun x => (x.1, !x.2)
  have hV1 : ∀ x, (V1.filter (fun i => key1 i = x)).card
      = (V1.filter (fun i => key1 i = τ1 x)).card := by
    rintro ⟨c, s⟩
    by_cases hex : ∃ i, ¬ const i ∧ col i = c
    · obtain ⟨i, hnc, rfl⟩ := hex
      have e : ∀ s : Bool, V1.filter (fun j => key1 j = (col i, s))
          = (univ.filter (fun j => col j = col i)).filter (fun j => decide (side j) = s) := by
        intro s
        ext j
        simp only [V1, key1, mem_filter, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨fun hc' => hnc ((hconstcol j i h.1).1 hc'), h⟩
      have h := hclass i hnc
      simp only [τ1]
      rw [e, e]
      cases s
      · simp only [Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not]
        exact h.symm
      · simp only [Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
        exact h
    · have e : ∀ s : Bool, V1.filter (fun j => key1 j = (c, s)) = ∅ := by
        intro s
        rw [filter_eq_empty_iff]
        intro j hj h
        simp only [V1, mem_filter, mem_univ, true_and] at hj
        exact hex ⟨j, hj, (Prod.mk.inj h).1⟩
      simp only [τ1]
      rw [e, e]
  obtain ⟨f1, hf1⟩ := pairing key1 τ1 (fun x => by simp [τ1])
    (fun x h => by
      have := congrArg Prod.snd h
      simp [τ1] at this) V1 hV1
  have hflip1 : ∀ i ∈ V1, ∀ b ∈ R, (i ∈ Q b ↔ f1 i ∉ Q b) := by
    intro i hiV b hb
    have h := (hf1 i hiV).2.2
    simp only [key1, τ1, Prod.mk.injEq] at h
    have h1 := hcol _ _ h.1 b hb
    have h2 : side (f1 i) ↔ ¬ side i := by
      have := h.2
      by_cases a : side i <;> by_cases a' : side (f1 i) <;> simp [a, a'] at this ⊢
    rw [hQ, hQ, h1, h2]
    by_cases a : i ∈ b <;> by_cases a' : side i <;> simp [a, a']
  have hvar : (V1.filter (fun i => i ∈ Q b0)).card = (V1.filter (fun i => i ∉ Q b0)).card := by
    refine card_bij (fun i _ => f1 i) ?_ ?_ ?_
    · intro a ha
      rw [mem_filter] at ha ⊢
      exact ⟨(hf1 a ha.1).1, (hflip1 a ha.1 b0 hb0).1 ha.2⟩
    · intro a ha b hb h
      have h1 := (hf1 a (mem_filter.1 ha).1).2.1
      have h2 := (hf1 b (mem_filter.1 hb).1).2.1
      rw [← h1, ← h2, h]
    · intro b hb
      rw [mem_filter] at hb
      refine ⟨f1 b, ?_, (hf1 b hb.1).2.1⟩
      rw [mem_filter]
      refine ⟨(hf1 b hb.1).1, ?_⟩
      by_contra h
      exact hb.2 ((hflip1 b hb.1 b0 hb0).2 h)
  -- pair the constant columns
  let V2 : Finset (Fin (2*q)) := univ.filter (fun i => const i)
  let key2 : Fin (2*q) → Bool := fun i => decide (i ∈ Q b0)
  have hconstbal : (V2.filter (fun i => i ∈ Q b0)).card = (V2.filter (fun i => i ∉ Q b0)).card := by
    have a : (V2.filter (fun i => i ∈ Q b0)).card + (V1.filter (fun i => i ∈ Q b0)).card
        = q := by
      have e1 : V2.filter (fun i => i ∈ Q b0) = (Q b0).filter (fun i => const i) := by
        ext i; simp [V2, and_comm]
      have e2 : V1.filter (fun i => i ∈ Q b0) = (Q b0).filter (fun i => ¬ const i) := by
        ext i; simp [V1, and_comm]
      rw [e1, e2, card_filter_add_card_filter_not, hc b0 hb0]
    have b : (V2.filter (fun i => i ∉ Q b0)).card + (V1.filter (fun i => i ∉ Q b0)).card
        = q := by
      have e1 : V2.filter (fun i => i ∉ Q b0) = (univ \ Q b0).filter (fun i => const i) := by
        ext i; simp [V2, and_comm]
      have e2 : V1.filter (fun i => i ∉ Q b0) = (univ \ Q b0).filter (fun i => ¬ const i) := by
        ext i; simp [V1, and_comm]
      rw [e1, e2, card_filter_add_card_filter_not,
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc b0 hb0]
      omega
    omega
  have hV2 : ∀ x, (V2.filter (fun i => key2 i = x)).card
      = (V2.filter (fun i => key2 i = !x)).card := by
    intro x
    cases x
    · simp only [key2, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not]
      exact hconstbal.symm
    · simp only [key2, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
      exact hconstbal
  obtain ⟨f2, hf2⟩ := pairing key2 (fun x => !x) (fun x => by simp)
    (fun x h => by cases x <;> simp at h) V2 hV2
  have m1 : ∀ i, ¬ const i → i ∈ V1 := fun i h => by simp [V1, h]
  have m2 : ∀ i, const i → i ∈ V2 := fun i h => by simp [V2, h]
  let f : Fin (2*q) → Fin (2*q) := fun i => if const i then f2 i else f1 i
  have hc2 : ∀ i, const i → const (f i) ∧ f (f i) = i ∧ (f i ∈ Q b0 ↔ i ∉ Q b0) := by
    intro i h
    obtain ⟨k1, k2, k3⟩ := hf2 i (m2 i h)
    have k1' : const (f2 i) := (mem_filter.1 k1).2
    have e : f i = f2 i := if_pos h
    refine ⟨by rw [e]; exact k1', ?_, ?_⟩
    · rw [e]; show (if const (f2 i) then f2 (f2 i) else f1 (f2 i)) = i
      rw [if_pos k1', k2]
    · rw [e]
      simp only [key2] at k3
      by_cases a : i ∈ Q b0 <;> by_cases a' : f2 i ∈ Q b0 <;> simp [a, a'] at k3 ⊢
  have hc1 : ∀ i, ¬ const i → f (f i) = i ∧ f i = f1 i := by
    intro i h
    have e : f i = f1 i := if_neg h
    obtain ⟨k1, k2, _⟩ := hf1 i (m1 i h)
    have k1' : ¬ const (f1 i) := (mem_filter.1 k1).2
    refine ⟨?_, e⟩
    rw [e]; show (if const (f1 i) then f2 (f1 i) else f1 (f1 i)) = i
    rw [if_neg k1', k2]
  have hQconst : ∀ i, const i → ∀ b ∈ R, (i ∈ Q b ↔ i ∈ Q b0) := by
    intro i h b hb
    rw [hQ, hQ, h b hb]
  have htr : ∀ b ∈ R, Tr f (Q b) := by
    intro b hb i
    by_cases h : const i
    · obtain ⟨a1, _, a3⟩ := hc2 i h
      rw [hQconst i h b hb, hQconst (f i) a1 b hb, a3, not_not]
    · rw [(hc1 i h).2]
      exact hflip1 i (m1 i h) b hb
  refine ⟨f, fun i => ?_, htr⟩
  have hinv : f (f i) = i := by
    by_cases h : const i
    · exact (hc2 i h).2.1
    · exact (hc1 i h).1
  refine ⟨hinv, fun he => ?_⟩
  have := htr b0 hb0 i
  rw [he] at this
  exact iff_not_self this

def meet {n : Nat} (S A B : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => if v ∈ S then v ∈ A ∧ v ∈ B else v ∈ A ∨ v ∈ B)

def join {n : Nat} (S A B : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => if v ∈ S then v ∈ A ∨ v ∈ B else v ∈ A ∧ v ∈ B)

lemma mem_meet {n : Nat} (S A B : Finset (Fin n)) (v : Fin n) :
    v ∈ meet S A B ↔ if v ∈ S then v ∈ A ∧ v ∈ B else v ∈ A ∨ v ∈ B := by
  simp [meet]

lemma mem_join {n : Nat} (S A B : Finset (Fin n)) (v : Fin n) :
    v ∈ join S A B ↔ if v ∈ S then v ∈ A ∨ v ∈ B else v ∈ A ∧ v ∈ B := by
  simp [join]

lemma meet_join_sum {n : Nat} (S A B : Finset (Fin n)) (w : Fin n → Nat) :
    (meet S A B).sum w + (join S A B).sum w = A.sum w + B.sum w := by
  have h : ∀ C : Finset (Fin n), C.sum w = ∑ v, (if v ∈ C then w v else 0) := by
    intro C; rw [sum_ite_mem, univ_inter]
  rw [h (meet S A B), h (join S A B), h A, h B, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun v _ => ?_)
  simp only [mem_meet, mem_join]
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases s : v ∈ S <;> simp [a, b, s]

lemma meet_join_cov {n : Nat} (G : Finset (Fin n × Fin n)) (D S A B : Finset (Fin n))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hD : ∀ v ∈ D, (v ∈ A ↔ v ∈ B)) (hA : Cov G A) (hB : Cov G B) :
    Cov G (meet S A B) ∧ Cov G (join S A B) := by
  have both : ∀ e ∈ G, (e.1 ∈ meet S A B ∨ e.2 ∈ meet S A B) ∧
      (e.1 ∈ join S A B ∨ e.2 ∈ join S A B) := by
    intro e he
    have a := hA e he
    have b := hB e he
    simp only [mem_meet, mem_join]
    by_cases d1 : e.1 ∈ D
    · have h := hD _ d1
      by_cases x : e.1 ∈ A
      · have y := h.1 x
        simp [x, y]
      · have y : e.1 ∉ B := fun c => x (h.2 c)
        have a2 := a.resolve_left x
        have b2 := b.resolve_left y
        simp [a2, b2]
    by_cases d2 : e.2 ∈ D
    · have h := hD _ d2
      by_cases x : e.2 ∈ A
      · have y := h.1 x
        simp [x, y]
      · have y : e.2 ∉ B := fun c => x (h.2 c)
        have a1 := a.resolve_right x
        have b1 := b.resolve_right y
        simp [a1, b1]
    have hs := hbip e he d1 d2
    by_cases s1 : e.1 ∈ S
    · have s2 := hs.1 s1
      simp only [if_pos s1, if_neg s2]
      tauto
    · have s2 : e.2 ∈ S := by
        by_contra c
        exact s1 (hs.2 c)
      simp only [if_neg s1, if_pos s2]
      tauto
  exact ⟨fun e he => (both e he).1, fun e he => (both e he).2⟩

def MinCov {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (C : Finset (Fin n)) : Prop :=
  Cov G C ∧ ∀ C', Cov G C' → C.sum w ≤ C'.sum w

/-- one deletion branch yields one matching -/
lemma branch {q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin (2*q) → Fin n) (w : Fin n → Nat)
    (D S Z : Finset (Fin n))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) :
    ∃ f : Fin (2*q) → Fin (2*q), Mat f ∧
      ∀ C X, MinCov G w C → (∀ v ∈ D, (v ∈ C ↔ v ∈ Z)) → (∀ i, s i ∈ C ↔ i ∈ X) →
        X.card = q →
        (∀ C', MinCov G w C' → (univ.filter (fun i => s i ∈ C')).card ≤ q) → Tr f X := by
  classical
  let ports : Finset (Fin n) → Finset (Fin (2*q)) := fun C => univ.filter (fun i => s i ∈ C)
  let row : Finset (Fin n) → Finset (Fin (2*q)) :=
    fun C => univ.filter (fun i => (s i ∈ C ↔ s i ∈ S))
  let Good : Finset (Fin n) → Prop := fun C =>
    MinCov G w C ∧ (∀ v ∈ D, (v ∈ C ↔ v ∈ Z)) ∧ (ports C).card = q ∧
      (∀ C', MinCov G w C' → (ports C').card ≤ q)
  let R : Finset (Finset (Fin (2*q))) := (univ.filter (fun C => Good C)).image row
  have hclosed : ∀ A B, Good A → Good B → Good (meet S A B) ∧ Good (join S A B) := by
    intro A B hA hB
    have hDAB : ∀ v ∈ D, (v ∈ A ↔ v ∈ B) := by
      intro v hv
      rw [hA.2.1 v hv, hB.2.1 v hv]
    have hcov := meet_join_cov G D S A B hbip hDAB hA.1.1 hB.1.1
    have hs := meet_join_sum S A B w
    have e : A.sum w = B.sum w := le_antisymm (hA.1.2 B hB.1.1) (hB.1.2 A hA.1.1)
    have l1 := hA.1.2 _ hcov.1
    have l2 := hA.1.2 _ hcov.2
    have min1 : MinCov G w (meet S A B) :=
      ⟨hcov.1, fun C' hC' => le_trans (by omega) (hA.1.2 C' hC')⟩
    have min2 : MinCov G w (join S A B) :=
      ⟨hcov.2, fun C' hC' => le_trans (by omega) (hA.1.2 C' hC')⟩
    have hD1 : ∀ v ∈ D, (v ∈ meet S A B ↔ v ∈ Z) := by
      intro v hv
      rw [mem_meet, ← hDAB v hv, and_self, or_self, ite_self, hA.2.1 v hv]
    have hD2 : ∀ v ∈ D, (v ∈ join S A B ↔ v ∈ Z) := by
      intro v hv
      rw [mem_join, ← hDAB v hv, and_self, or_self, ite_self, hA.2.1 v hv]
    have hcount : (ports (meet S A B)).card + (ports (join S A B)).card
        = (ports A).card + (ports B).card := by
      simp only [ports, card_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [mem_meet, mem_join]
      by_cases a : s i ∈ A <;> by_cases b : s i ∈ B <;> by_cases t : s i ∈ S <;> simp [a, b, t]
    have c1 := hA.2.2.2 _ min1
    have c2 := hA.2.2.2 _ min2
    have a1 := hA.2.2.1
    have b1 := hB.2.2.1
    exact ⟨⟨min1, hD1, by omega, hA.2.2.2⟩, ⟨min2, hD2, by omega, hA.2.2.2⟩⟩
  have hrow1 : ∀ A B, row (meet S A B) = row A ∩ row B := by
    intro A B
    ext i
    simp only [row, mem_inter, mem_filter, mem_univ, true_and, mem_meet]
    by_cases a : s i ∈ A <;> by_cases b : s i ∈ B <;> by_cases t : s i ∈ S <;> simp [a, b, t]
  have hrow2 : ∀ A B, row (join S A B) = row A ∪ row B := by
    intro A B
    ext i
    simp only [row, mem_union, mem_filter, mem_univ, true_and, mem_join]
    by_cases a : s i ∈ A <;> by_cases b : s i ∈ B <;> by_cases t : s i ∈ S <;> simp [a, b, t]
  have hmemR : ∀ x, x ∈ R ↔ ∃ C, Good C ∧ row C = x := by
    intro x
    simp [R]
  let Q : Finset (Fin (2*q)) → Finset (Fin (2*q)) :=
    fun b => univ.filter (fun i => (i ∈ b ↔ s i ∈ S))
  have hQrow : ∀ C, Q (row C) = ports C := by
    intro C
    ext i
    simp only [Q, row, ports, mem_filter, mem_univ, true_and]
    by_cases a : s i ∈ C <;> by_cases t : s i ∈ S <;> simp [a, t]
  obtain ⟨f, hf, htr⟩ := ring_matching (q := q) (fun i => s i ∈ S) R
    (by
      intro a ha b hb
      obtain ⟨A, hA, rfl⟩ := (hmemR _).1 ha
      obtain ⟨B, hB, rfl⟩ := (hmemR _).1 hb
      exact (hmemR _).2 ⟨_, (hclosed A B hA hB).1, hrow1 A B⟩)
    (by
      intro a ha b hb
      obtain ⟨A, hA, rfl⟩ := (hmemR _).1 ha
      obtain ⟨B, hB, rfl⟩ := (hmemR _).1 hb
      exact (hmemR _).2 ⟨_, (hclosed A B hA hB).2, hrow2 A B⟩)
    Q (by intro b i; simp [Q])
    (by
      intro b hb
      obtain ⟨C, hC, rfl⟩ := (hmemR _).1 hb
      rw [hQrow]; exact hC.2.2.1)
  refine ⟨f, hf, fun C X hmin hD hX hXc hall => ?_⟩
  have e : ports C = X := by
    ext i; simp [ports, hX]
  have hgood : Good C := ⟨hmin, hD, by rw [e]; exact hXc, hall⟩
  have := htr (row C) ((hmemR _).2 ⟨C, hgood, rfl⟩)
  rwa [hQrow, e] at this

/-- the probe saving one only at the q-set X -/
lemma probe {q : Nat} (hq : 0 < q) (X : Finset (Fin (2*q))) (hX : X.card = q) :
    ∃ A : Finset (Fin (2*q) × Fin (2*q-1)),
      (∃ N : Finset (Fin (2*q-1)), N.card ≤ q-1 ∧ ∀ e ∈ A, e.1 ∉ X → e.2 ∈ N) ∧
      ∀ (U : Finset (Fin (2*q))) (I : Finset (Fin (2*q-1))),
        (∀ e ∈ A, e.1 ∈ U → e.2 ∈ I) → I.card < q → I.card < U.card →
          U = univ \ X ∧ q-1 ≤ I.card := by
  classical
  have hYc : (univ \ X).card = q := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hX]; omega
  let e := (univ \ X).equivFinOfCardEq hYc
  have hmemY : ∀ i, i ∉ X → i ∈ univ \ X := fun i h => by simp [h]
  let idx : (i : Fin (2*q)) → i ∉ X → Nat := fun i h => (e ⟨i, hmemY i h⟩).val
  let A : Finset (Fin (2*q) × Fin (2*q-1)) := univ.filter (fun a =>
    if h : a.1 ∈ X then q-1 ≤ a.2.val
    else a.2.val < q-1 ∧ (idx a.1 h = a.2.val ∨ idx a.1 h = q-1))
  let low : Finset (Fin (2*q-1)) := univ.filter (fun v => v.val < q-1)
  let high : Finset (Fin (2*q-1)) := univ.filter (fun v => ¬ v.val < q-1)
  have hlow : low.card = q-1 := by
    have : low = univ.image (fun k : Fin (q-1) => (⟨k.val, by omega⟩ : Fin (2*q-1))) := by
      ext v
      simp only [low, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨⟨v.val, h⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.isLt
    rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b h
    exact Fin.ext (Fin.mk.inj h)
  have hhigh : high.card = q := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*q-1))))
      (fun v => v.val < q-1)
    change low.card + high.card = _ at this
    rw [hlow, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨A, ⟨low, by omega, ?_⟩, ?_⟩
  · intro a ha h
    simp only [A, mem_filter, mem_univ, true_and, dif_neg h] at ha
    simp [low, ha.1]
  · intro U I hI hIq hIU
    have hUX : ∀ i ∈ U, i ∉ X := by
      intro i hiU hiX
      have : high ⊆ I := by
        intro v hv
        simp only [high, mem_filter, mem_univ, true_and] at hv
        refine hI (i, v) ?_ hiU
        simp only [A, mem_filter, mem_univ, true_and, dif_pos hiX]
        omega
      have := card_le_card this
      omega
    have hlast : ∃ i ∈ U, ∃ h : i ∉ X, idx i h = q-1 := by
      by_contra hcon
      have : U.card ≤ I.card := by
        have hlt : ∀ i (hi : i ∈ U), idx i (hUX i hi) < q-1 := by
          intro i hi
          have h1 : idx i (hUX i hi) < q := (e ⟨i, hmemY i (hUX i hi)⟩).isLt
          have h2 : idx i (hUX i hi) ≠ q-1 := fun h => hcon ⟨i, hi, hUX i hi, h⟩
          omega
        refine card_le_card_of_injOn
          (fun i => if h : i ∈ U then (⟨idx i (hUX i h), by have := hlt i h; omega⟩ : Fin (2*q-1))
            else ⟨0, by omega⟩) ?_ ?_
        · intro i hi
          have hi' : i ∈ U := hi
          simp only [dif_pos hi', mem_coe]
          refine hI (i, _) ?_ hi'
          simp only [A, mem_filter, mem_univ, true_and, dif_neg (hUX i hi')]
          exact ⟨hlt i hi', Or.inl trivial⟩
        · intro a ha b hb h
          have ha' : a ∈ U := ha
          have hb' : b ∈ U := hb
          simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at h
          have := e.injective (Fin.ext h :
            e ⟨a, hmemY a (hUX a ha')⟩ = e ⟨b, hmemY b (hUX b hb')⟩)
          exact congrArg Subtype.val this
      omega
    obtain ⟨y, hyU, hyX, hy⟩ := hlast
    have hlowI : low ⊆ I := by
      intro v hv
      simp only [low, mem_filter, mem_univ, true_and] at hv
      refine hI (y, v) ?_ hyU
      simp only [A, mem_filter, mem_univ, true_and, dif_neg hyX]
      exact ⟨hv, Or.inr hy⟩
    have hq1 := card_le_card hlowI
    refine ⟨?_, by omega⟩
    refine eq_of_subset_of_card_le (fun i hi => hmemY i (hUX i hi)) ?_
    omega

/-- the swap matching making X a transversal -/
lemma exists_mat_tr {q : Nat} (hq : 0 < q) (X : Finset (Fin (2*q))) (hX : X.card = q) :
    ∃ f : Fin (2*q) → Fin (2*q), Mat f ∧ Tr f X := by
  classical
  have hH := half_card (base_mat q)
  have e : {x // x ∈ half (base q)} ≃ {x // x ∈ X} := Finset.equivOfCardEq (by rw [hH, hX])
  let τ : Equiv.Perm (Fin (2*q)) := e.extendSubtype
  have hτ : ∀ a, a ∈ half (base q) ↔ τ a ∈ X := by
    intro a
    constructor
    · intro h; exact e.extendSubtype_mem a h
    · intro h
      by_contra hc
      exact e.extendSubtype_not_mem a hc h
  refine ⟨fun i => τ (base q (τ.symm i)), fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · simp [(base_mat q _).1]
  · intro h
    apply (base_mat q (τ.symm i)).2
    apply τ.injective
    rw [Equiv.apply_symm_apply]; exact h
  · have key := half_tr (base_mat q) (τ.symm i)
    rw [hτ, hτ, Equiv.apply_symm_apply] at key
    exact key

lemma matchings_of_suites {q m d : Nat} (hq : 0 < q) (h : Suites (2*q) q m d) :
    Matchings (2*q) q (m*2^d) := by
  classical
  obtain ⟨n, G, s, w, hel, hbip, hsuite⟩ := h
  choose D S hD hbip using hbip
  have hbr := fun (j : Fin m) (Z : Finset (Fin (n j))) =>
    branch (q := q) (G j) (s j) (w j) (D j) (S j) Z (hbip j)
  choose g hg hgtr using hbr
  have henc : ∀ j, ∃ dec : Fin (2^d) → Finset (Fin (n j)),
      ∀ Z ⊆ D j, ∃ k, dec k = Z := by
    intro j
    have hc : (D j).powerset.card ≤ 2^d := by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by omega) (hD j)
    let e := (D j).powerset.equivFin
    refine ⟨fun k => if h : k.val < (D j).powerset.card then (e.symm ⟨k.val, h⟩).val else ∅,
      fun Z hZ => ?_⟩
    let i := e ⟨Z, mem_powerset.2 hZ⟩
    have hi := i.isLt
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp only [dif_pos hi, Fin.eta]
    simp [i]
  choose dec hdec using henc
  let F : Fin (m*2^d) → Fin (2*q) → Fin (2*q) := fun k =>
    g (finProdFinEquiv.symm k).1 (dec _ (finProdFinEquiv.symm k).2)
  refine ⟨F, fun k i => hg _ _ i, fun X hX => ?_⟩
  obtain ⟨A, ⟨N, hN, hAN⟩, hprobe⟩ := probe hq X hX
  obtain ⟨f0, hf0, hf0X⟩ := exists_mat_tr hq X hX
  have hunsafe : ¬ ∀ j, SafeOn q (G j) (s j) (w j) A (∅ : Finset (Fin (2*q-1) × Fin (2*q-1))) 0 := by
    intro hs
    have hall := (hsuite (2*q-1) A ∅ (by simp) 0).1 hs
    have hs0 := hall (2*q) (edges f0) id (fun _ => 1)
      ⟨fun e he => (mem_edges.1 he).1, Function.injective_id, fun _ => rfl⟩
    have hj : Joined (edges f0) id (fun _ => 1) A (∅ : Finset (Fin (2*q-1) × Fin (2*q-1)))
        (2*q-1) := by
      refine ⟨X, N, cov_edges_tr hf0X, by simp [Cov], ?_, by rw [sum_one]; omega⟩
      intro e he
      by_cases h : e.1 ∈ X
      · exact Or.inl h
      · exact Or.inr (hAN e he h)
    rcases hs0 _ hj with ⟨C, _, hC, hCw⟩ | ⟨C, hC, hCw⟩
    · have : C = univ := eq_univ_iff_forall.2 hC
      rw [sum_one, this, card_univ, Fintype.card_fin] at hCw
      omega
    · have := cov_card hf0 hC
      rw [sum_one] at hCw
      omega
  obtain ⟨j, hj⟩ := not_forall.1 hunsafe
  unfold SafeOn at hj
  obtain ⟨b, hb⟩ := not_forall.1 hj
  rw [Classical.not_imp] at hb
  obtain ⟨⟨C, I, hC, _, hA, hbw⟩, hid⟩ := hb
  let U : Finset (Fin (2*q)) := univ.filter (fun i => s j i ∉ C)
  have h1 : ∀ C', Cov (G j) C' → b < C'.sum (w j) + q := by
    intro C' hC'
    by_contra hcon
    exact hid (Or.inr ⟨C', hC', by omega⟩)
  have h2 : ∀ C', Cov (G j) C' → (∀ i, s j i ∈ C') → b < C'.sum (w j) := by
    intro C' hC' hp
    by_contra hcon
    exact hid (Or.inl ⟨C', hC', hp, by omega⟩)
  have hext : ∀ C0 : Finset (Fin (n j)), Cov (G j) C0 →
      b < C0.sum (w j) + (univ.filter (fun i => s j i ∉ C0)).card := by
    intro C0 hC0
    set U0 := univ.filter (fun i => s j i ∉ C0) with hU0
    have hcov : Cov (G j) (C0 ∪ U0.image (s j)) := by
      intro e he
      rcases hC0 e he with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    have hp : ∀ i, s j i ∈ C0 ∪ U0.image (s j) := by
      intro i
      by_cases hi : s j i ∈ C0
      · exact mem_union_left _ hi
      · exact mem_union_right _ (mem_image.2 ⟨i, by simp [hU0, hi], rfl⟩)
    have hdis : Disjoint C0 (U0.image (s j)) := by
      rw [disjoint_left]
      intro a ha ha'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha'
      simp only [hU0, mem_filter, mem_univ, true_and] at hi
      exact hi ha
    have := h2 _ hcov hp
    rw [sum_union hdis, sum_image (fun a _ b _ e => (hel j).2.1 e),
      sum_congr rfl (fun i _ => (hel j).2.2 i), sum_one] at this
    exact this
  have hIq : I.card < q := by
    have := h1 C hC
    omega
  have hIU : I.card < U.card := by
    have : b < C.sum (w j) + U.card := hext C hC
    omega
  have hIA : ∀ e ∈ A, e.1 ∈ U → e.2 ∈ I := by
    intro e he hU
    simp only [U, mem_filter, mem_univ, true_and] at hU
    exact (hA e he).resolve_left hU
  obtain ⟨hUX, hIlow⟩ := hprobe U I hIA hIq hIU
  have hCX : ∀ i, s j i ∈ C ↔ i ∈ X := by
    intro i
    have := Finset.ext_iff.1 hUX i
    simp only [U, mem_filter, mem_univ, true_and, mem_sdiff] at this
    exact not_iff_not.1 this
  have hmin : MinCov (G j) (w j) C := by
    refine ⟨hC, fun C' hC' => ?_⟩
    have := h1 C' hC'
    omega
  have hports : ∀ C', MinCov (G j) (w j) C' → (univ.filter (fun i => s j i ∈ C')).card ≤ q := by
    intro C' hC'
    have e1 := hext C' hC'.1
    have e2 := hC'.2 C hC
    have e3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*q))))
      (fun i => s j i ∈ C')
    rw [card_univ, Fintype.card_fin] at e3
    omega
  obtain ⟨k, hk⟩ := hdec j (C.filter (fun v => v ∈ D j)) (by
    intro v hv
    exact (mem_filter.1 hv).2)
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  have hF : F (finProdFinEquiv (j, k)) = g j (dec j k) := by
    have e : finProdFinEquiv.symm (finProdFinEquiv (j, k)) = (j, k) :=
      Equiv.symm_apply_apply _ _
    show g (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1
      (dec _ (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2) = _
    rw [e]
  rw [hF, hk]
  exact hgtr j _ C X hmin (fun v hv => by simp [hv]) hCX hX hports

lemma main (q : Nat) (hq : 0 < q) :
    (∀ m, Suites (2*q) q m 0 ↔ Matchings (2*q) q m) ∧
    (∀ m d, Suites (2*q) q m d → Matchings (2*q) q (m*2^d)) ∧
    (∀ k, Matchings (2*q) q k →
      Nat.choose (2*q) q ≤ k*2^q ∧ Nat.choose (2*q) q ≤ 2+k*(2^q-2)) ∧
    Suites (2*q) q ((2*q+1)*((Nat.choose (2*q) q + 2^q-1)/2^q)) 0 := by
  refine ⟨fun m => ⟨fun h => ?_, suites_of_matchings⟩, fun m d h => matchings_of_suites hq h,
    fun k h => counting hq h, suites_of_matchings (greedy q)⟩
  have := matchings_of_suites hq h
  rwa [pow_zero, mul_one] at this

end PEqualNP.Outside.L_lib_1653

theorem PEqualNP.Outside.L_lib_1653 :
    letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
p=2*q →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
let suites := fun (m d : Nat) =>
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat),
    (∀ j, eligible (G j) (s j) (w j) (fun _ => 1)) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ e ∈ G j,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, safeOn (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         eligible H z c (fun _ => 1) → safeOn H z c A F r)
let matchings := fun (k : Nat) =>
  ∃ f : Fin k → Fin p → Fin p,
    (∀ j i, f j (f j i)=i ∧ f j i ≠ i) ∧
    ∀ X : Finset (Fin p), X.card=q → ∃ j, ∀ i, i ∈ X ↔ f j i ∉ X
(∀ m, suites m 0 ↔ matchings m) ∧
(∀ m d, suites m d → matchings (m*2^d)) ∧
(∀ k, matchings k → Nat.choose p q ≤ k*2^q ∧ Nat.choose p q ≤ 2+k*(2^q-2)) ∧
suites ((2*q+1)*((Nat.choose p q + 2^q-1)/2^q)) 0 := by
  intro hit p q hq joined ideal eligible hp safeOn suites matchings
  subst hp
  exact PEqualNP.Outside.L_lib_1653.main q hq
