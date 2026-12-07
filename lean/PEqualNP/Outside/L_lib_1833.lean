import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1833

open Finset Classical

def gval {p : Nat} (e : Fin p × Fin p) (X : Finset (Fin p)) : ℤ :=
  (-1 : ℤ) ^ ((if e.1 ∈ X then 1 else 0) + (if e.2 ∈ X then 1 else 0))

lemma gval_eq {p : Nat} {q : Nat} (hq : 2 ≤ q) {e : Fin p × Fin p}
    {X : Finset (Fin p)} :
    (if (e.1 ∈ X ↔ e.2 ∈ X) then (q + 1 : ℤ) else (q - 1 : ℤ))
      = (q : ℤ) + gval e X := by
  classical
  by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;>
    simp_all [gval] <;> ring

lemma prod_neg_one {α : Type} (s : Finset α) (f : α → Nat) :
    s.prod (fun e => (-1 : ℤ) ^ f e) = (-1 : ℤ) ^ s.sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

lemma prod_expand {α : Type} [DecidableEq α] (q : ℤ) (F : Finset α)
    (g : α → ℤ) :
    F.prod (fun e => q + g e)
      = F.powerset.sum (fun T => q ^ (F.card - T.card) * T.prod g) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (fun T => insert a T)) := by
      rw [Finset.disjoint_left]
      intro T hT hT2
      rw [Finset.mem_image] at hT2
      obtain ⟨T', hT', hTeq⟩ := hT2
      have hna : a ∉ T := Finset.notMem_of_mem_powerset_of_notMem hT ha
      have haT : a ∈ T := by rw [← hTeq]; exact Finset.mem_insert_self a T'
      exact absurd haT hna
    have hS2 : s.powerset.sum (fun T => q ^ ((insert a s).card - T.card) * T.prod g)
        = q * s.powerset.sum (fun T => q ^ (s.card - T.card) * T.prod g) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_insert_of_notMem ha]
      have : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [show (s.card + 1 - T.card : Nat) = (s.card - T.card) + 1 by omega, pow_succ]
      ring
    have hS3 : (s.powerset.image (fun T => insert a T)).sum
        (fun T => q ^ ((insert a s).card - T.card) * T.prod g)
        = (g a) * s.powerset.sum (fun T => q ^ (s.card - T.card) * T.prod g) := by
      rw [Finset.sum_image (fun T1 hT1 T2 hT2 h => by
        have hna1 : a ∉ T1 := Finset.notMem_of_mem_powerset_of_notMem hT1 ha
        have hna2 : a ∉ T2 := Finset.notMem_of_mem_powerset_of_notMem hT2 ha
        have : Finset.erase (insert a T1) a = Finset.erase (insert a T2) a := by rw [h]
        rw [Finset.erase_insert hna1, Finset.erase_insert hna2] at this
        exact this)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T' hT'
      have haT' : a ∉ T' := Finset.notMem_of_mem_powerset_of_notMem hT' ha
      rw [Finset.card_insert_of_notMem haT', Finset.card_insert_of_notMem ha,
          Finset.prod_insert haT']
      have : T'.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT')
      rw [show (s.card + 1 - (T'.card + 1) : Nat) = s.card - T'.card by omega]
      ring
    calc (insert a s).prod (fun e => q + g e)
        = (q + g a) * s.prod (fun e => q + g e) := Finset.prod_insert ha
      _ = (q + g a) * s.powerset.sum (fun T => q ^ (s.card - T.card) * T.prod g) := by
          rw [ih]
      _ = (insert a s).powerset.sum (fun T => q ^ ((insert a s).card - T.card) * T.prod g) := by
          rw [Finset.powerset_insert s a, Finset.sum_union hdisj, hS2, hS3]
          ring

def degT {p : Nat} (T : Finset (Fin p × Fin p)) (i : Fin p) : Nat :=
  (T.filter (fun e => e.1 = i ∨ e.2 = i)).card

lemma inner_sum_eq {p : Nat} (W : Finset (Fin p)) (e : Fin p × Fin p)
    (hne : e.1 ≠ e.2) :
    W.sum (fun i => if e.1 = i ∨ e.2 = i then 1 else 0)
      = (if e.1 ∈ W then 1 else 0) + (if e.2 ∈ W then 1 else 0) := by
  classical
  have hsum : W.sum (fun i => if e.1 = i ∨ e.2 = i then 1 else 0)
      = (W.filter (fun i => e.1 = i ∨ e.2 = i)).card := by
    have := Finset.card_eq_sum_ite
      (Finset.filter_subset (fun i => e.1 = i ∨ e.2 = i) W)
    simp only [Finset.mem_filter] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : e.1 = x ∨ e.2 = x <;> simp [h, hx, Finset.mem_filter]
  rw [hsum]
  by_cases h1 : e.1 ∈ W <;> by_cases h2 : e.2 ∈ W
  · have hf : W.filter (fun i => e.1 = i ∨ e.2 = i) = {e.1, e.2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW, hx⟩
        rcases hx with h | h
        · left; exact h.symm
        · right; exact h.symm
      · rintro (rfl | rfl)
        · exact ⟨h1, Or.inl rfl⟩
        · exact ⟨h2, Or.inr rfl⟩
    rw [hf]
    have hcard : ({e.1, e.2} : Finset (Fin p)).card = 2 := by
      have hnotin : e.1 ∉ ({e.2} : Finset (Fin p)) := by
        intro h; apply hne; simpa using h
      rw [Finset.card_insert_of_notMem hnotin, Finset.card_singleton]
    rw [hcard]
    simp [h1, h2]
  · have hf : W.filter (fun i => e.1 = i ∨ e.2 = i) = {e.1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW, hx⟩
        rcases hx with h | h
        · exact h.symm
        · exfalso; apply h2; rw [h]; exact hxW
      · intro h; rw [h]; exact ⟨h1, Or.inl rfl⟩
    rw [hf]; simp [h1, h2]
  · have hf : W.filter (fun i => e.1 = i ∨ e.2 = i) = {e.2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW, hx⟩
        rcases hx with h | h
        · exfalso; apply h1; rw [h]; exact hxW
        · exact h.symm
      · intro h; rw [h]; exact ⟨h2, Or.inr rfl⟩
    rw [hf]; simp [h1, h2]
  · have hf : W.filter (fun i => e.1 = i ∨ e.2 = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hxW hxP
      rcases hxP with h | h
      · exact h1 (by rw [h]; exact hxW)
      · exact h2 (by rw [h]; exact hxW)
    rw [hf]; simp [h1, h2]

lemma degT_sum {p : Nat} (T : Finset (Fin p × Fin p)) (W : Finset (Fin p))
    (hne : ∀ e ∈ T, e.1 ≠ e.2) :
    T.sum (fun e => (if e.1 ∈ W then 1 else 0) + (if e.2 ∈ W then 1 else 0))
      = W.sum (degT T) := by
  classical
  have hstep : ∀ i : Fin p, degT T i
      = T.sum (fun e => if e.1 = i ∨ e.2 = i then 1 else 0) := by
    intro i
    have hsub : T.filter (fun e => e.1 = i ∨ e.2 = i) ⊆ T :=
      Finset.filter_subset _ _
    have := Finset.card_eq_sum_ite hsub
    simp only [Finset.mem_filter] at this
    simp only [degT]
    rw [this]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;>
      simp [h1, h2, Finset.mem_filter, he]
  calc T.sum (fun e => (if e.1 ∈ W then 1 else 0) + (if e.2 ∈ W then 1 else 0))
      = T.sum (fun e => W.sum (fun i => if e.1 = i ∨ e.2 = i then 1 else 0)) :=
        Finset.sum_congr rfl (fun e he => (inner_sum_eq W e (hne e he)).symm)
    _ = W.sum (fun i => T.sum (fun e => if e.1 = i ∨ e.2 = i then 1 else 0)) :=
        Finset.sum_comm
    _ = W.sum (degT T) :=
        Finset.sum_congr rfl (fun i hi => (hstep i).symm)

lemma prod_gval {p : Nat} (T : Finset (Fin p × Fin p)) (X : Finset (Fin p)) :
    T.prod (fun e => gval e X)
      = (-1 : ℤ) ^ (T.sum (fun e => (if e.1 ∈ X then 1 else 0)
                                       + (if e.2 ∈ X then 1 else 0))) := by
  classical
  have heq : (fun e => gval e X)
      = (fun e => (-1 : ℤ) ^ ((if e.1 ∈ X then 1 else 0)
                              + (if e.2 ∈ X then 1 else 0))) := by
    ext e
    rfl
  rw [heq]
  exact prod_neg_one T (fun e => (if e.1 ∈ X then 1 else 0)
                                    + (if e.2 ∈ X then 1 else 0))

lemma gval_union {p : Nat} {e : Fin p × Fin p} {A Y : Finset (Fin p)}
    (hdisj : Disjoint A Y) :
    gval e (A ∪ Y) = gval e A * gval e Y := by
  classical
  have h1 : (if e.1 ∈ A ∪ Y then 1 else 0)
      = (if e.1 ∈ A then 1 else 0) + (if e.1 ∈ Y then 1 else 0) := by
    by_cases ha : e.1 ∈ A
    · have hny : e.1 ∉ Y := (Finset.disjoint_left.mp hdisj) ha
      simp [ha, hny, Finset.mem_union]
    · by_cases hy : e.1 ∈ Y
      · simp [ha, hy, Finset.mem_union]
      · simp [ha, hy, Finset.mem_union]
  have h2 : (if e.2 ∈ A ∪ Y then 1 else 0)
      = (if e.2 ∈ A then 1 else 0) + (if e.2 ∈ Y then 1 else 0) := by
    by_cases ha : e.2 ∈ A
    · have hny : e.2 ∉ Y := (Finset.disjoint_left.mp hdisj) ha
      simp [ha, hny, Finset.mem_union]
    · by_cases hy : e.2 ∈ Y
      · simp [ha, hy, Finset.mem_union]
      · simp [ha, hy, Finset.mem_union]
  simp only [gval, h1, h2, pow_add]
  ring

lemma endpoint_complement {p : Nat} (T : Finset (Fin p × Fin p))
    (A : Finset (Fin p)) (hne : ∀ e ∈ T, e.1 ≠ e.2) :
    T.sum (fun e => (if e.1 ∈ A then 1 else 0) + (if e.2 ∈ A then 1 else 0))
      + T.sum (fun e => (if e.1 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0)
                       + (if e.2 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0))
      = 2 * T.card := by
  classical
  have hsum : T.sum (fun e => (if e.1 ∈ A then 1 else 0) + (if e.2 ∈ A then 1 else 0)
        + ((if e.1 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0)
         + (if e.2 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0)))
      = T.sum (fun e => 2) := by
    apply Finset.sum_congr rfl
    intro e he
    have h1 : e.1 ≠ e.2 := hne e he
    by_cases ha1 : e.1 ∈ A <;> by_cases ha2 : e.2 ∈ A <;>
      simp [ha1, ha2, Finset.mem_sdiff, Finset.mem_univ, true_and] <;> omega
  rw [Finset.sum_add_distrib] at hsum
  have h2 : T.sum (fun _ => (2 : ℕ)) = 2 * T.card := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h2] at hsum
  exact hsum

lemma even_sum {α : Type} (s : Finset α) (f : α → Nat)
    (h : ∀ i ∈ s, Even (f i)) : Even (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Even.add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma neg_one_pow_even (n : Nat) (h : Even n) : (-1 : ℤ) ^ n = 1 := by
  rcases h with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, pow_mul]
  norm_num

lemma neg_one_pow_odd (n : Nat) (h : n % 2 = 1) : (-1 : ℤ) ^ n = -1 := by
  have : n = 2 * (n / 2) + 1 := by omega
  rw [this, pow_add, pow_mul]
  norm_num

lemma S_factor {p : Nat} (T : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (hne : ∀ e ∈ T, e.1 ≠ e.2) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => T.prod (fun e => gval e X))
      = (-1 : ℤ) ^ (T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                                   + (if e.2 ∈ A then 1 else 0)))
        * ((Finset.univ : Finset (Fin p)) \ A).prod
            (fun i => 1 + (-1 : ℤ) ^ degT T i) := by
  classical
  have hbij : ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X))
      = ((Finset.univ : Finset (Fin p)) \ A).powerset.image (fun Y => A ∪ Y) := by
    ext X
    constructor
    · intro hX
      have hAX : A ⊆ X := (Finset.mem_filter.mp hX).2
      rw [Finset.mem_image]
      refine ⟨X \ A, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
    · intro hX
      rw [Finset.mem_image] at hX
      rcases hX with ⟨Y, hY, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x hx => Finset.mem_union.mpr (Or.inl hx)⟩
  have hterm : ∀ Y ∈ ((Finset.univ : Finset (Fin p)) \ A).powerset,
      T.prod (fun e => gval e (A ∪ Y))
        = (-1 : ℤ) ^ (T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                                     + (if e.2 ∈ A then 1 else 0)))
          * Y.prod (fun i => (-1 : ℤ) ^ degT T i) := by
    intro Y hY
    have hYsub : Y ⊆ (Finset.univ : Finset (Fin p)) \ A :=
      Finset.mem_powerset.mp hY
    have hdisj : Disjoint A Y := by
      rw [Finset.disjoint_left]
      intro x hxA hYx
      exact (Finset.mem_sdiff.mp (hYsub hYx)).2 hxA
    calc T.prod (fun e => gval e (A ∪ Y))
        = T.prod (fun e => gval e A * gval e Y) := by
            apply Finset.prod_congr rfl
            intro e he
            exact gval_union hdisj
      _ = (T.prod (fun e => gval e A)) * (T.prod (fun e => gval e Y)) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℤ) ^ (T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                                   + (if e.2 ∈ A then 1 else 0)))
          * Y.prod (fun i => (-1 : ℤ) ^ degT T i) := by
            rw [prod_gval T A]
            have hEY : T.sum (fun e => (if e.1 ∈ Y then 1 else 0)
                                  + (if e.2 ∈ Y then 1 else 0))
                = Y.sum (degT T) := degT_sum T Y hne
            rw [prod_gval T Y, hEY, ← prod_neg_one Y (degT T)]
  rw [hbij, Finset.sum_image]
  · rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpe := prod_expand (1 : ℤ) ((Finset.univ : Finset (Fin p)) \ A)
                   (fun i => (-1 : ℤ) ^ degT T i)
    simp only [one_pow, one_mul] at hpe
    rw [← hpe]
  · rintro Y1 hY1 Y2 hY2 h
    have h1 : Y1 ⊆ (Finset.univ : Finset (Fin p)) \ A := Finset.mem_powerset.mp hY1
    have h2 : Y2 ⊆ (Finset.univ : Finset (Fin p)) \ A := Finset.mem_powerset.mp hY2
    have h : A ∪ Y1 = A ∪ Y2 := h
    ext x
    constructor
    · intro hx
      have hx' : x ∈ A ∪ Y1 := Finset.mem_union.mpr (Or.inr hx)
      rw [h] at hx'
      exact (Finset.mem_union.mp hx').resolve_left
        (fun hxA => (Finset.mem_sdiff.mp (h1 hx)).2 hxA)
    · intro hx
      have hx' : x ∈ A ∪ Y2 := Finset.mem_union.mpr (Or.inr hx)
      rw [← h] at hx'
      exact (Finset.mem_union.mp hx').resolve_left
        (fun hxA => (Finset.mem_sdiff.mp (h2 hx)).2 hxA)

lemma S_odd {p : Nat} (T : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (hne : ∀ e ∈ T, e.1 ≠ e.2)
    (i : Fin p) (hiA : i ∉ A) (hodd : degT T i % 2 = 1) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => T.prod (fun e => gval e X)) = 0 := by
  rw [S_factor T A hne]
  have h0 : ((Finset.univ : Finset (Fin p)) \ A).prod
      (fun i => 1 + (-1 : ℤ) ^ degT T i) = 0 := by
    apply Finset.prod_eq_zero
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
    · rw [neg_one_pow_odd (degT T i) hodd]
      norm_num
  rw [h0]
  ring

lemma S_even {p : Nat} (T : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (hne : ∀ e ∈ T, e.1 ≠ e.2)
    (heven : ∀ i, i ∉ A → degT T i % 2 = 0) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => T.prod (fun e => gval e X)) = 2 ^ (p - A.card) := by
  rw [S_factor T A hne]
  have h2 : ((Finset.univ : Finset (Fin p)) \ A).prod
      (fun i => 1 + (-1 : ℤ) ^ degT T i)
      = 2 ^ ((Finset.univ : Finset (Fin p)) \ A).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hdeg : degT T i % 2 = 0 := heven i ((Finset.mem_sdiff.mp hi).2)
    rw [neg_one_pow_even (degT T i) (by rwa [Nat.even_iff])]
    norm_num
  rw [h2]
  have hcard : ((Finset.univ : Finset (Fin p)) \ A).card = p - A.card := by
    rw [Finset.card_sdiff]
    simp
  rw [hcard]
  have hsign : (-1 : ℤ) ^ (T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                                          + (if e.2 ∈ A then 1 else 0))) = 1 := by
    have hcomp := endpoint_complement T A hne
    have hdegs : Even (((Finset.univ : Finset (Fin p)) \ A).sum (degT T)) :=
      even_sum _ _ (fun i hi => by
        rw [Nat.even_iff]
        exact heven i ((Finset.mem_sdiff.mp hi).2))
    have hrec : T.sum (fun e => (if e.1 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0)
                              + (if e.2 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0))
        = ((Finset.univ : Finset (Fin p)) \ A).sum (degT T) := degT_sum T _ hne
    have hpar : T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                             + (if e.2 ∈ A then 1 else 0)) % 2 = 0 := by
      have h1 : (T.sum (fun e => (if e.1 ∈ A then 1 else 0)
                              + (if e.2 ∈ A then 1 else 0))
            + T.sum (fun e => (if e.1 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0)
                             + (if e.2 ∈ (Finset.univ : Finset (Fin p)) \ A then 1 else 0))) % 2 = 0 := by
        rw [hcomp]
        simp [Nat.mul_mod]
      have h2' : Even (((Finset.univ : Finset (Fin p)) \ A).sum (degT T)) := hdegs
      rw [hrec] at h1
      have h3 : ((Finset.univ : Finset (Fin p)) \ A).sum (degT T) % 2 = 0 := by
        rwa [Nat.even_iff] at h2'
      omega
    exact neg_one_pow_even _ (Nat.even_iff.mpr hpar)
  rw [hsign]
  ring

lemma S_ite {p : Nat} (T : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (hne : ∀ e ∈ T, e.1 ≠ e.2) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => T.prod (fun e => gval e X))
      = if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
          then (2 : ℤ) ^ (p - A.card)
          else 0 := by
  classical
  by_cases hpar : ∀ i : Fin p, i ∉ A → degT T i % 2 = 0
  · rw [if_pos hpar]
    exact S_even T A hne hpar
  · rw [if_neg hpar]
    push_neg at hpar
    obtain ⟨i, hiA, hodd⟩ := hpar
    have hodd1 : degT T i % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one (degT T i)
      omega
    exact S_odd T A hne i hiA hodd1

lemma raw_int_mid {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (A : Finset (Fin p)) (m : Nat)
    (hm : m = M.card) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => (q : ℤ) ^ (m - F.card) * F.prod (fun e =>
          if (e.1 ∈ X ↔ e.2 ∈ X) then (q + 1 : ℤ) else (q - 1 : ℤ)))
      = (2 : ℤ) ^ (p - A.card) *
        F.powerset.sum (fun T => if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                 then (q : ℤ) ^ (m - T.card) else 0) := by
  classical
  have hneM : ∀ e ∈ M, e.1 ≠ e.2 := fun e he => by
    have := hM e he
    omega
  have hne : ∀ e ∈ F, e.1 ≠ e.2 := fun e he => hneM e (hF he)
  have hFle : F.card ≤ m := by
    have : F.card ≤ M.card := Finset.card_le_card hF
    omega
  calc ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => (q : ℤ) ^ (m - F.card) * F.prod (fun e =>
          if (e.1 ∈ X ↔ e.2 ∈ X) then (q + 1 : ℤ) else (q - 1 : ℤ)))
      = ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => (q : ℤ) ^ (m - F.card) *
          F.powerset.sum (fun T => (q : ℤ) ^ (F.card - T.card) *
            T.prod (fun e => gval e X))) := by
        apply Finset.sum_congr rfl
        intro X hX
        have h1 : F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then (q + 1 : ℤ)
                                                        else (q - 1 : ℤ))
            = F.prod (fun e => (q : ℤ) + gval e X) := by
          apply Finset.prod_congr rfl
          intro e he
          exact gval_eq hq
        rw [h1, prod_expand (q : ℤ) F (fun e => gval e X)]
    _ = (q : ℤ) ^ (m - F.card) *
        F.powerset.sum (fun T => (q : ℤ) ^ (F.card - T.card) *
          ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
            (fun X => T.prod (fun e => gval e X))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro T hT
        rw [← Finset.mul_sum]
    _ = F.powerset.sum (fun T => (q : ℤ) ^ (m - T.card) *
          ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
            (fun X => T.prod (fun e => gval e X))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have hTle : T.card ≤ F.card :=
          Finset.card_le_card (Finset.mem_powerset.mp hT)
        have hexp : (m - F.card) + (F.card - T.card) = m - T.card := by omega
        rw [← mul_assoc, ← pow_add, hexp]
    _ = F.powerset.sum (fun T => (q : ℤ) ^ (m - T.card) *
          (if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
            then (2 : ℤ) ^ (p - A.card) else 0)) := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [S_ite T A (fun e he => hneM e
          ((Finset.Subset.trans (Finset.mem_powerset.mp hT) hF) he))]
    _ = F.powerset.sum (fun T => (if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                  then (q : ℤ) ^ (m - T.card) else 0) *
          (2 : ℤ) ^ (p - A.card)) := by
        apply Finset.sum_congr rfl
        intro T hT
        by_cases hpar : (∀ i : Fin p, i ∉ A → degT T i % 2 = 0) <;>
          simp [hpar] <;> ring
    _ = (2 : ℤ) ^ (p - A.card) *
        F.powerset.sum (fun T => if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                 then (q : ℤ) ^ (m - T.card) else 0) := by
        have hcomm : F.powerset.sum (fun T => (if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                  then (q : ℤ) ^ (m - T.card) else 0) *
          (2 : ℤ) ^ (p - A.card))
            = F.powerset.sum (fun T => (2 : ℤ) ^ (p - A.card) *
          (if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
            then (q : ℤ) ^ (m - T.card) else 0)) := by
          apply Finset.sum_congr rfl
          intro T hT
          ring
        rw [hcomm, ← Finset.mul_sum]

lemma fiber_sum {p q : Nat} (F : Finset (Fin p × Fin p)) (A : Finset (Fin p))
    (m : Nat) (hFm : F.card ≤ m) :
    (Finset.range (m + 1)).sum (fun j =>
        (Finset.card (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))) *
        (q : ℤ) ^ (m - j))
      = F.powerset.sum (fun T => if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                 then (q : ℤ) ^ (m - T.card) else 0) := by
  classical
  have h1 : (Finset.range (m + 1)).sum (fun j =>
        (Finset.card (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))) *
        (q : ℤ) ^ (m - j))
      = (Finset.range (m + 1)).sum (fun j =>
        Finset.sum (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
          (fun _ => (q : ℤ) ^ (m - j))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← nsmul_eq_mul, ← Finset.sum_const]
  have h2 : (Finset.range (m + 1)).sum (fun j =>
        Finset.sum (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
          (fun _ => (q : ℤ) ^ (m - j)))
      = (Finset.range (m + 1)).sum (fun j =>
        Finset.sum (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
          (fun T => (q : ℤ) ^ (m - T.card))) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro T hT
    simp only [Finset.mem_filter] at hT
    rw [← hT.2.1]
  have h3 : (Finset.range (m + 1)).sum (fun j =>
        Finset.sum (F.powerset.filter (fun D => D.card = j ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
          (fun T => (q : ℤ) ^ (m - T.card)))
      = F.powerset.sum (fun T => if (∀ i : Fin p, i ∉ A → degT T i % 2 = 0)
                                 then (q : ℤ) ^ (m - T.card) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => p.2)
    · intro q hp
      simp only [Finset.mem_sigma] at hp
      have h : q.2 ∈ F.powerset.filter (fun D => D.card = q.1 ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)) := hp.2
      have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_sigma] at hq1 hq2
      have h1 : q1.2 ∈ F.powerset.filter (fun D => D.card = q1.1 ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)) := hq1.2
      have h2 : q2.2 ∈ F.powerset.filter (fun D => D.card = q2.1 ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)) := hq2.2
      have hm1 := Finset.mem_filter.mp h1
      have hm2 := Finset.mem_filter.mp h2
      have hj1 : q1.1 = q1.2.card := hm1.2.1.symm
      have hj2 : q2.1 = q2.2.card := hm2.2.1.symm
      have hT : q1.2 = q2.2 := h
      have h12 : q1.1 = q2.1 := by rw [hj1, hj2, hT]
      cases q1
      cases q2
      simp_all [Sigma.mk.injEq]
    · intro T hT
      simp only [Finset.mem_filter] at hT
      refine ⟨⟨T.card, T⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      constructor
      · have : T.card ≤ F.card :=
          Finset.card_le_card (Finset.mem_powerset.mp hT.1)
        omega
      · exact Finset.mem_filter.mpr ⟨hT.1, ⟨rfl, hT.2⟩⟩
    · intro q hp
      rfl
  rw [h1, h2, h3]

lemma raw_int_eq {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (A : Finset (Fin p)) (m : Nat)
    (hm : m = M.card) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => (q : ℤ) ^ (m - F.card) * F.prod (fun e =>
          if (e.1 ∈ X ↔ e.2 ∈ X) then (q + 1 : ℤ) else (q - 1 : ℤ)))
      = (2 : ℤ) ^ (p - A.card) *
        (Finset.range (m + 1)).sum (fun j =>
          (Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))) *
          (q : ℤ) ^ (m - j)) := by
  rw [raw_int_mid hq M hM F hF A m hm, ← fiber_sum F A m (by
    have : F.card ≤ M.card := Finset.card_le_card hF
    omega)]

lemma norm_eq {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (A : Finset (Fin p)) (m : Nat)
    (hm : m = M.card) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => q ^ (m - F.card) * F.prod (fun e =>
          if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1))
      / 2 ^ (p - A.card)
      = (Finset.range (m + 1)).sum
          (fun j => (Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))) := by
  have hq1 : 1 ≤ q := by omega
  have hz := raw_int_eq hq M hM F hF A m hm
  have hdiv : ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
      (fun X => q ^ (m - F.card) * F.prod (fun e =>
        if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1))
      = 2 ^ (p - A.card) * (Finset.range (m + 1)).sum
          (fun j => (Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))) := by
    exact_mod_cast hz
  rw [hdiv]
  have hpos : 0 < (2 : ℕ) ^ (p - A.card) := pow_pos (by omega) _
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel _ hpos

lemma nat_geom_sum {q n : Nat} (hq : 1 ≤ q) :
    (q - 1) * (Finset.range n).sum (fun t => q ^ t) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : (q - 1) * q ^ n = q ^ (n + 1) - q ^ n := by
      rw [Nat.sub_mul q 1 (q ^ n), Nat.one_mul, ← pow_succ']
    rw [hmul]
    have hp : q ^ n ≤ q ^ (n + 1) := by
      calc q ^ n ≤ q ^ n * q := by nlinarith [pow_pos (by omega : 0 < q) n]
        _ = q ^ (n + 1) := by rw [pow_succ]
    have h1 : 1 ≤ q ^ n := by
      have : 0 < q ^ n := pow_pos (by omega) n
      omega
    omega

lemma nat_digit_extract {q : Nat} (hq : 2 ≤ q) (N : Nat) (d : Nat → Nat)
    (m j : Nat)
    (hd : ∀ i, i ≤ m → d i < q)
    (hN : N = (Finset.range (m + 1)).sum (fun i => d i * q ^ (m - i)))
    (hj : j ≤ m) :
    (N / q ^ (m - j)) % q = d j := by
  classical
  set H := (Finset.range j).sum (fun i => d i * q ^ (j - i))
  set L := (Finset.Ico (j + 1) (m + 1)).sum (fun i => d i * q ^ (m - i))

  have hNdecomp : N = q ^ (m - j) * (H + d j) + L := by
    rw [hN]
    have h1 := Finset.sum_range_add_sum_Ico
      (fun i => d i * q ^ (m - i)) (by omega : j ≤ m + 1)
    have h2 : (Finset.Ico j (m + 1)).sum (fun i => d i * q ^ (m - i))
        = d j * q ^ (m - j) + L := by
      have h3 : Finset.Ico j (m + 1)
          = insert j (Finset.Ico (j + 1) (m + 1)) := by
        ext x
        simp [Finset.mem_Ico]
        omega
      rw [h3, Finset.sum_insert (by simp [Finset.mem_Ico])]
    have hH : (Finset.range j).sum (fun i => d i * q ^ (m - i))
        = q ^ (m - j) * H := by
      calc (Finset.range j).sum (fun i => d i * q ^ (m - i))
          = (Finset.range j).sum (fun i => q ^ (m - j) * (d i * q ^ (j - i))) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hij : i < j := Finset.mem_range.mp hi
            have : m - i = (m - j) + (j - i) := by omega
            rw [this, pow_add]
            ring
        _ = q ^ (m - j) * H := by
            simp only [H]
            rw [Finset.mul_sum]
    rw [← h1, h2, hH]
    ring

  have hL : L < q ^ (m - j) := by
    simp only [L]
    have hd' : ∀ i ∈ Finset.Ico (j + 1) (m + 1), d i ≤ q - 1 := by
      intro i hi
      have : d i < q := hd i (by
        simp only [Finset.mem_Ico] at hi
        omega)
      omega
    have hsub : (Finset.Ico (j + 1) (m + 1)).sum (fun i => d i * q ^ (m - i))
        ≤ (Finset.Ico (j + 1) (m + 1)).sum (fun i => (q - 1) * q ^ (m - i)) :=
      Finset.sum_le_sum (fun i hi => by
        have := hd' i hi
        nlinarith [pow_pos (by omega : 0 < q) (m - i)])
    have hreindex : (Finset.Ico (j + 1) (m + 1)).sum (fun i => (q - 1) * q ^ (m - i))
        = (q - 1) * (Finset.range (m - j)).sum (fun t => q ^ t) := by
      rw [← Finset.mul_sum]
      congr 1
      have hbij : (Finset.range (m - j)).sum (fun t => q ^ t)
          = (Finset.Ico (j + 1) (m + 1)).sum (fun i => q ^ (m - i)) := by
        apply Finset.sum_bij (fun t _ => m - t)
        · intro t ht
          simp only [Finset.mem_range] at ht
          simp only [Finset.mem_Ico]
          omega
        · intro t1 ht1 t2 ht2 h
          simp only [Finset.mem_range] at ht1 ht2
          omega
        · intro x hx
          use m - x
          simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
          constructor <;> omega
        · intro t ht
          congr 1
          simp only [Finset.mem_range] at ht
          omega
      exact hbij.symm
    have hgeo : (q - 1) * (Finset.range (m - j)).sum (fun t => q ^ t)
        = q ^ (m - j) - 1 := nat_geom_sum (by omega : 1 ≤ q)
    calc (Finset.Ico (j + 1) (m + 1)).sum (fun i => d i * q ^ (m - i))
        ≤ (Finset.Ico (j + 1) (m + 1)).sum (fun i => (q - 1) * q ^ (m - i)) := hsub
      _ = (q - 1) * (Finset.range (m - j)).sum (fun t => q ^ t) := hreindex
      _ = q ^ (m - j) - 1 := hgeo
      _ < q ^ (m - j) := by
          have : 0 < q ^ (m - j) := pow_pos (by omega) _
          omega

  have hpos : 0 < q ^ (m - j) := pow_pos (by omega) _
  have hdiv : N / q ^ (m - j) = H + d j := by
    apply Nat.le_antisymm
    · have : N < q ^ (m - j) * (H + d j + 1) := by
        rw [hNdecomp]
        nlinarith
      have := Nat.div_lt_of_lt_mul this
      omega
    · rw [Nat.le_div_iff_mul_le hpos]
      rw [hNdecomp]
      nlinarith
  rw [hdiv]

  have hqH : q ∣ H := by
    simp only [H]
    apply Finset.dvd_sum
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  rw [Nat.add_comm]
  rw [Nat.add_mod]
  rw [Nat.mod_eq_zero_of_dvd hqH]
  rw [Nat.mod_eq_of_lt (hd j hj)]
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt (hd j hj)

lemma claim3 {m q : Nat} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (h : (q + 1) ^ m < q ^ m + (m + 1) * q ^ (m - 1)) :
    Nat.choose m 2 < q := by
  have hbin : (q + 1) ^ m = (Finset.range (m + 1)).sum
      (fun j => Nat.choose m j * q ^ (m - j)) := by
    have h1 := add_pow 1 q m
    simp only [one_pow, one_mul, Nat.cast_id] at h1
    rw [add_comm (1 : ℕ) q] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsplit : (Finset.range (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
      = q ^ m + m * q ^ (m - 1)
        + (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
    have h1 : (Finset.range (m + 1))
        = (Finset.range 2) ∪ (Finset.Ico 2 (m + 1)) := by
      ext x
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    rw [h1, Finset.sum_union]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [Nat.choose_zero_right, Nat.choose_one_right]
      <;> ring
    · simp [Finset.disjoint_left]
      <;> omega
  have htail : Nat.choose m 2 * q ^ (m - 2)
      ≤ (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
    have hmem : 2 ∈ Finset.Ico 2 (m + 1) := by
      simp [Finset.mem_Ico]
      omega
    have hnonneg : ∀ j ∈ Finset.Ico 2 (m + 1),
        0 ≤ Nat.choose m j * q ^ (m - j) := by
      intro j hj
      positivity
    exact Finset.single_le_sum hnonneg hmem
  have hq2 : 0 < q ^ (m - 2) := pow_pos (by omega) _
  have hmain : Nat.choose m 2 * q ^ (m - 2) < q ^ (m - 1) := by
    nlinarith [h, hbin, hsplit, htail]
  have hpow : q ^ (m - 1) = q * q ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ, mul_comm]
  have h1 : Nat.choose m 2 * q ^ (m - 2) < q * q ^ (m - 2) := by
    nlinarith [hmain, hpow]
  exact (Nat.mul_lt_mul_right hq2).mp h1

lemma claim4 {m q : Nat} (hq : 2 ≤ q)
    (h : Nat.choose m 2 + m ≤ q) :
    (q + 1) ^ m < q ^ m + (m + 1) * q ^ (m - 1) := by
  rcases Nat.lt_trichotomy m 2 with hmlt | heq | hmt
  · interval_cases m
    · simp
    · simp
      <;> omega
  · have hm2 : m = 2 := by omega
    subst hm2
    simp [pow_two]
    nlinarith
  ·
    have hbin : (q + 1) ^ m = (Finset.range (m + 1)).sum
        (fun j => Nat.choose m j * q ^ (m - j)) := by
      have h1 := add_pow 1 q m
      simp only [one_pow, one_mul, Nat.cast_id] at h1
      rw [add_comm (1 : ℕ) q] at h1
      rw [h1]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hsplit : (Finset.range (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
        = q ^ m + m * q ^ (m - 1)
          + (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
      have h1 : (Finset.range (m + 1))
          = (Finset.range 2) ∪ (Finset.Ico 2 (m + 1)) := by
        ext x
        simp [Finset.mem_range, Finset.mem_Ico]
        omega
      rw [h1, Finset.sum_union]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp [Nat.choose_zero_right, Nat.choose_one_right]
        <;> ring
      · simp [Finset.disjoint_left]
        <;> omega

    have hratioN : ∀ j ∈ Finset.Ico 3 m,
        4 * (Nat.choose m (j + 1) * q ^ (m - (j + 1)))
          ≤ Nat.choose m j * q ^ (m - j) := by
      intro j hj
      have hj3 : 3 ≤ j := by simp [Finset.mem_Ico] at hj; omega
      have hjm : j < m := by simp [Finset.mem_Ico] at hj; omega
      have hrec : Nat.choose m (j + 1) * (j + 1) = Nat.choose m j * (m - j) :=
        Nat.choose_succ_right_eq m j
      have h4 : 4 * (m - j) ≤ q * (j + 1) := by
        have hj1 : 4 ≤ j + 1 := by omega
        have hqm : m ≤ q := by omega
        have h1 : 4 * (m - j) ≤ 4 * m := Nat.mul_le_mul_left 4 (by omega)
        have h2 : 4 * m ≤ m * (j + 1) := by nlinarith
        have h3 : m * (j + 1) ≤ q * (j + 1) := Nat.mul_le_mul_right _ hqm
        omega
      have hkey : 4 * (Nat.choose m (j + 1) * q ^ (m - (j + 1))) * (j + 1)
          ≤ Nat.choose m j * q ^ (m - j) * (j + 1) := by
        calc 4 * (Nat.choose m (j + 1) * q ^ (m - (j + 1))) * (j + 1)
            = 4 * (Nat.choose m (j + 1) * (j + 1)) * q ^ (m - (j + 1)) := by ring
          _ = 4 * (Nat.choose m j * (m - j)) * q ^ (m - (j + 1)) := by rw [hrec]
          _ = (Nat.choose m j * q ^ (m - (j + 1))) * (4 * (m - j)) := by ring
          _ ≤ (Nat.choose m j * q ^ (m - (j + 1))) * (q * (j + 1)) :=
              Nat.mul_le_mul_left _ h4
          _ = Nat.choose m j * q ^ (m - j) * (j + 1) := by
              have h5 : q ^ (m - j) = q * q ^ (m - (j + 1)) := by
                rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ, mul_comm]
              rw [h5]
              ring
      exact Nat.le_of_mul_le_mul_right hkey (by omega)

    have hsplit3 : (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
        = Nat.choose m 3 * q ^ (m - 3)
          + (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
      have hIco : Finset.Ico 3 (m + 1) = insert 3 (Finset.Ico 4 (m + 1)) := by
        ext x
        simp [Finset.mem_Ico]
        omega
      rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ico])]
    have hreindex : (Finset.Ico 3 m).sum (fun j =>
        Nat.choose m (j + 1) * q ^ (m - (j + 1)))
        = (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
      apply Finset.sum_bij (fun j' _ => j' + 1)
      · intro j' hj'
        simp only [Finset.mem_Ico] at hj' ⊢
        omega
      · intro j1 _ j2 _ h
        omega
      · intro x hx
        use x - 1
        simp only [Finset.mem_Ico] at hx ⊢
        constructor <;> omega
      · intro j' _
        rfl
    have htail4 : 4 * (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
        ≤ (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
      calc 4 * (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
          = 4 * (Finset.Ico 3 m).sum (fun j =>
              Nat.choose m (j + 1) * q ^ (m - (j + 1))) := by rw [← hreindex]
        _ = (Finset.Ico 3 m).sum (fun j =>
              4 * (Nat.choose m (j + 1) * q ^ (m - (j + 1)))) := by rw [Finset.mul_sum]
        _ ≤ (Finset.Ico 3 m).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
            apply Finset.sum_le_sum
            intro j hj
            exact hratioN j hj
        _ ≤ (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
            have hsplitS : (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
                = Nat.choose m m * q ^ (m - m)
                  + (Finset.Ico 3 m).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
              have hIco : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
                ext x
                simp [Finset.mem_Ico]
                omega
              rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ico])]
            omega
    have hS : 4 * ((Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)))
        ≤ 4 * (Nat.choose m 3 * q ^ (m - 3))
          + (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
      calc 4 * ((Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)))
          = 4 * (Nat.choose m 3 * q ^ (m - 3)
              + (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))) := by
              rw [hsplit3]
        _ = 4 * (Nat.choose m 3 * q ^ (m - 3))
            + 4 * (Finset.Ico 4 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by ring
        _ ≤ 4 * (Nat.choose m 3 * q ^ (m - 3))
            + (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) :=
            Nat.add_le_add_left htail4 _
    have hS' : 3 * ((Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)))
        ≤ 4 * (Nat.choose m 3 * q ^ (m - 3)) := by omega
    have hterm3 : 4 * (Nat.choose m 3 * q ^ (m - 3)) < 3 * m * q ^ (m - 2) := by
      have h1 : 4 * Nat.choose m 3 < 3 * m * q := by
        have h2 : Nat.choose m 3 * 3 = Nat.choose m 2 * (m - 2) := by
          have := Nat.choose_succ_right_eq m 2
          omega
        have h3 : Nat.choose m 2 ≤ q - m := by omega
        have h4 : 12 * Nat.choose m 3 ≤ 4 * ((q - m) * (m - 2)) := by
          have h5 : 12 * Nat.choose m 3 = 4 * (Nat.choose m 3 * 3) := by ring
          rw [h5, h2]
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h3)
        have h5 : 4 * ((q - m) * (m - 2)) < 9 * m * q := by
          have h6 : (q - m) * (m - 2) ≤ q * (m - 2) := Nat.mul_le_mul_right _ (by omega)
          have h7 : q * (m - 2) < q * m :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h8 : (q - m) * (m - 2) < q * m := by omega
          calc 4 * ((q - m) * (m - 2)) < 4 * (q * m) :=
              Nat.mul_lt_mul_of_pos_left h8 (by omega)
            _ ≤ 9 * m * q := by
              have h9 : 4 * (q * m) ≤ 9 * (q * m) := Nat.mul_le_mul_right _ (by omega)
              have h10 : 9 * (q * m) = 9 * m * q := by ring
              omega
        have h6 : 12 * Nat.choose m 3 < 9 * m * q := by omega
        have h7 : 3 * (4 * Nat.choose m 3) < 3 * (3 * m * q) := by
          rw [show 3 * (4 * Nat.choose m 3) = 12 * Nat.choose m 3 by ring,
              show 3 * (3 * m * q) = 9 * m * q by ring]
          exact h6
        exact Nat.lt_of_mul_lt_mul_left h7
      calc 4 * (Nat.choose m 3 * q ^ (m - 3))
          = (4 * Nat.choose m 3) * q ^ (m - 3) := by ring
        _ < (3 * m * q) * q ^ (m - 3) :=
            Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 3 * m * (q * q ^ (m - 3)) := by ring
        _ = 3 * m * q ^ (m - 2) := by
            rw [show m - 2 = (m - 3) + 1 by omega, pow_succ']
    have hfinal : (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
        < m * q ^ (m - 2) := by
      have h2 : 3 * ((Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)))
          < 3 * (m * q ^ (m - 2)) := by
        calc 3 * ((Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)))
            ≤ 4 * (Nat.choose m 3 * q ^ (m - 3)) := hS'
          _ < 3 * m * q ^ (m - 2) := hterm3
          _ = 3 * (m * q ^ (m - 2)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have hqle : (Nat.choose m 2 + m) * q ^ (m - 2) ≤ q * q ^ (m - 2) :=
      Nat.mul_le_mul_right _ h
    have hpow : q * q ^ (m - 2) = q ^ (m - 1) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have htail : (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
        < q ^ (m - 1) := by
      have h3 : Nat.choose m 2 ≤ q - m := by omega
      calc (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
          = Nat.choose m 2 * q ^ (m - 2)
            + (Finset.Ico 3 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
            have hIco : Finset.Ico 2 (m + 1) = insert 2 (Finset.Ico 3 (m + 1)) := by
              ext x
              simp [Finset.mem_Ico]
              omega
            rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ico])]
        _ < (q - m) * q ^ (m - 2) + m * q ^ (m - 2) := by
            apply Nat.add_lt_add_of_le_of_lt
            · exact Nat.mul_le_mul_right _ h3
            · exact hfinal
        _ = q * q ^ (m - 2) := by
            rw [← Nat.add_mul, show q - m + m = q by omega]
        _ = q ^ (m - 1) := hpow
    have hrw : q ^ m + (m + 1) * q ^ (m - 1)
        = q ^ m + m * q ^ (m - 1) + q ^ (m - 1) := by ring
    rw [hbin, hsplit, hrw]
    omega

lemma claim5 {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (A : Finset (Fin p)) (m : Nat)
    (hm : m = M.card) (hq2m : 2 ^ m < q)
    (j : Nat) (hj : j ≤ m) :
    (Finset.range (m + 1)).sum
        (fun i => Finset.card (F.powerset.filter (fun D => D.card = i ∧
          (∀ i' : Fin p, i' ∉ A → degT D i' % 2 = 0))) * q ^ (m - i))
      / q ^ (m - j) % q
      = Finset.card (F.powerset.filter (fun D => D.card = j ∧
          (∀ i' : Fin p, i' ∉ A → degT D i' % 2 = 0))) := by
  apply nat_digit_extract hq _ _ m j
  · intro i hi
    have hle : Finset.card (F.powerset.filter (fun D => D.card = i ∧
        (∀ i' : Fin p, i' ∉ A → degT D i' % 2 = 0))) ≤ 2 ^ m := by
      calc Finset.card (F.powerset.filter (fun D => D.card = i ∧
            (∀ i' : Fin p, i' ∉ A → degT D i' % 2 = 0)))
          ≤ Finset.card F.powerset := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ F.card := by rw [Finset.card_powerset]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by
          have : F.card ≤ M.card := Finset.card_le_card hF
          omega)
    omega
  · rfl
  · exact hj

lemma claim2 {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2) (m : Nat)
    (hm : m = M.card) :
    ((∀ F ⊆ M, ∀ A : Finset (Fin p),
      ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
          (fun X => q ^ (m - F.card) * F.prod (fun e =>
            if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1))
        / 2 ^ (p - A.card) / q ^ (m - 1) - q
      = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card)
      ↔ (q + 1) ^ m < q ^ m + (m + 1) * q ^ (m - 1)) := by
  constructor
  ·
    intro h
    have hspec := h M (fun _ h => h) (Finset.univ : Finset (Fin p))
    have hcard_univ : (Finset.univ : Finset (Fin p)).card = p := by
      rw [Finset.card_univ]
      simp
    have hspec' : (q + 1) ^ m / q ^ (m - 1) - q = m := by
      have h1 : (Finset.univ : Finset (Finset (Fin p))).filter
          (fun X => (Finset.univ : Finset (Fin p)) ⊆ X) = {Finset.univ} := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hX
          exact Finset.Subset.antisymm (Finset.subset_univ X) hX.2
        · intro hX
          rw [hX]
          exact ⟨Finset.mem_univ _, fun _ h => h⟩
      rw [h1] at hspec
      rw [Finset.sum_singleton] at hspec
      have h2 : M.prod (fun e => if (e.1 ∈ (Finset.univ : Finset (Fin p)) ↔
            e.2 ∈ (Finset.univ : Finset (Fin p))) then q + 1 else q - 1)
          = (q + 1) ^ M.card := by
        have : (fun e : Fin p × Fin p => if (e.1 ∈ (Finset.univ : Finset (Fin p)) ↔
              e.2 ∈ (Finset.univ : Finset (Fin p))) then q + 1 else q - 1)
            = fun _ => q + 1 := by
          ext e
          simp
        rw [this, Finset.prod_const]
      have h3 : q ^ (m - M.card) = 1 := by
        rw [show m - M.card = 0 by omega]
        simp
      have h4 : 2 ^ (p - (Finset.univ : Finset (Fin p)).card) = 1 := by
        rw [hcard_univ]
        simp
      have h5 : M.filter (fun e => e.1 ∈ (Finset.univ : Finset (Fin p)) ∧
            e.2 ∈ (Finset.univ : Finset (Fin p))) = M := by
        ext e
        simp
      rw [h2, h3, h4, h5] at hspec
      have h6 : M.card = m := by omega
      rw [h6] at hspec
      simp at hspec
      exact hspec
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hm1 : 1 ≤ m := by omega
      have hdiv : (q + 1) ^ m / q ^ (m - 1) = q + m := by
        by_contra hcontra
        have hlt : (q + 1) ^ m / q ^ (m - 1) < q := by
          by_contra hge
          have hge' : q ≤ (q + 1) ^ m / q ^ (m - 1) := by omega
          have : (q + 1) ^ m / q ^ (m - 1) = q + m := by omega
          contradiction
        have : (q + 1) ^ m / q ^ (m - 1) - q = 0 := by omega
        omega
      have hlt : (q + 1) ^ m < (q + m + 1) * q ^ (m - 1) := by
        by_contra hcontra
        push_neg at hcontra
        have h1 : q + m + 1 ≤ (q + 1) ^ m / q ^ (m - 1) :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr hcontra
        omega
      have hpow : (q + m + 1) * q ^ (m - 1) = q ^ m + (m + 1) * q ^ (m - 1) := by
        have h1 : q + m + 1 = q + (m + 1) := by omega
        rw [h1, Nat.add_mul]
        have h2 : q * q ^ (m - 1) = q ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hm1]
        rw [h2]
        <;> ring
      rw [hpow] at hlt
      exact hlt
  ·
    intro hgood F hF A
    by_cases hm0 : m = 0
    ·
      have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
      have hF0 : F = ∅ := by
        apply Finset.Subset.antisymm
        · rw [← hM0]
          exact hF
        · exact Finset.empty_subset _
      subst hF0
      have hn := norm_eq hq M hM (∅ : Finset (Fin p × Fin p))
        (Finset.empty_subset M) A m hm
      have hrw : (Finset.range (m + 1)).sum (fun j =>
          Finset.card ((∅ : Finset (Fin p × Fin p)).powerset.filter (fun D =>
            D.card = j ∧ (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
          = 1 := by
        rw [show m = 0 from hm0]
        have hrange : (Finset.range 1) = ({0} : Finset ℕ) := by
          ext x
          simp [Finset.mem_range]
        rw [hrange, Finset.sum_singleton]
        have hfil : ((∅ : Finset (Fin p × Fin p)).powerset.filter (fun D =>
            D.card = 0 ∧ (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
            = ({∅} : Finset (Finset (Fin p × Fin p))) := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨hD, h0, _⟩
            rw [Finset.card_eq_zero] at h0
            rw [h0]
          · rintro rfl
            exact ⟨Finset.empty_subset _, by simp [degT]⟩
        rw [hfil]
        simp [degT]
      rw [hn, hrw, hm0]
      have h1 : (1 : ℕ) / q ^ (0 - 1) = 1 := by simp
      rw [h1]
      simp
      omega
    ·
      have hm1 : 1 ≤ m := by omega
      have hn := norm_eq hq M hM F hF A m hm
      rw [hn]

      have hsplit : (Finset.range (m + 1)).sum (fun j =>
          Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
          = (Finset.card (F.powerset.filter (fun D => D.card = 0 ∧
              (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ m)
            + (Finset.card (F.powerset.filter (fun D => D.card = 1 ∧
              (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - 1))
            + (Finset.Ico 2 (m + 1)).sum (fun j =>
              Finset.card (F.powerset.filter (fun D => D.card = j ∧
                (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j)) := by
        have h1 : Finset.range (m + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Ico 2 (m + 1) := by
          ext x
          simp [Finset.mem_range, Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_union, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        · rfl
        · simp [Finset.disjoint_left, Finset.mem_Ico]
          <;> omega

      have hc0 : Finset.card (F.powerset.filter (fun D => D.card = 0 ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) = 1 := by
        have hfil : F.powerset.filter (fun D => D.card = 0 ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))
            = ({∅} : Finset (Finset (Fin p × Fin p))) := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · rintro ⟨hDF, h0, _⟩
            rw [Finset.card_eq_zero] at h0
            rw [h0]
          · rintro rfl
            exact ⟨Finset.empty_subset F, by simp [degT]⟩
        rw [hfil]
        simp

      have hc1 : Finset.card (F.powerset.filter (fun D => D.card = 1 ∧
          (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
          = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card := by
        have hbij : F.powerset.filter (fun D => D.card = 1 ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))
            = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).image
              (fun e => ({e} : Finset (Fin p × Fin p))) := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hDF, hcard, hpar⟩
            rw [Finset.card_eq_one] at hcard
            obtain ⟨e, he⟩ := hcard
            subst he
            have heF : e ∈ F := Finset.singleton_subset_iff.mp hDF
            have hdegE : ∀ k : Fin p,
                degT ({e} : Finset (Fin p × Fin p)) k =
                  if e.1 = k ∨ e.2 = k then 1 else 0 := by
              intro k
              simp only [degT]
              by_cases h : e.1 = k ∨ e.2 = k
              · have hfil : ({e} : Finset (Fin p × Fin p)).filter
                    (fun x => x.1 = k ∨ x.2 = k) = {e} := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hx, _⟩
                    exact hx
                  · rintro rfl
                    exact ⟨by simp, h⟩
                rw [hfil, if_pos h]
                simp
              · have hfil : ({e} : Finset (Fin p × Fin p)).filter
                    (fun x => x.1 = k ∨ x.2 = k) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro x hx hxe
                  have hxe' : x = e := by simpa using hx
                  rw [hxe'] at hxe
                  exact h hxe
                rw [hfil, if_neg h]
                simp
            have h2 : e.1 ∈ A := by
              by_contra h
              have hpar' := hpar e.1 h
              rw [hdegE] at hpar'
              simp at hpar'
            have h3 : e.2 ∈ A := by
              by_contra h
              have hpar' := hpar e.2 h
              rw [hdegE] at hpar'
              simp at hpar'
            exact ⟨e, ⟨heF, ⟨h2, h3⟩⟩, rfl⟩
          · rintro ⟨e, ⟨heF, hends⟩, rfl⟩
            constructor
            · exact Finset.singleton_subset_iff.mpr heF
            · constructor
              · simp
              · intro i hi
                have hdegE : ∀ k : Fin p,
                    degT ({e} : Finset (Fin p × Fin p)) k =
                      if e.1 = k ∨ e.2 = k then 1 else 0 := by
                  intro k
                  simp only [degT]
                  by_cases h : e.1 = k ∨ e.2 = k
                  · have hfil : ({e} : Finset (Fin p × Fin p)).filter
                        (fun x => x.1 = k ∨ x.2 = k) = {e} := by
                      ext x
                      simp only [Finset.mem_filter, Finset.mem_singleton]
                      constructor
                      · rintro ⟨hx, _⟩
                        exact hx
                      · rintro rfl
                        exact ⟨by simp, h⟩
                    rw [hfil, if_pos h]
                    simp
                  · have hfil : ({e} : Finset (Fin p × Fin p)).filter
                        (fun x => x.1 = k ∨ x.2 = k) = ∅ := by
                      rw [Finset.filter_eq_empty_iff]
                      intro x hx hxe
                      have hxe' : x = e := by simpa using hx
                      rw [hxe'] at hxe
                      exact h hxe
                    rw [hfil, if_neg h]
                    simp
                rw [hdegE]
                by_cases hcase : e.1 = i ∨ e.2 = i
                · rw [if_pos hcase]
                  rcases hcase with h | h
                  · subst h
                    exact absurd hends.1 hi
                  · subst h
                    exact absurd hends.2 hi
                · rw [if_neg hcase]
        rw [hbij]
        rw [Finset.card_image_of_injective _ Finset.singleton_injective]

      have hle : (Finset.Ico 2 (m + 1)).sum (fun j =>
          Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
          ≤ (Finset.Ico 2 (m + 1)).sum (fun j =>
            Nat.choose m j * q ^ (m - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have h1 : Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))
            ≤ Finset.card (F.powerset.filter (fun D => D.card = j)) :=
          Finset.card_le_card (by
            intro D hD
            simp only [Finset.mem_filter] at hD ⊢
            exact ⟨hD.1, hD.2.1⟩)
        have h2 : Finset.card (F.powerset.filter (fun D => D.card = j))
            = Nat.choose F.card j := by
          have hpf : F.powerset.filter (fun D => D.card = j)
              = Finset.powersetCard j F := by
            ext D
            simp [Finset.mem_powersetCard]
          rw [hpf, Finset.card_powersetCard]
        have h3 : Nat.choose F.card j ≤ Nat.choose m j :=
          Nat.choose_le_choose j (by
            have : F.card ≤ M.card := Finset.card_le_card hF
            omega)
        have h12 : Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) ≤ Nat.choose F.card j := by
          rw [← h2]
          exact h1
        exact Nat.mul_le_mul_right _ (h12.trans h3)
      have hbin : (q + 1) ^ m = (Finset.range (m + 1)).sum
          (fun j => Nat.choose m j * q ^ (m - j)) := by
        have h1 := add_pow 1 q m
        simp only [one_pow, one_mul, Nat.cast_id] at h1
        rw [add_comm (1 : ℕ) q] at h1
        rw [h1]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hsplit2 : (Finset.range (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j))
          = q ^ m + m * q ^ (m - 1)
            + (Finset.Ico 2 (m + 1)).sum (fun j => Nat.choose m j * q ^ (m - j)) := by
        have h1 : (Finset.range (m + 1))
            = (Finset.range 2) ∪ (Finset.Ico 2 (m + 1)) := by
          ext x
          simp [Finset.mem_range, Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_union]
        · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          simp [Nat.choose_zero_right, Nat.choose_one_right]
          <;> ring
        · simp [Finset.disjoint_left]
          <;> omega
      have hgood' : (Finset.Ico 2 (m + 1)).sum (fun j =>
          Nat.choose m j * q ^ (m - j)) < q ^ (m - 1) := by
        have hrw : q ^ m + (m + 1) * q ^ (m - 1)
            = q ^ m + m * q ^ (m - 1) + q ^ (m - 1) := by ring
        rw [hbin, hsplit2] at hgood
        rw [hrw] at hgood
        omega
      have htail : (Finset.Ico 2 (m + 1)).sum (fun j =>
          Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j)) < q ^ (m - 1) := by
        omega

      have hsum : (Finset.range (m + 1)).sum (fun j =>
          Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
          = (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) * q ^ (m - 1)
            + (Finset.Ico 2 (m + 1)).sum (fun j =>
              Finset.card (F.powerset.filter (fun D => D.card = j ∧
                (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j)) := by
        rw [hsplit, hc0, hc1]
        have hpow : q ^ m = q * q ^ (m - 1) := by
          have hne : m - 1 + 1 = m := Nat.sub_add_cancel hm1
          calc q ^ m = q ^ (m - 1 + 1) := by rw [hne]
            _ = q * q ^ (m - 1) := pow_succ' q (m - 1)
        rw [hpow]
        ring
      have hgoal : (Finset.range (m + 1)).sum (fun j =>
          Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
          / q ^ (m - 1) - q
          = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card := by
        have hpos : 0 < q ^ (m - 1) := pow_pos (by omega) _
        have h1 : (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) * q ^ (m - 1)
            ≤ (Finset.range (m + 1)).sum (fun j =>
              Finset.card (F.powerset.filter (fun D => D.card = j ∧
                (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j)) := by
          rw [hsum]
          exact Nat.le_add_right _ _
        have h2 : (Finset.range (m + 1)).sum (fun j =>
            Finset.card (F.powerset.filter (fun D => D.card = j ∧
              (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
            < (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card + 1) * q ^ (m - 1) := by
          rw [hsum]
          have h3 : (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) * q ^ (m - 1)
              + (Finset.Ico 2 (m + 1)).sum (fun j =>
                Finset.card (F.powerset.filter (fun D => D.card = j ∧
                  (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
              < (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) * q ^ (m - 1)
                + q ^ (m - 1) :=
            Nat.add_lt_add_left htail _
          have h4 : (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) * q ^ (m - 1)
              + q ^ (m - 1)
              = (q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card + 1) * q ^ (m - 1) := by
            ring
          omega
        have h3 : (Finset.range (m + 1)).sum (fun j =>
            Finset.card (F.powerset.filter (fun D => D.card = j ∧
              (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
            / q ^ (m - 1)
            = q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card := by
          have hge : q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card
              ≤ (Finset.range (m + 1)).sum (fun j =>
                Finset.card (F.powerset.filter (fun D => D.card = j ∧
                  (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
                / q ^ (m - 1) :=
            (Nat.le_div_iff_mul_le hpos).mpr h1
          have hlt : (Finset.range (m + 1)).sum (fun j =>
              Finset.card (F.powerset.filter (fun D => D.card = j ∧
                (∀ i : Fin p, i ∉ A → degT D i % 2 = 0))) * q ^ (m - j))
              / q ^ (m - 1) < q + (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card + 1 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
          omega
        omega
      exact hgoal

lemma claim1 {p q : Nat} (hq : 2 ≤ q)
    (M : Finset (Fin p × Fin p)) (hM : ∀ e ∈ M, e.1 < e.2)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (A : Finset (Fin p)) (m : Nat)
    (hm : m = M.card) :
    ((Finset.univ : Finset (Finset (Fin p))).filter (fun X => A ⊆ X)).sum
        (fun X => q ^ (m - F.card) * F.prod (fun e =>
          if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1))
      = 2 ^ (p - A.card) * (Finset.range (m + 1)).sum
          (fun j => (Finset.card (F.powerset.filter (fun D => D.card = j ∧
            (∀ i : Fin p, i ∉ A → degT D i % 2 = 0)))) * q ^ (m - j)) := by
  have hq1 : 1 ≤ q := by omega
  have hz := raw_int_eq hq M hM F hF A m hm
  exact_mod_cast hz

private lemma filter_to_classical {α : Type} (p : α → Prop) (s : Finset α)
    (d : DecidablePred p) :
    @Finset.filter α p d s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s := by
  apply Finset.ext; intro x; simp [Finset.mem_filter]

private lemma ite_to_classical {α : Type} (c : Prop) (a b : α) (d : Decidable c) :
    @ite α c d a b = @ite α c (Classical.propDecidable c) a b := by
  by_cases h : c <;> simp [h]

end PEqualNP.Outside.L_lib_1833

open PEqualNP.Outside.L_lib_1833

theorem PEqualNP.Outside.L_lib_1833 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (p q : Nat), 2 ≤ q →
  let V := Fin p
  let Mask := Finset V
  let Edge := V × V
  let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
  ∀ M : Finset Edge, M ⊆ E → M.Nonempty →
  let m := M.card
  let mass := fun (F : Finset Edge) (X : Mask) =>
    q^(m-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q+1 else q-1)
  let raw := fun (F : Finset Edge) (A : Mask) => (Finset.univ.filter (fun X => A ⊆ X)).sum (mass F)
  let norm := fun (F : Finset Edge) (A : Mask) => raw F A / 2^(p-A.card)
  let cnt := fun (F : Finset Edge) (A : Mask) (j : Nat) =>
    (F.powerset.filter (fun D => D.card = j ∧ ∀ i : V, i ∉ A →
      (D.filter (fun e => e.1 = i ∨ e.2 = i)).card % 2 = 0)).card
  let good := (q+1)^m < q^m + (m+1)*q^(m-1)
  (∀ F ⊆ M, ∀ A : Mask, raw F A =
    2^(p-A.card) * (Finset.range (m+1)).sum (fun j => cnt F A j * q^(m-j))) ∧
  ((∀ F ⊆ M, ∀ A : Mask,
    norm F A / q^(m-1) - q = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) ↔ good) ∧
  (2 ≤ m → good → Nat.choose m 2 < q) ∧
  (Nat.choose m 2 + m ≤ q → good) ∧
  (2^m < q → ∀ F ⊆ M, ∀ (A : Mask) (j : Nat), j ≤ m →
    (norm F A / q^(m-j)) % q = cnt F A j) := by
  intro p q hq
  dsimp only
  intro M hM hne
  have hM' : ∀ e ∈ M, e.1 < e.2 := by
    intro e he
    simpa using hM he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F hF A
    have h := claim1 hq M hM' F hF A M.card rfl
    simp [filter_to_classical, ite_to_classical, degT] at h ⊢
    exact h
  · have h := claim2 hq M hM' M.card rfl
    simp [filter_to_classical, ite_to_classical, degT] at h ⊢
    exact h
  · intro hm hgood
    exact claim3 hq hm hgood
  · intro h
    exact claim4 hq h
  · intro hq2m F hF A j hj
    have h := claim5 hq M hM' F hF A M.card rfl hq2m j hj
    have hn := norm_eq hq M hM' F hF A M.card rfl
    simp [filter_to_classical, ite_to_classical, degT] at h hn ⊢
    rw [hn]
    exact h
