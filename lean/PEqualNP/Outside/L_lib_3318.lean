import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3318

open Finset

def Mono {q : Nat} (c : Fin q → Fin q) : Prop := ∀ i j, c i = c j

theorem no_avoid_iff {q : Nat} (hq : 0 < q) (c : Fin q → Fin q) :
    (¬ ∃ g : Fin q → Fin q, Function.Injective g ∧ ∀ i, g i ≠ c i) ↔ Mono c := by
  classical
  constructor
  · intro h
    let C : Fin q → Finset (Fin q) := fun i => univ.erase (c i)
    have hC : ∀ i, (C i).card = q - 1 := by intro i; simp [C]
    obtain ⟨K, hK⟩ : ∃ K : Finset (Fin q), (K.biUnion C).card < K.card := by
      by_contra hn
      push Not at hn
      obtain ⟨g, hg, hgc⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' C).1 hn
      exact h ⟨g, hg, fun i => (mem_erase.mp (hgc i)).1⟩
    have hKa : K.card ≤ q := by simpa using card_le_univ K
    obtain ⟨i0, hi0⟩ : K.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at hK
    have h1 := card_le_card (subset_biUnion_of_mem C hi0)
    have h2 := hC i0
    have hKu : K = univ := eq_univ_of_card K (by simp; omega)
    have hCeq : ∀ i, C i = K.biUnion C := fun i =>
      eq_of_subset_of_card_le (subset_biUnion_of_mem C (by simp [hKu])) (by have := hC i; omega)
    intro i j
    by_contra hij
    have hm : c i ∈ C j := by simp [C, hij]
    rw [hCeq j, ← hCeq i] at hm
    simpa [C] using hm
  · intro hm ⟨g, hg, hgc⟩
    let z : Fin q := ⟨0, hq⟩
    obtain ⟨i, hi⟩ := (Finite.surjective_of_injective hg) (c z)
    exact hgc i (hi.trans (hm z i))

def Table {q s : Nat} (D : Finset (Fin q → Fin s)) : Prop :=
  ∃ f : Fin q → Fin s → Fin q, ∀ x, x ∈ D ↔ Mono (fun i => f i (x i))

def Accepts {q s : Nat} (t : Nat) (H : SimpleGraph ((Fin q × Fin s) ⊕ Fin t))
    (F : Finset (Fin q → Fin s)) : Prop :=
  ∃ c : ((Fin q × Fin s) ⊕ Fin t) → Fin q,
    (∀ v w, H.Adj v w → c v ≠ c w) ∧
    ∀ y ∈ F, ∃ g : Fin q → Fin q, Function.Injective g ∧
      ∀ i, g i ≠ c (Sum.inl (i, y i))

theorem probe_to_table {q s : Nat} (hq : 0 < q) (D : Finset (Fin q → Fin s))
    (hp : ∃ t H, ∀ F, Accepts t H F ↔ Disjoint F D) : Table D := by
  classical
  obtain ⟨t,H,hH⟩ := hp
  obtain ⟨c,hc,hF⟩ := (hH Dᶜ).2 (disjoint_compl_left)
  refine ⟨fun i u => c (Sum.inl (i,u)), fun x => ?_⟩
  constructor
  · intro hx
    apply (no_avoid_iff hq _).1
    intro havoid
    have ha : Accepts t H {x} := ⟨c,hc,by simpa using havoid⟩
    exact (Finset.disjoint_left.mp ((hH {x}).1 ha)) (by simp) hx
  · intro hm
    by_contra hx
    exact (no_avoid_iff hq _).2 hm (hF x (mem_compl.mpr hx))

def pinLabel {q s : Nat} (f : Fin q → Fin s → Fin q) :
    ((Fin q × Fin s) ⊕ Fin q) → Fin q := Sum.elim (fun p => f p.1 p.2) id

def pinGraph {q s : Nat} (f : Fin q → Fin s → Fin q) :
    SimpleGraph ((Fin q × Fin s) ⊕ Fin q) where
  Adj a b := pinLabel f a ≠ pinLabel f b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem pin_proper {q s : Nat} (f : Fin q → Fin s → Fin q) :
    ∀ a b, (pinGraph f).Adj a b → pinLabel f a ≠ pinLabel f b := fun _ _ h => h

theorem pin_colors {q s : Nat} (f : Fin q → Fin s → Fin q)
    (c : ((Fin q × Fin s) ⊕ Fin q) → Fin q)
    (hc : ∀ a b, (pinGraph f).Adj a b → c a ≠ c b) :
    Function.Injective (fun a => c (Sum.inr a)) ∧
      ∀ a, c a = c (Sum.inr (pinLabel f a)) := by
  have hinj : Function.Injective (fun a => c (Sum.inr a)) := by
    intro a b hab
    by_contra hn
    exact hc (Sum.inr a) (Sum.inr b) hn hab
  refine ⟨hinj, fun a => ?_⟩
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective hinj) (c a)
  have he : pinLabel f a = b := by
    by_contra hn
    exact hc a (Sum.inr b) hn hb.symm
  simpa [he] using hb.symm

theorem table_to_probe {q s : Nat} (hq : 0 < q) (D : Finset (Fin q → Fin s))
    (ht : Table D) : ∃ t H, ∀ F, Accepts t H F ↔ Disjoint F D := by
  classical
  obtain ⟨f,hf⟩ := ht
  refine ⟨q,pinGraph f, fun F => ?_⟩
  constructor
  · rintro ⟨c,hc,hF⟩
    obtain ⟨hi,he⟩ := pin_colors f c hc
    apply Finset.disjoint_left.mpr
    intro x hx hd
    apply (no_avoid_iff hq _).2 ?_ (hF x hx)
    intro i j
    change c (Sum.inl (i,x i)) = c (Sum.inl (j,x j))
    rw [he (Sum.inl (i,x i)),he (Sum.inl (j,x j))]
    exact congrArg (fun a => c (Sum.inr a)) ((hf x).1 hd i j)
  · intro hd
    refine ⟨pinLabel f,pin_proper f,fun x hx => ?_⟩
    by_contra hn
    have hm := (no_avoid_iff hq _).1 hn
    exact Finset.disjoint_left.mp hd hx ((hf x).2 hm)


def Boxes {q s : Nat} (D : Finset (Fin q → Fin s)) : Prop :=
  ∃ k : Nat, k ≤ q ∧ ∃ B : Fin k → Fin q → Finset (Fin s),
    (∀ j i, (B j i).Nonempty) ∧
    (∀ j l, j ≠ l → ∀ i, Disjoint (B j i) (B l i)) ∧
    (∀ x, x ∈ D ↔ ∃ j, ∀ i, x i ∈ B j i) ∧
    (k = q → ∀ i u, ∃ j, u ∈ B j i) ∧
    (k + 1 = q → ∃ i, ∀ u, ∃ j, u ∈ B j i)

theorem table_to_boxes {q s : Nat} (hq : 0 < q) (D : Finset (Fin q → Fin s))
    (ht : Table D) : Boxes D := by
  classical
  obtain ⟨f,hf⟩ := ht
  let J : Finset (Fin q) := univ.filter (fun a => ∀ i, ∃ u, f i u = a)
  let e : J ≃ Fin J.card := J.equivFin
  let B : Fin J.card → Fin q → Finset (Fin s) :=
    fun j i => univ.filter (fun u => f i u = (e.symm j).val)
  have memJ : ∀ a, a ∈ J ↔ ∀ i, ∃ u, f i u = a := by simp [J]
  have memB : ∀ j i u, u ∈ B j i ↔ f i u = (e.symm j).val := by simp [B]
  have inBox : ∀ i u, (∃ j, u ∈ B j i) ↔ f i u ∈ J := by
    intro i u
    constructor
    · rintro ⟨j,hj⟩
      rw [(memB j i u).1 hj]
      exact (e.symm j).property
    · intro h
      refine ⟨e ⟨f i u,h⟩, ?_⟩
      rw [memB]
      simp
  refine ⟨J.card,by simpa using card_le_univ J,B,?_,?_,?_,?_,?_⟩
  · intro j i
    obtain ⟨u,hu⟩ := (memJ _).1 (e.symm j).property i
    exact ⟨u,(memB j i u).2 hu⟩
  · intro j l hne i
    apply Finset.disjoint_left.mpr
    intro u hj hl
    have he : (e.symm j).val = (e.symm l).val := ((memB j i u).1 hj).symm.trans ((memB l i u).1 hl)
    exact hne (e.symm.injective (Subtype.ext he))
  · intro x
    rw [hf x]
    constructor
    · intro hm
      let i0 : Fin q := ⟨0,hq⟩
      have hJ : f i0 (x i0) ∈ J := (memJ _).2 (fun i => ⟨x i, hm i i0⟩)
      refine ⟨e ⟨f i0 (x i0),hJ⟩,fun i => ?_⟩
      rw [memB]
      simpa using hm i i0
    · rintro ⟨j,hj⟩ i l
      exact ((memB j i (x i)).1 (hj i)).trans ((memB j l (x l)).1 (hj l)).symm
  · intro hcard i u
    apply (inBox i u).2
    have hJ : J = univ := eq_univ_of_card J (by simpa using hcard)
    simp [hJ]
  · intro hcard
    have hc : Jᶜ.card = 1 := by rw [card_compl]; simp only [Fintype.card_fin]; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    have han : a ∉ J := mem_compl.mp (by rw [ha]; simp)
    have han' : ¬ ∀ i, ∃ u, f i u = a := by simpa only [memJ] using han
    push Not at han'
    obtain ⟨i,hi⟩ := han'
    refine ⟨i,fun u => (inBox i u).2 ?_⟩
    by_contra hnu
    have hfa : f i u = a := by
      have hh := mem_compl.mpr hnu
      rw [ha] at hh
      exact mem_singleton.mp hh
    exact hi u hfa


theorem boxes_to_table {q s : Nat} (hq : 3 ≤ q) (D : Finset (Fin q → Fin s))
    (hb : Boxes D) : Table D := by
  classical
  obtain ⟨k,hk,B,hne,hdis,hD,hfull,hone⟩ := hb
  have unique : ∀ j l i u, u ∈ B j i → u ∈ B l i → j = l := by
    intro j l i u hj hl
    by_contra hn
    exact Finset.disjoint_left.mp (hdis j l hn i) hj hl
  let has : Fin q → Fin s → Prop := fun i u => ∃ j, u ∈ B j i
  let raw : Fin q → Fin s → Nat := fun i u =>
    if h : has i u then (Classical.choose h).val
    else if k + 1 < q ∧ i.val ≠ 0 then k + 1 else k
  have raw_hit : ∀ j i u, u ∈ B j i → raw i u = j.val := by
    intro j i u hj
    have hh : has i u := ⟨j,hj⟩
    simp only [raw,dif_pos hh]
    exact congrArg Fin.val (unique _ j i u (Classical.choose_spec hh) hj)
  have raw_miss : ∀ i u, ¬ has i u → raw i u = if k+1<q ∧ i.val ≠ 0 then k+1 else k := by
    intro i u h; simp [raw,h]
  have raw_lt : ∀ i u, raw i u < q := by
    intro i u
    by_cases h : has i u
    · obtain ⟨j,hj⟩ := h
      rw [raw_hit j i u hj]
      exact lt_of_lt_of_le j.isLt hk
    · rw [raw_miss i u h]
      have hlt : k < q := by
        by_contra hn
        have he : k = q := by omega
        exact h (hfull he i u)
      split_ifs with hh
      · exact hh.1
      · exact hlt
  let f : Fin q → Fin s → Fin q := fun i u => ⟨raw i u,raw_lt i u⟩
  have f_hit : ∀ j i u, u ∈ B j i → (f i u).val = j.val := raw_hit
  have f_miss : ∀ i u, ¬ has i u → (f i u).val = if k+1<q ∧ i.val ≠ 0 then k+1 else k := raw_miss
  refine ⟨f,fun x => ?_⟩
  rw [hD x]
  constructor
  · rintro ⟨j,hj⟩ i l
    apply Fin.ext
    exact (f_hit j i (x i) (hj i)).trans (f_hit j l (x l) (hj l)).symm
  · intro hm
    have hex : ∃ i j, x i ∈ B j i := by
      by_contra hn
      have miss : ∀ i, ¬ has i (x i) := by
        intro i ⟨j,hj⟩
        exact hn ⟨i,j,hj⟩
      have hnotfull : k ≠ q := by
        intro he
        exact miss ⟨0,by omega⟩ (hfull he _ _)
      have hnotone : k+1 ≠ q := by
        intro he
        obtain ⟨i,hi⟩ := hone he
        exact miss i (hi (x i))
      have htw : k+1 < q := by omega
      let i0 : Fin q := ⟨0,by omega⟩
      let i1 : Fin q := ⟨1,by omega⟩
      have hh := congrArg Fin.val (hm i0 i1)
      rw [f_miss i0 (x i0) (miss i0),f_miss i1 (x i1) (miss i1)] at hh
      simp [i0,i1,htw] at hh
    obtain ⟨i0,j,hj⟩ := hex
    refine ⟨j,fun i => ?_⟩
    have hh : has i (x i) := by
      by_contra hn
      have he := congrArg Fin.val (hm i i0)
      rw [f_miss i (x i) hn,f_hit j i0 (x i0) hj] at he
      have := j.isLt
      split_ifs at he <;> omega
    obtain ⟨l,hl⟩ := hh
    have he := congrArg Fin.val (hm i i0)
    rw [f_hit l i (x i) hl,f_hit j i0 (x i0) hj] at he
    have hjl : l = j := Fin.ext he
    simpa [hjl] using hl

end PEqualNP.Outside.L_lib_3318

theorem PEqualNP.Outside.L_lib_3318 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q s : Nat, 3 ≤ q → 1 ≤ s →
  let T := Fin q × Fin s
  let A := Fin q → Fin s
  let accepts := fun (t : Nat) (H : SimpleGraph (T ⊕ Fin t)) (F : Finset A) =>
    ∃ c : (T ⊕ Fin t) → Fin q,
      (∀ v w, H.Adj v w → c v ≠ c w) ∧
      ∀ y ∈ F, ∃ g : Fin q → Fin q, Function.Injective g ∧
        ∀ i, g i ≠ c (Sum.inl (i, y i))
  ∀ D : Finset A,
    (∃ t : Nat, ∃ H : SimpleGraph (T ⊕ Fin t),
      ∀ F : Finset A, accepts t H F ↔ Disjoint F D) ↔
    ∃ k : Nat, k ≤ q ∧ ∃ B : Fin k → Fin q → Finset (Fin s),
      (∀ j i, (B j i).Nonempty) ∧
      (∀ j l, j ≠ l → ∀ i, Disjoint (B j i) (B l i)) ∧
      (∀ x : A, x ∈ D ↔ ∃ j, ∀ i, x i ∈ B j i) ∧
      (k = q → ∀ i, ∀ u : Fin s, ∃ j, u ∈ B j i) ∧
      (k + 1 = q → ∃ i, ∀ u : Fin s, ∃ j, u ∈ B j i) := by
  intro q s hq hs T A accepts D
  change (∃ t H, ∀ F, PEqualNP.Outside.L_lib_3318.Accepts t H F ↔ Disjoint F D) ↔
    PEqualNP.Outside.L_lib_3318.Boxes D
  constructor
  · intro h
    exact PEqualNP.Outside.L_lib_3318.table_to_boxes (by omega) D
      (PEqualNP.Outside.L_lib_3318.probe_to_table (by omega) D h)
  · intro h
    exact PEqualNP.Outside.L_lib_3318.table_to_probe (by omega) D
      (PEqualNP.Outside.L_lib_3318.boxes_to_table hq D h)
