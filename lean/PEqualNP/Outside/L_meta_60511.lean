import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60511
namespace Aux
open scoped Classical
open GraphInversionSeeds GraphSampleDistance

abbrev Word (n : ℕ) := Finset (Fin n)
def lowSet (C : Word n) := Finset.univ.filter (fun x : Word n => Disjoint x C)
noncomputable def overlap (C : Word n) (w : Word n → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
noncomputable def fullGap (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
def valid (D : Nat) (w : Word n → Nat) :=
  ∀ lost : Word n → Nat, (∑x,lost x)<D → keeps (Finset.univ.filter (fun x => lost x<w x)) (∅ : Finset (Edge n)) (id : Fin n → Fin n)

theorem partId : GraphPriceCalibration.classes (∅ : Finset (Edge n)) (id : Fin n → Fin n) := by
  intro V; simp

theorem blockId (j : Fin n) : Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
  ext i; simp

theorem fullCriterion (w : Word n → Nat) (D : Nat) :
    valid D w ↔ (∀ j : Fin n, D≤overlap {j} w) ∧
    (∀ f∈target (∅ : Finset (Edge n)),∀g∈target (∅ : Finset (Edge n)),f≠g → D≤fullGap w (asWord f) (asWord g)) ∧
    ∀ f∈target (∅ : Finset (Edge n)),∀g∈raw (∅ : Finset (Edge n)),D≤fullGap w (asWord f) (asWord g) := by
  classical
  cases D with
  | zero => simp [valid]
  | succ d =>
    let A := Finset.univ.filter (fun x => 0<w x)
    have mem (x) : x∈A ↔ 0<w x := by simp [A]
    let gap (f g : F n) := (A.filter (fun x => asWord f x≠asWord g x)).sum w
    have h := GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp) partId A w d
      (fun x hx => (mem x).mp hx)
    change (∀ lost : Word n → Nat, A.sum lost≤d → keeps (A.filter (fun x => lost x<w x)) ∅ id) ↔
      (∀ j,d<(A.filter (fun x => Disjoint x (Finset.univ.filter (fun i : Fin n => id i = j)) ∧
          x∪(Finset.univ.filter (fun i : Fin n => id i = j))∈A)).sum
        (fun x => min (w x) (w (x∪(Finset.univ.filter (fun i : Fin n => id i = j)))))) ∧
      (∀f∈target ∅,∀g∈target ∅,f≠g → d<gap f g) ∧ ∀f∈target ∅,∀g∈raw ∅,d<gap f g at h
    simp only [blockId] at h
    have geq (f g) : gap f g=fullGap w (asWord f) (asWord g) := by
      simp only [gap,fullGap,A,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · simp [hx]
      · have z : w x=0 := by omega
        simp [z]
    have oeq (j : Fin n) : (A.filter (fun x => Disjoint x {j} ∧ x∪{j}∈A)).sum
        (fun x => min (w x) (w (x∪{j}))) = overlap {j} w := by
      simp only [mem,A,overlap,lowSet,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      have u : x ∪ {j} = insert j x := by ext a; simp [or_comm]
      rw [u]
      by_cases hj : j ∈ x <;> by_cases hx : 0 < w x <;> by_cases hy : 0 < w (insert j x) <;>
        simp_all <;> omega
    simp only [oeq,geq] at h
    apply Iff.trans _ h
    constructor
    · intro good lost cost
      let cut (x : Word n) := if x∈A then lost x else 0
      have bill : (∑x,cut x)=A.sum lost := by
        simp only [cut,←Finset.sum_filter]
        congr 1;ext x;simp
      have same : Finset.univ.filter (fun x => cut x<w x) = A.filter (fun x => lost x<w x) := by
        ext x;by_cases hx : x∈A
        · simp [cut,hx]
        · have z : w x=0 := by have := (mem x).not.mp hx;omega
          simp [cut,hx,z]
      rw [←same];exact good cut (by omega)
    · intro good lost cost
      have bill : A.sum lost≤∑x,lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have same : A.filter (fun x => lost x<w x)=Finset.univ.filter (fun x => lost x<w x) := by
        ext x;simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem];omega
      rw [←same];exact good lost (by omega)

open scoped Classical
open GraphInversionSeeds GraphSampleDistance

def tog (t : Fin n) (x : Word n) : Word n := if t ∈ x then x.erase t else insert t x

theorem mem_tog (t a : Fin n) (x : Word n) : a ∈ tog t x ↔ (a ∈ x ↔ a ≠ t) := by
  unfold tog; by_cases h : t ∈ x <;> by_cases e : a = t <;> simp_all

theorem tog_tog (t : Fin n) (x : Word n) : tog t (tog t x) = x := by
  ext a; simp only [mem_tog]; tauto

theorem tog_comm (t i : Fin n) (x : Word n) : tog t (tog i x) = tog i (tog t x) := by
  ext a; simp only [mem_tog]; tauto

theorem tog_self (t : Fin n) (x : Word n) : t ∈ tog t x ↔ t ∉ x := by
  simp [mem_tog]

theorem tog_ne {t a : Fin n} (h : a ≠ t) (x : Word n) : a ∈ tog t x ↔ a ∈ x := by
  simp [mem_tog, h]

theorem tog_ins {t : Fin n} {x : Word n} (h : t ∉ x) : tog t x = insert t x := by
  simp [tog, h]

theorem pairSum (t : Fin n) (U : Finset (Word n)) (cl : ∀ x, x ∈ U ↔ tog t x ∈ U) (g : Word n → ℕ) :
    U.sum g = (U.filter (fun x => t ∉ x)).sum (fun x => g x + g (tog t x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not U (fun x => t ∉ x) g]
  congr 1
  apply Finset.sum_nbij' (tog t) (tog t)
  · intro x hx
    simp only [Finset.mem_filter, not_not] at hx ⊢
    exact ⟨(cl x).mp hx.1, by rw [tog_self]; exact not_not.mpr hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, not_not] at hx ⊢
    exact ⟨(cl x).mp hx.1, (tog_self t x).mpr hx.2⟩
  · intro x _; exact tog_tog t x
  · intro x _; exact tog_tog t x
  · intro x _; rw [tog_tog]

section pairs
variable (b : Fin n) (s : ℕ) (w : Word n → ℕ)

noncomputable def M (x : Word n) := min (w x) (w (tog b x))
noncomputable def S := (Finset.univ.filter (fun x : Word n => b ∉ x)).sum (M b w)

variable {b s w}

theorem overlapB : overlap {b} w = S b w := by
  unfold overlap lowSet S M
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  have hb : b ∉ x := by simpa using hx
  rw [tog_ins hb]; congr 2; ext a; simp [or_comm]

theorem twiceM (hw : ∀ x, w x + w (tog b x) = s) (x : Word n) : 2 * M b w x ≤ s := by
  have := hw x; unfold M; omega

theorem gapOne (_hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop) (cov : ∀ x, Q x ∨ Q (tog b x)) :
    S b w ≤ (Finset.univ.filter Q).sum w := by
  rw [Finset.sum_filter, pairSum b Finset.univ (by simp)]
  apply Finset.sum_le_sum; intro x _
  unfold M
  rcases cov x with q | q
  · have : min (w x) (w (tog b x)) ≤ w x := min_le_left _ _
    by_cases q' : Q (tog b x) <;> simp [q, q'] <;> omega
  · have : min (w x) (w (tog b x)) ≤ w (tog b x) := min_le_right _ _
    by_cases q' : Q x <;> simp [q, q'] <;> omega

theorem gapClosed (hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop)
    (cl : ∀ x, Q x ↔ Q (tog b x)) (t : Fin n) (tb : t ≠ b) (flip : ∀ x, Q x ↔ ¬ Q (tog t x)) :
    S b w ≤ (Finset.univ.filter Q).sum w := by
  let V := Finset.univ.filter (fun x : Word n => b ∉ x)
  have clV : ∀ x, x ∈ V ↔ tog t x ∈ V := by intro x; simp [V, tog_ne tb.symm]
  have lhs : (Finset.univ.filter Q).sum w = (V.filter (fun x => t ∉ x)).sum (fun _ => s) := by
    rw [Finset.sum_filter, pairSum b Finset.univ (by simp)]
    have step : ∀ x ∈ Finset.univ.filter (fun x : Word n => b ∉ x),
        ((if Q x then w x else 0) + if Q (tog b x) then w (tog b x) else 0) = if Q x then s else 0 := by
      intro x _; have := hw x; by_cases q : Q x <;> simp [q, ← cl x] <;> omega
    rw [Finset.sum_congr rfl step]
    change V.sum (fun x => if Q x then s else 0) = _
    rw [pairSum t V clV]
    apply Finset.sum_congr rfl; intro x _
    by_cases q : Q x
    · have q' : ¬ Q (tog t x) := (flip x).mp q
      simp only [q, q', ite_true, ite_false, add_zero]
    · have q' : Q (tog t x) := by by_contra h; exact q ((flip x).mpr h)
      simp only [q, q', ite_true, ite_false, zero_add]
  rw [lhs]
  unfold S; change V.sum (M b w) ≤ _
  rw [pairSum t V clV]
  apply Finset.sum_le_sum; intro x _
  have h1 := twiceM hw x; have h2 := twiceM hw (tog t x); omega

theorem overlapOther (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) (ib : i ≠ b) :
    S b w ≤ overlap {i} w := by
  let U := Finset.univ.filter (fun x : Word n => i ∉ x)
  let V := Finset.univ.filter (fun x : Word n => b ∉ x)
  have ov : overlap {i} w = U.sum (fun x => min (w x) (w (tog i x))) := by
    unfold overlap lowSet
    apply Finset.sum_congr (by ext x; simp [U])
    intro x hx
    have hi : i ∉ x := by simpa [U] using hx
    rw [tog_ins hi]; congr 2; ext a; simp [or_comm]
  have clU : ∀ x, x ∈ U ↔ tog b x ∈ U := by intro x; simp [U, tog_ne ib]
  have clV : ∀ x, x ∈ V ↔ tog i x ∈ V := by intro x; simp [V, tog_ne ib.symm]
  rw [ov, pairSum b U clU]
  unfold S; change V.sum (M b w) ≤ _
  rw [pairSum i V clV]
  have same : V.filter (fun x => i ∉ x) = U.filter (fun x => b ∉ x) := by
    ext x; simp [U, V, and_comm]
  rw [same]
  apply Finset.sum_le_sum; intro x _
  unfold M
  have e1 := hw x; have e2 := hw (tog i x)
  rw [tog_comm i b x]
  omega

end pairs
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
section gaps
variable {b : Fin n} {s : ℕ} {w : Word n → ℕ}

theorem gapNotMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => i ∉ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∉ x) ∨ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∉ x) ↔ (i ∉ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∉ x) ↔ ¬ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => i ∈ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x) ∨ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∈ x) ↔ (i ∈ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∈ x) ↔ ¬ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapDiff (hw : ∀ x, w x + w (tog b x) = s) (i j : Fin n) (ij : i ≠ j) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∉ x))).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ∨ (i ∈ tog i x ↔ j ∉ tog i x) := fun x => by
      rw [tog_self, tog_ne (Ne.symm ij)]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · by_cases jb : j = b
    · subst jb
      have cov : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ∨ (i ∈ tog j x ↔ j ∉ tog j x) := fun x => by
        rw [tog_self, tog_ne ij]; tauto
      convert gapOne hw _ cov using 2 <;> (ext; simp)
    · have cl : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ↔ (i ∈ tog b x ↔ j ∉ tog b x) := fun x => by
        rw [tog_ne ib, tog_ne jb]
      have fl : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ↔ ¬ (i ∈ tog i x ↔ j ∉ tog i x) := fun x => by
        rw [tog_self, tog_ne (Ne.symm ij)]; tauto
      convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapSame (hw : ∀ x, w x + w (tog b x) = s) (i j : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∈ x))).sum w := by
  by_cases ij : i = j
  · subst ij
    have cov : ∀ x : Word n, (i ∈ x ↔ i ∈ x) ∨ (i ∈ tog b x ↔ i ∈ tog b x) := fun x => Or.inl Iff.rfl
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ∨ (i ∈ tog i x ↔ j ∈ tog i x) := fun x => by
      rw [tog_self, tog_ne (Ne.symm ij)]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · by_cases jb : j = b
    · subst jb
      have cov : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ∨ (i ∈ tog j x ↔ j ∈ tog j x) := fun x => by
        rw [tog_self, tog_ne ij]; tauto
      convert gapOne hw _ cov using 2 <;> (ext; simp)
    · have cl : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ↔ (i ∈ tog b x ↔ j ∈ tog b x) := fun x => by
        rw [tog_ne ib, tog_ne jb]
      have fl : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ↔ ¬ (i ∈ tog i x ↔ j ∈ tog i x) := fun x => by
        rw [tog_self, tog_ne (Ne.symm ij)]; tauto
      convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapEq (w : Word n → ℕ) (f g : Word n → Bool) (Q : Word n → Prop) (h : ∀ x, f x ≠ g x ↔ Q x) :
    fullGap w f g = (Finset.univ.filter Q).sum w := by
  unfold fullGap; congr 1; ext x; simp [h x]

theorem validIff (hw : ∀ x, w x + w (tog b x) = s) (D : ℕ) : valid D w ↔ D ≤ S b w := by
  rw [fullCriterion]
  constructor
  · rintro ⟨ov, -, -⟩; have := ov b; rwa [overlapB] at this
  · intro hD
    refine ⟨?_, ?_, ?_⟩
    · intro j; by_cases jb : j = b
      · subst jb; rw [overlapB]; exact hD
      · exact hD.trans (overlapOther hw j jb)
    · intro f hf g hg ne
      simp only [target, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
        true_and] at hf hg
      obtain ⟨i, rfl⟩ := hf; obtain ⟨j, rfl⟩ := hg
      have ij : i ≠ j := fun h => ne (h ▸ rfl)
      refine hD.trans ((gapDiff hw i j ij).trans (le_of_eq ?_))
      unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> by_cases c : j ∈ x <;> simp [asWord, a, c]
    · intro f hf g hg
      simp only [target, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      simp only [raw, Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with (rfl | rfl) | ⟨j, rfl⟩
      · refine hD.trans ((gapNotMem hw i).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> simp [asWord, a]
      · refine hD.trans ((gapMem hw i).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> simp [asWord, a]
      · refine hD.trans ((gapSame hw i j).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> by_cases c : j ∈ x <;> simp [asWord, a, c]

end gaps
open scoped Classical
section cols
variable {n P K : ℕ} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})

def lo (j : Fin P) : Word n := (row j).val
def blk (c : Finset (Fin P)) : Finset (Word n) :=
  c.image (lo b row) ∪ (Finset.univ \ c).image (fun j => insert b (lo b row j))

theorem lo_nb (j : Fin P) : b ∉ lo b row j := (row j).2
theorem lo_inj : Function.Injective (lo b row) := fun i j h => row.injective (Subtype.ext h)

theorem mem_blk_lo (c : Finset (Fin P)) (j : Fin P) : lo b row j ∈ blk b row c ↔ j ∈ c := by
  unfold blk; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, e⟩ | ⟨i, _, e⟩)
    · rwa [← lo_inj b row e]
    · exact absurd (e ▸ Finset.mem_insert_self b _) (lo_nb b row j)
  · intro h; exact Or.inl ⟨j, h, rfl⟩

theorem mem_blk_hi (c : Finset (Fin P)) (j : Fin P) : insert b (lo b row j) ∈ blk b row c ↔ j ∉ c := by
  unfold blk; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, _, e⟩ | ⟨i, hi, e⟩)
    · exact absurd (e ▸ Finset.mem_insert_self b _) (lo_nb b row i)
    · have : lo b row i = lo b row j := by
        have h1 := congrArg (fun y => y.erase b) e
        simpa [Finset.erase_insert (lo_nb b row i), Finset.erase_insert (lo_nb b row j)] using h1
      rwa [← lo_inj b row this]
  · intro h; exact Or.inr ⟨j, h, rfl⟩

variable (C : Fin K → Finset (Fin P)) (H : Finset (Fin K))

noncomputable def wt (x : Word n) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ x ∈ blk b row (C i))).card
noncomputable def cin (j : Fin P) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ j ∈ C i)).card
noncomputable def cout (j : Fin P) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ j ∉ C i)).card

theorem split_card (j : Fin P) : cin C H j + cout C H j = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
  unfold cin cout
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : Fin K => i ∉ H))
    (fun i => j ∈ C i)]
  simp only [Finset.filter_filter]

theorem wt_lo (j : Fin P) : wt b row C H (lo b row j) = cin C H j := by
  unfold wt cin; congr 1; ext i; simp [mem_blk_lo]

theorem wt_hi (j : Fin P) : wt b row C H (insert b (lo b row j)) = cout C H j := by
  unfold wt cout; congr 1; ext i; simp [mem_blk_hi]

theorem pairW (x : Word n) :
    wt b row C H x + wt b row C H (tog b x) = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
  by_cases hb : b ∉ x
  · obtain ⟨j, hj⟩ : ∃ j, lo b row j = x := ⟨row.symm ⟨x, hb⟩, by simp [lo]⟩
    subst hj; rw [tog_ins (lo_nb b row j), wt_lo, wt_hi]; exact split_card C H j
  · have hb' : b ∉ tog b x := by rw [tog_self]; simpa using hb
    obtain ⟨j, hj⟩ : ∃ j, lo b row j = tog b x := ⟨row.symm ⟨_, hb'⟩, by simp [lo]⟩
    have e : x = tog b (lo b row j) := by rw [hj, tog_tog]
    rw [e, tog_tog, tog_ins (lo_nb b row j), wt_lo, wt_hi, add_comm]; exact split_card C H j

theorem S_cols : S b (wt b row C H) = ∑ j : Fin P, min (cin C H j) (cout C H j) := by
  unfold S M
  refine Finset.sum_bij' (fun x hx => row.symm ⟨x, by simpa using hx⟩) (fun j _ => lo b row j)
    ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro j _; simpa using lo_nb b row j
  · intro x hx; simp [lo]
  · intro j _; simp [lo]
  · intro x hx
    have hb : b ∉ x := by simpa using hx
    have e : lo b row (row.symm ⟨x, hb⟩) = x := by simp [lo]
    conv_lhs => rw [← e]
    rw [tog_ins (lo_nb b row _), wt_lo, wt_hi]

end cols

theorem colValue {k K : ℕ} (hk : 2 ≤ k) (hK : K = 2 * k + 1) (X H : Finset (Fin K)) (hX : X.card = k) (hH : H.card = 2) :
    min (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X)).card (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X)).card
      + (if H ⊆ X then 1 else 0) = k - 1 := by
  have e1 : (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X)) = X \ H := by ext i; simp [and_comm]
  have e2 : (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X)) = Finset.univ \ (X ∪ H) := by ext i; simp [and_comm]
  rw [e1, e2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have u := Finset.card_union_add_card_inter X H
  have d : (X \ H).card = X.card - (X ∩ H).card := by
    have := Finset.card_sdiff_add_card_inter X H; omega
  have t2 : (X ∩ H).card ≤ 2 := hH ▸ Finset.card_le_card Finset.inter_subset_right
  have sub : H ⊆ X ↔ (X ∩ H).card = 2 := by
    constructor
    · intro h; rw [Finset.inter_eq_right.mpr h, hH]
    · intro h
      have e : X ∩ H = H := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : X ∩ H ⊆ H) (by rw [hH, h])
      rw [← e]; exact Finset.inter_subset_left
  have ucard : (X ∪ H).card ≤ K := by
    have := Finset.card_le_univ (X ∪ H); rwa [Fintype.card_fin] at this
  rw [d]
  by_cases h : H ⊆ X
  · have := sub.mp h; simp only [h, ite_true]; omega
  · have := mt sub.mpr h; simp only [h, ite_false]; omega
open scoped Classical

theorem sumIdentity {k K P : ℕ} (hk : 2 ≤ k) (hK : K = 2 * k + 1) (T : Finset (Fin P)) (z : Fin P)
    (F : Fin P → Finset (Fin K)) (B H : Finset (Fin K)) (hzT : z ∈ T) (hFz : F z = ∅)
    (hcard : ∀ j ∈ T, j ≠ z → (F j).card = k) (hout : ∀ j ∉ T, F j = ∅) (hB : B.card = k) (hH : H.card = 2) :
    let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => if j = z then i ∈ B else i ∈ F j)
    (∑ j : Fin P, min (cin C H j) (cout C H j)) + (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card
      + (if H ⊆ B then 1 else 0) = (k - 1) * T.card := by
  intro C
  let X := fun j : Fin P => if j = z then B else F j
  have memC : ∀ i j, j ∈ C i ↔ i ∈ X j := by
    intro i j; by_cases h : j = z <;> simp [C, X, h]
  have cinX : ∀ j, cin C H j = (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X j)).card := by
    intro j; unfold cin; congr 1; ext i; simp [memC]
  have coutX : ∀ j, cout C H j = (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X j)).card := by
    intro j; unfold cout; congr 1; ext i; simp [memC]
  have outside : ∀ j ∉ T, min (cin C H j) (cout C H j) = 0 := by
    intro j hj
    have jz : j ≠ z := fun e => hj (e ▸ hzT)
    have : X j = ∅ := by simp [X, jz, hout j hj]
    rw [cinX, this]; simp
  have inside : ∀ j ∈ T, min (cin C H j) (cout C H j) + (if H ⊆ X j then 1 else 0) = k - 1 := by
    intro j hj
    rw [cinX, coutX]
    apply colValue hk hK (X j) H _ hH
    by_cases h : j = z
    · simp [X, h, hB]
    · simp only [X, h, ite_false]; exact hcard j hj h
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => outside j hj)]
  have cnt : (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card + (if H ⊆ B then 1 else 0)
      = ∑ j ∈ T, (if H ⊆ X j then 1 else 0) := by
    rw [← Finset.add_sum_erase T _ hzT]
    simp only [X, ite_true]
    rw [add_comm]; congr 1
    rw [Finset.card_filter]
    rw [← Finset.sum_erase T (a := z) (by simp)]
    apply Finset.sum_congr rfl; intro j hj
    have jz : j ≠ z := Finset.ne_of_mem_erase hj
    simp [jz]
  rw [add_assoc, cnt, ← Finset.sum_add_distrib, Finset.sum_congr rfl inside, Finset.sum_const, smul_eq_mul,
    mul_comm]

theorem place {τ : Type} [DecidableEq τ] {K P : ℕ} (Ix : Finset τ) (col : τ → Finset (Fin K))
    (hP : Ix.card + 1 ≤ P) :
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)),
      T.card = Ix.card + 1 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → ∃ t ∈ Ix, F j = col t) ∧
      (∀ j ∉ T, F j = ∅) ∧
      ∀ H : Finset (Fin K), (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card = (Ix.filter (fun t => H ⊆ col t)).card := by
  have P0 : 0 < P := by omega
  let z : Fin P := ⟨0, P0⟩
  have hc : Fintype.card Ix ≤ Fintype.card {j : Fin P // j ≠ z} := by
    simp only [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Ix → Fin P := fun t => (emb t).val
  have finj : Function.Injective f := fun a b h => emb.injective (Subtype.ext h)
  have fz : ∀ t, f t ≠ z := fun t => (emb t).2
  let F : Fin P → Finset (Fin K) := fun j => if h : ∃ t, f t = j then col (Classical.choose h).val else ∅
  have Ff : ∀ t, F (f t) = col t.val := by
    intro t
    have h : ∃ s, f s = f t := ⟨t, rfl⟩
    simp only [F, dif_pos h]
    rw [finj (Classical.choose_spec h)]
  let T : Finset (Fin P) := insert z (Finset.univ.image f)
  have zT : z ∉ Finset.univ.image f := by simp [fz]
  refine ⟨T, z, F, ?_, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem zT, Finset.card_image_of_injective _ finj, Finset.card_univ,
      Fintype.card_coe]
  · simp only [F]; rw [dif_neg]; rintro ⟨t, ht⟩; exact fz t ht
  · intro j hj jz
    rcases Finset.mem_insert.mp hj with e | hj'
    · exact absurd e jz
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj'; exact ⟨t.val, t.2, Ff t⟩
  · intro j hj
    simp only [F]; rw [dif_neg]; rintro ⟨t, rfl⟩; exact hj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  · intro H
    have e : T.filter (fun j => j ≠ z ∧ H ⊆ F j) = (Finset.univ.filter (fun t : Ix => H ⊆ col t.val)).image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_insert]
      constructor
      · rintro ⟨e | ⟨t, rfl⟩, jz, hs⟩
        · exact absurd e jz
        · exact ⟨t, by rwa [Ff] at hs, rfl⟩
      · rintro ⟨t, hs, rfl⟩; exact ⟨Or.inr ⟨t, rfl⟩, fz t, by rwa [Ff]⟩
    rw [e, Finset.card_image_of_injective _ finj]
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Ix))]
    congr 1; ext t; simp [and_comm]
open scoped Classical
section affine
variable {q : ℕ} [Fact q.Prime] [NeZero q]

def Aff (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) := (Finset.univ.filter (fun a : ZMod q => a ≠ 0)) ×ˢ Finset.univ
def ap (p : ZMod q × ZMod q) (u : ZMod q) : ZMod q := p.1 * u + p.2

theorem mem_Aff (p : ZMod q × ZMod q) : p ∈ Aff q ↔ p.1 ≠ 0 := by simp [Aff]

theorem ap_inj {p : ZMod q × ZMod q} (hp : p.1 ≠ 0) : Function.Injective (ap p) := by
  intro u v h; simp only [ap, add_left_inj] at h; exact mul_left_cancel₀ hp h

theorem card_nonzero : (Finset.univ.filter (fun a : ZMod q => a ≠ 0)).card = q - 1 := by
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

theorem card_Aff : (Aff q).card = (q - 1) * q := by
  rw [Aff, Finset.card_product, card_nonzero, Finset.card_univ, ZMod.card]

theorem oneSol (u x : ZMod q) : ((Aff q).filter (fun p => ap p u = x)).card = q - 1 := by
  rw [← card_nonzero (q := q)]
  have e : (Aff q).filter (fun p => ap p u = x) =
      (Finset.univ.filter (fun a : ZMod q => a ≠ 0)).image (fun a => (a, x - a * u)) := by
    refine Finset.ext (fun p => ?_)
    rw [Finset.mem_filter, mem_Aff, Finset.mem_image]
    simp only [ap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, h⟩; exact ⟨p.1, ha, Prod.ext rfl (by simp only; rw [← h]; ring)⟩
    · rintro ⟨a', ha', rfl⟩; exact ⟨ha', by simp only; ring⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]

theorem twoSol (u v x y : ZMod q) (uv : u ≠ v) (xy : x ≠ y) :
    ((Aff q).filter (fun p => ap p u = x ∧ ap p v = y)).card = 1 := by
  have d : u - v ≠ 0 := sub_ne_zero.mpr uv
  let α := (x - y) / (u - v)
  have hα : α ≠ 0 := div_ne_zero (sub_ne_zero.mpr xy) d
  rw [Finset.card_eq_one]
  refine ⟨(α, x - α * u), ?_⟩
  refine Finset.ext (fun p => ?_)
  rw [Finset.mem_filter, mem_Aff, Finset.mem_singleton]
  simp only [ap]
  constructor
  · rintro ⟨_, h1, h2⟩
    have ha : p.1 = α := by
      have : p.1 * (u - v) = x - y := by rw [← h1, ← h2]; ring
      simp only [α]; field_simp; exact this
    exact Prod.ext ha (by simp only; rw [← h1, ha]; ring)
  · rintro rfl
    refine ⟨hα, by simp only; ring, ?_⟩
    simp only [α]; field_simp; ring

theorem oneHit (S : Finset (ZMod q)) (x : ZMod q) :
    ((Aff q).filter (fun p => x ∈ S.image (ap p))).card = S.card * (q - 1) := by
  have e : ((Aff q).filter (fun p => x ∈ S.image (ap p))).card =
      ((Aff q ×ˢ S).filter (fun pu => ap pu.1 pu.2 = x)).card := by
    symm
    apply Finset.card_bij (fun pu _ => pu.1)
    · intro pu h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at h ⊢
      exact ⟨h.1.1, pu.2, h.1.2, h.2⟩
    · intro pu h pv h' eq
      simp only [Finset.mem_filter, Finset.mem_product] at h h'
      have hp := (mem_Aff _).mp h.1.1
      have : pu.2 = pv.2 := ap_inj hp (by rw [h.2, eq, h'.2])
      exact Prod.ext eq this
    · intro p h
      simp only [Finset.mem_filter, Finset.mem_image] at h
      obtain ⟨hp, u, hu, hx⟩ := h
      exact ⟨(p, u), by simp [Finset.mem_product, hp, hu, hx], rfl⟩
  rw [e, Finset.card_filter, Finset.sum_product_right]
  simp_rw [← Finset.card_filter, oneSol, Finset.sum_const, smul_eq_mul]

theorem twoHit (S : Finset (ZMod q)) (x y : ZMod q) (xy : x ≠ y) :
    ((Aff q).filter (fun p => x ∈ S.image (ap p) ∧ y ∈ S.image (ap p))).card = S.card * (S.card - 1) := by
  have e : ((Aff q).filter (fun p => x ∈ S.image (ap p) ∧ y ∈ S.image (ap p))).card =
      ((Aff q ×ˢ S.offDiag).filter (fun pu => ap pu.1 pu.2.1 = x ∧ ap pu.1 pu.2.2 = y)).card := by
    symm
    apply Finset.card_bij (fun pu _ => pu.1)
    · intro pu h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_image] at h ⊢
      exact ⟨h.1.1, ⟨pu.2.1, h.1.2.1, h.2.1⟩, ⟨pu.2.2, h.1.2.2.1, h.2.2⟩⟩
    · intro pu h pv h' eq
      simp only [Finset.mem_filter, Finset.mem_product] at h h'
      have hp := (mem_Aff _).mp h.1.1
      have a1 : pu.2.1 = pv.2.1 := ap_inj hp (by rw [h.2.1, eq, h'.2.1])
      have a2 : pu.2.2 = pv.2.2 := ap_inj hp (by rw [h.2.2, eq, h'.2.2])
      exact Prod.ext eq (Prod.ext a1 a2)
    · intro p h
      simp only [Finset.mem_filter, Finset.mem_image] at h
      obtain ⟨hp, ⟨u, hu, hx⟩, ⟨v, hv, hy⟩⟩ := h
      have uv : u ≠ v := by rintro rfl; exact xy (hx.symm.trans hy)
      exact ⟨(p, (u, v)), by simp [Finset.mem_product, Finset.mem_offDiag, hp, hu, hv, uv, hx, hy], rfl⟩
  rw [e, Finset.card_filter, Finset.sum_product_right]
  have one : ∀ uv ∈ S.offDiag, (∑ p ∈ Aff q, if ap p uv.1 = x ∧ ap p uv.2 = y then 1 else 0) = 1 := by
    intro uv h
    rw [← Finset.card_filter]
    exact twoSol _ _ _ _ (Finset.mem_offDiag.mp h).2.2 xy
  rw [Finset.sum_congr rfl one, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
    Nat.mul_sub_one]

end affine
open scoped Classical
section design
variable {q K : ℕ} [Fact q.Prime] [NeZero q]

noncomputable def lab (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (x : ZMod q) : Fin K :=
  (Finset.univ \ e).orderEmbOfFin h ⟨x.val, ZMod.val_lt x⟩

theorem lab_inj (e : Finset (Fin K)) (h) : Function.Injective (lab (q := q) e h) := by
  intro x y hxy
  have := ((Finset.univ \ e).orderEmbOfFin h).injective hxy
  exact ZMod.val_injective q (congrArg Fin.val this)

theorem lab_out (e : Finset (Fin K)) (h) (x : ZMod q) : lab e h x ∉ e := by
  have := Finset.orderEmbOfFin_mem (Finset.univ \ e) h ⟨x.val, ZMod.val_lt x⟩
  rw [Finset.mem_sdiff] at this; exact this.2

theorem lab_onto (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (y : Fin K) (hy : y ∉ e) :
    ∃ x : ZMod q, lab e h x = y := by
  have hy' : y ∈ ((Finset.univ \ e : Finset (Fin K)) : Set (Fin K)) := by simpa using hy
  rw [← Finset.range_orderEmbOfFin (Finset.univ \ e) h] at hy'
  obtain ⟨i, hi⟩ := hy'
  refine ⟨(i.val : ZMod q), ?_⟩
  simp only [lab]; rw [← hi]; congr 1; ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

noncomputable def colE (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (S1 S2 : Finset (ZMod q))
    (a : ℕ) (r : ℕ) (p : ZMod q × ZMod q) : Finset (Fin K) :=
  if r < a then e ∪ S1.image (fun u => lab e h (ap p u)) else S2.image (fun u => lab e h (ap p u))

theorem sub_img (e : Finset (Fin K)) (h) (S : Finset (ZMod q)) (p : ZMod q × ZMod q) (x : ZMod q) :
    lab e h x ∈ S.image (fun u => lab e h (ap p u)) ↔ x ∈ S.image (ap p) := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨u, hu, e'⟩ => ⟨u, hu, lab_inj e h e'⟩, fun ⟨u, hu, e'⟩ => ⟨u, hu, by rw [e']⟩⟩

theorem out_img (e : Finset (Fin K)) (h) (S : Finset (ZMod q)) (p : ZMod q × ZMod q) (y : Fin K) (hy : y ∈ e) :
    y ∉ S.image (fun u => lab e h (ap p u)) := by
  simp only [Finset.mem_image, not_exists, not_and]; intro u _ e'; exact lab_out e h _ (e' ▸ hy)

theorem prodCount (A : Finset (ZMod q × ZMod q)) (a c : ℕ) (P1 P2 : ZMod q × ZMod q → Prop) :
    (((Finset.range (a + c)) ×ˢ A).filter (fun rp => if rp.1 < a then P1 rp.2 else P2 rp.2)).card
      = a * (A.filter P1).card + c * (A.filter P2).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_range_add]
  have h1 : ∀ r ∈ Finset.range a, (∑ p ∈ A, if (if r < a then P1 p else P2 p) then 1 else 0)
      = (A.filter P1).card := by
    intro r hr; have : r < a := Finset.mem_range.mp hr
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro p _; simp [this]
  have h2 : ∀ r ∈ Finset.range c, (∑ p ∈ A, if (if a + r < a then P1 p else P2 p) then 1 else 0)
      = (A.filter P2).card := by
    intro r _; have : ¬ a + r < a := by omega
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro p _; simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]; simp [mul_comm]

theorem cntE (e H : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (he : e.card = 2) (hH : H.card = 2)
    (S1 S2 : Finset (ZMod q)) (a c : ℕ) :
    (((Finset.range (a + c)) ×ˢ Aff q).filter (fun rp => H ⊆ colE e h S1 S2 a rp.1 rp.2)).card =
      if H = e then a * ((q - 1) * q)
      else if Disjoint H e then a * (S1.card * (S1.card - 1)) + c * (S2.card * (S2.card - 1))
      else a * (S1.card * (q - 1)) := by
  have hc : ∀ rp : ℕ × (ZMod q × ZMod q), (H ⊆ colE e h S1 S2 a rp.1 rp.2) ↔
      (if rp.1 < a then H ⊆ e ∪ S1.image (fun u => lab e h (ap rp.2 u))
        else H ⊆ S2.image (fun u => lab e h (ap rp.2 u))) := by
    intro rp; unfold colE; split_ifs <;> rfl
  rw [Finset.filter_congr (fun rp _ => hc rp)]
  have rw' : (((Finset.range (a + c)) ×ˢ Aff q).filter (fun rp => if rp.1 < a then
      H ⊆ e ∪ S1.image (fun u => lab e h (ap rp.2 u)) else H ⊆ S2.image (fun u => lab e h (ap rp.2 u)))).card
      = a * ((Aff q).filter (fun p => H ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))).card
        + c * ((Aff q).filter (fun p => H ⊆ S2.image (fun u => lab e h (ap p u)))).card := by
    convert prodCount (Aff q) a c (fun p => H ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
      (fun p => H ⊆ S2.image (fun u => lab e h (ap p u))) using 2 <;> try congr
  rw [rw']
  obtain ⟨h1, h2, h12, rfl⟩ := Finset.card_eq_two.mp hH
  by_cases m1 : h1 ∈ e <;> by_cases m2 : h2 ∈ e
  ·
    have He : ({h1, h2} : Finset (Fin K)) = e :=
      Finset.eq_of_subset_of_card_le (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
        (by rw [he, hH])
    rw [if_pos He]
    have A1 : (Aff q).filter (fun p => ({h1, h2} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u))) = Aff q := by
      apply Finset.filter_true_of_mem; intro p _; rw [He]; exact Finset.subset_union_left
    have A2 : (Aff q).filter (fun p => ({h1, h2} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h1 m1 (hs (by simp))
    rw [A1, A2, card_Aff]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m2 (E ▸ (by simp))
    have nd : ¬ Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.not_disjoint_iff]; exact ⟨h1, by simp, m1⟩
    rw [if_neg ne, if_neg nd]
    obtain ⟨x, rfl⟩ := lab_onto e h h2 m2
    have A1 : (Aff q).filter (fun p => ({h1, lab e h x} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img]
      simp only [m1, true_or, true_and, lab_out e h x, false_or]
    have A2 : (Aff q).filter (fun p => ({h1, lab e h x} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h1 m1 (hs (by simp))
    rw [A1, A2, oneHit]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m1 (E ▸ (by simp))
    have nd : ¬ Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.not_disjoint_iff]; exact ⟨h2, by simp, m2⟩
    rw [if_neg ne, if_neg nd]
    obtain ⟨x, rfl⟩ := lab_onto e h h1 m1
    have A1 : (Aff q).filter (fun p => ({lab e h x, h2} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img]
      simp only [m2, true_or, and_true, lab_out e h x, false_or]
    have A2 : (Aff q).filter (fun p => ({lab e h x, h2} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h2 m2 (hs (by simp))
    rw [A1, A2, oneHit]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m1 (E ▸ (by simp))
    have dj : Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.disjoint_left]; intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    rw [if_neg ne, if_pos dj]
    obtain ⟨x, rfl⟩ := lab_onto e h h1 m1
    obtain ⟨y, rfl⟩ := lab_onto e h h2 m2
    have xy : x ≠ y := fun E => h12 (E ▸ rfl)
    have A1 : (Aff q).filter (fun p => ({lab e h x, lab e h y} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p) ∧ y ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img, sub_img]
      simp only [lab_out e h x, lab_out e h y, false_or]
    have A2 : (Aff q).filter (fun p => ({lab e h x, lab e h y} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S2.image (ap p) ∧ y ∈ S2.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, sub_img, sub_img]
    rw [A1, A2, twoHit S1 x y xy, twoHit S2 x y xy]

end design
open scoped Classical

theorem castCard {q m : ℕ} [NeZero q] (hm : m ≤ q) :
    ((Finset.range m).image (fun n : ℕ => (n : ZMod q))).card = m := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy
  have hx' : x < q := lt_of_lt_of_le (Finset.mem_range.mp hx) hm
  have hy' : y < q := lt_of_lt_of_le (Finset.mem_range.mp hy) hm
  have := congrArg ZMod.val hxy
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  exact this

theorem arithEq (k : ℕ) (hk : 2 ≤ k) :
    k * (k - 1) * ((2 * k - 1 - 1) * (2 * k - 1)) = k * (k - 1) * (k - 2) * (2 * k - 1 - 1) + k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4]; ring

theorem arithDisj (k : ℕ) (hk : 2 ≤ k) :
    k * (k - 1) * ((k - 2) * (k - 2 - 1)) + (k - 2) * (k + 1) * (k * (k - 1)) = k * (k - 1) * (k - 2) * (2 * k - 1 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e3, e4]
  cases m with
  | zero => simp
  | succ m => rw [show m + 1 - 1 = m by omega]; ring

theorem design (P k : ℕ) (hk : 2 ≤ k) (hq : (2 * k - 1).Prime) (N : Finset (Finset (Fin (2 * k + 1))))
    (hN : ∀ e ∈ N, e.card = 2)
    (hL : 1 + N.card * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1)) ≤ P) :
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin (2 * k + 1))),
      T.card = 1 + N.card * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1)) ∧
      z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j ∉ T, F j = ∅) ∧
      ∀ H : Finset (Fin (2 * k + 1)), H.card = 2 →
        (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card =
          N.card * (k * (k - 1)) * (k - 2) * (2 * k - 1 - 1) +
            (if H ∈ N then k * (k - 1) * (2 * k - 1 - 1) * (k + 1) else 0) := by
  set q := 2 * k - 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  set a := k * (k - 1)
  set c := (k - 2) * (k + 1)
  let S1 : Finset (ZMod q) := (Finset.range (k - 2)).image (fun n : ℕ => (n : ZMod q))
  let S2 : Finset (ZMod q) := (Finset.range k).image (fun n : ℕ => (n : ZMod q))
  have hS1 : S1.card = k - 2 := castCard (by omega)
  have hS2 : S2.card = k := castCard (by omega)
  let Ix := N ×ˢ ((Finset.range (a + c)) ×ˢ Aff q)
  let col : Finset (Fin (2 * k + 1)) × ℕ × (ZMod q × ZMod q) → Finset (Fin (2 * k + 1)) := fun t =>
    if h : (Finset.univ \ t.1).card = q then colE t.1 h S1 S2 a t.2.1 t.2.2 else ∅
  have hcq : ∀ e ∈ N, (Finset.univ \ e).card = q := by
    intro e he
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hN e he]; omega
  have hIx : Ix.card + 1 = 1 + N.card * (a + c) * (q * (q - 1)) := by
    simp only [Ix, Finset.card_product, Finset.card_range, card_Aff]; ring
  obtain ⟨T, z, F, hT, hz, hFz, hcol, hout, hcnt⟩ := place (P := P) Ix col (by rw [hIx]; exact hL)
  refine ⟨T, z, F, by rw [hT, hIx], hz, hFz, ?_, hout, ?_⟩
  · intro j hj jz
    obtain ⟨t, ht, hFt⟩ := hcol j hj jz
    rw [hFt]
    simp only [Ix, Finset.mem_product] at ht
    obtain ⟨he, -, hp⟩ := ht
    have hp' : t.2.2.1 ≠ 0 := (mem_Aff _).mp hp
    have finj : Function.Injective (fun u => lab t.1 (hcq t.1 he) (ap t.2.2 u)) :=
      (lab_inj _ _).comp (ap_inj hp')
    simp only [col, dif_pos (hcq t.1 he), colE]
    split_ifs
    · rw [Finset.card_union_of_disjoint, hN _ he, Finset.card_image_of_injective _ finj, hS1]
      · omega
      · rw [Finset.disjoint_left]; intro y hy hy'; exact out_img _ _ _ _ y hy hy'
    · rw [Finset.card_image_of_injective _ finj, hS2]
  · intro H hH
    rw [hcnt H]
    have per : ∀ e ∈ N, ((((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp))).card =
        a * (k - 2) * (q - 1) + (if H = e then a * (q - 1) * (k + 1) else 0) := by
      intro e he
      have : (((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp)) =
          (((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ colE e (hcq e he) S1 S2 a rp.1 rp.2) := by
        apply Finset.filter_congr; intro rp _; simp only [col, dif_pos (hcq e he)]
      rw [this, cntE e H (hcq e he) (hN e he) hH S1 S2 a c, hS1, hS2]
      by_cases h1 : H = e
      · rw [if_pos h1, if_pos h1]; exact arithEq k hk
      · rw [if_neg h1, if_neg h1, add_zero]
        by_cases h2 : Disjoint H e
        · rw [if_pos h2]; exact arithDisj k hk
        · rw [if_neg h2]; ring
    have split : (Ix.filter (fun t => H ⊆ col t)).card =
        ∑ e ∈ N, ((((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp))).card := by
      simp only [Ix, Finset.card_filter]; rw [Finset.sum_product]
    rw [split, Finset.sum_congr rfl per, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_ite_eq]
    ring

theorem bigIneq (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n * (k * (k - 1)) * (k - 2) * (2 * k - 1 - 1) + k * (k - 1) * (2 * k - 1 - 1) * (k + 1) + 1 ≤
      (k - 1) * (1 + n * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4]
  nlinarith [Nat.zero_le (n' * m), Nat.zero_le (m * m), Nat.zero_le (n' * m * m), Nat.zero_le (n' * m * m * m),
    Nat.zero_le (m * m * m), Nat.zero_le (m * m * m * m), Nat.zero_le (n' * m * m * m * m)]

theorem bonusPos (k : ℕ) (hk : 2 ≤ k) : 1 ≤ k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by
  have h1 : 1 ≤ k * (k - 1) := by have : 1 ≤ k - 1 := by omega
                                  nlinarith
  have h2 : 1 ≤ 2 * k - 1 - 1 := by omega
  calc 1 ≤ 1 * 1 * 1 := by norm_num
    _ ≤ k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by gcongr <;> omega
end Aux

open PEqualNP PEqualNP.Outside.L_meta_60511.Aux GraphInversionSeeds GraphSampleDistance in
theorem Aux.twoLoss : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat, 2 ≤ k →
        let q := 2*k-1
        Nat.Prime q →
        let K := 2*k+1
        let a := k*(k-1)
        let c := (k-2)*(k+1)
        let g := q*(q-1)
        ∀ N : Finset (Finset (Fin K)), (∀ e ∈ N, e.card = 2) →
          let L := 1 + N.card*(a+c)*g
          let base := N.card*a*(k-2)*(q-1)
          let bonus := a*(q-1)*(k+1)
          L ≤ P →
          ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)),
            T.card = L ∧ z ∈ T ∧ F z = ∅ ∧
            (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j : Fin P, j ∉ T → F j = ∅) ∧
            ∀ B : Finset (Fin K), B.card = k →
              let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
                if j = z then i ∈ B else i ∈ F j)
              let works := fun (H : Finset (Fin K)) (d : Nat) => valid d (fun x =>
                (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
              (∀ (H : Finset (Fin K)) (d : Nat), H.card = 2 →
                (works H d ↔ d + base + (if H ∈ N then bonus else 0) +
                  (if H ⊆ B then 1 else 0) ≤ (k-1)*L)) ∧
              ((∀ H : Finset (Fin K), H.card = 2 → works H ((k-1)*L-base-bonus)) ↔
                ∀ e ∈ N, ¬ e ⊆ B) := by
  intro n W' bit' neg' raw' need' keeps' valid' b P row lo' hi' block' k hk q hq K a c g N hN L base bonus hLP
  obtain ⟨T, z, F, hT, hz, hFz, hcard, hout, hcnt⟩ := design P k hk hq N hN hLP
  refine ⟨T, z, F, hT, hz, hFz, hcard, hout, ?_⟩
  intro B hB C' works'
 
  have bitEq (i : Fin n) (x : W') : bit' i x = GraphSeedSamples.bit i x := by
    dsimp only [bit', GraphSeedSamples.bit]; congr 1
  have negEq (i : Fin n) : neg' i = GraphSeedSamples.inv i := by
    funext x; by_cases h : i ∈ x <;> simp [neg', bit', GraphSeedSamples.inv, h]
  have valEq (i : Fin n) (x : W') (dec : Decidable (i ∈ x)) : @decide _ dec = bit' i x := by
    dsimp only [bit']; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i) = (fun x => !bit' i x) := by
    funext x; dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.neg]; simp only [valEq]
  have reqEq : GraphSampleDistance.req (∅ : Finset (Fin n × Fin n)) = need' := by
    ext f
    simp only [GraphSampleDistance.req, GraphInversionSeeds.target, Finset.image_empty, Finset.union_empty,
      Finset.image_image, Function.comp_def, Finset.mem_image, Finset.mem_univ, true_and, need', neg', valN]
  have keepEq (A : Finset W') : keeps' A ↔ GraphSampleDistance.keeps A (∅ : Finset (Fin n × Fin n)) id := by
    unfold keeps' GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual = GraphSampleDistance.wire (∅ : Finset (Fin n × Fin n)) S := by
      rw [← hl]
      congr 1
      ext f
      simp only [raw', GraphSeedSamples.bank, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, funext (fun i => funext (bitEq i)), funext negEq,
        Finset.image_empty, Finset.notMem_empty, or_false]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt, reqEq, GraphSeedSamples.cover, id, Finset.card_empty, mul_zero, add_zero,
      exists_eq_right]
    rfl
  have validEq (D : ℕ) (w : W' → ℕ) : valid' D w ↔ Aux.valid D w := by
    unfold valid' Aux.valid
    apply forall_congr'; intro lost
    apply imp_congr_right; intro _
    rw [keepEq]
    exact iff_of_eq (congrArg (fun A => GraphSampleDistance.keeps A (∅ : Finset (Fin n × Fin n)) id) (by ext x; simp))
  let C : Fin K → Finset (Fin P) := fun i => Finset.univ.filter (fun j : Fin P => if j = z then i ∈ B else i ∈ F j)
  have CEq : ∀ i x, x ∈ block' (C' i) ↔ x ∈ blk b row (C i) := by
    intro i x
    have cc : C' i = C i := by
      ext j; by_cases h : j = z <;> simp [C', C, h]
    rw [cc]
    simp only [block', blk, lo', hi', lo, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, by congr; exact Subsingleton.elim _ _⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, by congr; exact Subsingleton.elim _ _⟩
  have key : ∀ (H : Finset (Fin K)) (d : ℕ), H.card = 2 →
      (works' H d ↔ d ≤ ∑ j : Fin P, min (cin C H j) (cout C H j)) := by
    intro H d hH
    have v := validIff (pairW b row C H) d
    rw [S_cols] at v
    refine (validEq _ _).trans (Iff.trans (iff_of_eq (congrArg (fun w => Aux.valid d w) ?_)) v)
    funext x; unfold wt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, CEq]
  have count : ∀ H : Finset (Fin K), H.card = 2 →
      (∑ j : Fin P, min (cin C H j) (cout C H j)) + (base + (if H ∈ N then bonus else 0))
        + (if H ⊆ B then 1 else 0) = (k - 1) * L := by
    intro H hH
    have e := sumIdentity hk rfl T z F B H hz hFz hcard hout hB hH
    have hc : (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card = base + (if H ∈ N then bonus else 0) := hcnt H hH
    rw [hc, hT] at e; exact e
  have first : ∀ (H : Finset (Fin K)) (d : ℕ), H.card = 2 →
      (works' H d ↔ d + base + (if H ∈ N then bonus else 0) + (if H ⊆ B then 1 else 0) ≤ (k - 1) * L) := by
    intro H d hH
    rw [key H d hH]
    have e := count H hH
    by_cases h1 : H ∈ N <;> by_cases h2 : H ⊆ B <;> simp only [h1, h2, ite_true, ite_false] at e ⊢ <;> omega
  refine ⟨fun H d hH => ?_, ?_⟩
  · rw [first H d hH]
    by_cases h1 : H ∈ N <;> by_cases h2 : H ⊆ B <;> simp only [h1, h2, ite_true, ite_false]
  have bpos : 1 ≤ bonus := bonusPos k hk
  have Lpos : 1 ≤ (k - 1) * L := by
    have : 1 ≤ k - 1 := by omega
    have : 1 ≤ L := by simp only [L]; omega
    nlinarith
  · constructor
    · intro hall e he heB
      have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (Finset.card_pos.mpr ⟨e, he⟩)
      have := (first e _ (hN e he)).mp (hall e (hN e he))
      simp only [he, heB, ite_true] at this
      omega
    · intro hno H hH
      rw [first H _ hH]
      by_cases h1 : H ∈ N
      · have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (Finset.card_pos.mpr ⟨H, h1⟩)
        have h2 : ¬ H ⊆ B := hno H h1
        simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, ite_false]
        by_cases hN0 : N.card = 0
        · have : base = 0 := by simp only [base, hN0, zero_mul]
          by_cases h2 : H ⊆ B <;> simp only [h2, ite_true, ite_false] <;> omega
        · have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (by omega)
          by_cases h2 : H ⊆ B <;> simp only [h2, ite_true, ite_false] <;> omega


namespace Glue

theorem enumerate {α : Type} [Inhabited α] (Λ : Finset α) (K : ℕ) (h : Λ.card ≤ K) :
    ∃ f : Fin K → α, (∀ j : Fin K, j.val < Λ.card → f j ∈ Λ) ∧
      (∀ i j : Fin K, i.val < Λ.card → j.val < Λ.card → f i = f j → i = j) ∧
      ∀ x ∈ Λ, ∃ j : Fin K, j.val < Λ.card ∧ f j = x := by
  refine ⟨fun j => if hj : j.val < Λ.card then (Λ.equivFin.symm ⟨j.val, hj⟩).val else default,
    ?_, ?_, ?_⟩
  · intro j hj
    simp only [dif_pos hj]
    exact (Λ.equivFin.symm _).2
  · intro i j hi hj e
    simp only [dif_pos hi, dif_pos hj] at e
    have := Λ.equivFin.symm.injective (Subtype.ext e)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro x hx
    refine ⟨⟨(Λ.equivFin ⟨x, hx⟩).val, lt_of_lt_of_le (Λ.equivFin ⟨x, hx⟩).isLt h⟩,
      (Λ.equivFin ⟨x, hx⟩).isLt, ?_⟩
    simp

theorem card_Ico_fin (K a b : ℕ) (hb : b ≤ K) :
    (Finset.univ.filter (fun j : Fin K => a ≤ j.val ∧ j.val < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    exact hj
  · intro i _ j _ h
    exact Fin.ext h
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    exact ⟨⟨y, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy, rfl⟩

theorem card_lt_fin (K b : ℕ) (hb : b ≤ K) :
    (Finset.univ.filter (fun j : Fin K => j.val < b)).card = b := by
  have := card_Ico_fin K 0 b hb
  simpa using this

theorem core (v r : ℕ) (hr : 1 ≤ r) (hrv : r ≤ v) (D : Finset (Finset (Fin v)))
    (hcov : ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard r, ∃ U ∈ D, X ⊆ U)
    (k K : ℕ) (hk : 2 ≤ k) (hkD : D.card ≤ k) (hMK : (∑ U ∈ D, 2^U.card) + (k - D.card) ≤ K) :
    ∃ (adj : Fin K → Fin K → Prop) (enc : (Fin v → Bool) ↪ Finset (Fin K)) (live : Finset (Fin K))
      (scope : Fin K → Finset (Fin v)) (word : Fin K → Fin v → Bool),
      (∀ s, (enc s).card = k) ∧
      (∀ B : Finset (Fin K), B.card = k →
        ((∀ i ∈ B, ∀ j ∈ B, i ≠ j → adj i j) ↔ ∃ s, enc s = B)) ∧
      live.card = (∑ U ∈ D, 2^U.card) ∧
      (∀ j ∈ live, scope j ∈ D ∧ ∀ s : Fin v → Bool, j ∈ enc s ↔ ∀ i ∈ scope j, s i = word j i) ∧
      (∀ U ∈ D, ∀ a : Fin v → Bool, ∃! j : Fin K,
        j ∈ live ∧ scope j = U ∧ ∀ i ∈ U, word j i = a i) ∧
      ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard r, ∀ U ∈ D, X ⊆ U → ∀ pat : Fin v → Bool,
        ∃ bad ⊆ live, bad.card = 2^(U.card-r) ∧ (∀ j ∈ bad, scope j = U) ∧
          ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad := by
  classical
  set M := ∑ U ∈ D, 2^U.card with hM
  set c := k - D.card with hc
  let Λ : Finset (Finset (Fin v) × Finset (Fin v)) :=
    D.biUnion (fun U => U.powerset.image (fun A => (U, A)))
  have memΛ : ∀ p, p ∈ Λ ↔ p.1 ∈ D ∧ p.2 ⊆ p.1 := by
    intro p
    simp only [Λ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨U, hU, A, hA, rfl⟩
      exact ⟨hU, hA⟩
    · intro h
      exact ⟨p.1, h.1, p.2, h.2, rfl⟩
  have cardΛ : Λ.card = M := by
    simp only [Λ]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro U _
      rw [Finset.card_image_of_injective _ (fun A B h => (Prod.ext_iff.mp h).2), Finset.card_powerset]
    · intro U _ U' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_image] at hp hp'
      obtain ⟨A, _, rfl⟩ := hp
      obtain ⟨B, _, h⟩ := hp'
      exact hne (congrArg Prod.fst h).symm
  obtain ⟨f, fmem, finj, fsurj⟩ := enumerate Λ K (by omega)
  rw [cardΛ] at fmem finj fsurj
  let scope : Fin K → Finset (Fin v) := fun j => (f j).1
  let A : Fin K → Finset (Fin v) := fun j => (f j).2
  let word : Fin K → Fin v → Bool := fun j i => decide (i ∈ A j)
  have F1 : ∀ j : Fin K, j.val < M → scope j ∈ D ∧ A j ⊆ scope j :=
    fun j hj => (memΛ _).mp (fmem j hj)
  have F2 : ∀ i j : Fin K, i.val < M → j.val < M → scope i = scope j → A i = A j → i = j :=
    fun i j hi hj h1 h2 => finj i j hi hj (Prod.ext h1 h2)
  have F3 : ∀ U ∈ D, ∀ B ⊆ U, ∃ j : Fin K, j.val < M ∧ scope j = U ∧ A j = B := by
    intro U hU B hB
    obtain ⟨j, hj, e⟩ := fsurj (U, B) ((memΛ _).mpr ⟨hU, hB⟩)
    exact ⟨j, hj, by simp [scope, e], by simp [A, e]⟩
  let agrees : (Fin v → Bool) → Fin K → Prop := fun s j => ∀ i ∈ scope j, s i = word j i
  have F4 : ∀ s j, j.val < M → (agrees s j ↔ A j = (scope j).filter (fun i => s i = true)) := by
    intro s j hj
    have hsub := (F1 j hj).2
    constructor
    · intro h
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hi
        refine ⟨hsub hi, ?_⟩
        rw [h i (hsub hi)]
        simp [word, hi]
      · rintro ⟨hi, hs⟩
        rw [h i hi] at hs
        simpa [word] using hs
    · intro h i hi
      by_cases hs : s i = true
      · have : i ∈ A j := by rw [h]; simp [hi, hs]
        simp [word, this, hs]
      · have : i ∉ A j := by rw [h]; simp [hs]
        simp only [word, this, decide_false]
        simpa using hs
  have F5 : ∀ U ∈ D, ∀ s, ∃ j : Fin K, j.val < M ∧ scope j = U ∧ agrees s j := by
    intro U hU s
    obtain ⟨j, hj, h1, h2⟩ := F3 U hU (U.filter (fun i => s i = true)) (Finset.filter_subset _ _)
    exact ⟨j, hj, h1, (F4 s j hj).mpr (by rw [h2, h1])⟩
  have F6 : ∀ s i j, i.val < M → j.val < M → scope i = scope j → agrees s i → agrees s j → i = j := by
    intro s i j hi hj he ai aj
    apply F2 i j hi hj he
    rw [(F4 s i hi).mp ai, (F4 s j hj).mp aj, he]
  let Forced := Finset.univ.filter (fun j : Fin K => M ≤ j.val ∧ j.val < M + c)
  let live := Finset.univ.filter (fun j : Fin K => j.val < M)
  let encF : (Fin v → Bool) → Finset (Fin K) := fun s =>
    Finset.univ.filter (fun j => (j.val < M ∧ agrees s j) ∨ (M ≤ j.val ∧ j.val < M + c))
  let adj : Fin K → Fin K → Prop := fun i j =>
    (i.val < M ∧ j.val < M ∧ scope i ≠ scope j ∧
      ∀ x ∈ scope i, x ∈ scope j → (x ∈ A i ↔ x ∈ A j)) ∨
    (i.val < M + c ∧ j.val < M + c ∧ (M ≤ i.val ∨ M ≤ j.val))
  have cardF : Forced.card = c := by
    rw [card_Ico_fin K M (M + c) (by omega)]
    omega
  have cardL : live.card = M := card_lt_fin K M (by omega)
  have cardLp : ∀ s, (Finset.univ.filter (fun j : Fin K => j.val < M ∧ agrees s j)).card = D.card := by
    intro s
    apply Finset.card_bij (fun j _ => scope j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact (F1 j hj.1).1
    · intro i hi j hj he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact F6 s i j hi.1 hj.1 he hi.2 hj.2
    · intro U hU
      obtain ⟨j, hj, h1, h2⟩ := F5 U hU s
      exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, h2⟩, h1⟩
  have splitCard : ∀ B : Finset (Fin K),
      B.card = (B.filter (fun j => j.val < M)).card + (B.filter (fun j => ¬ j.val < M)).card :=
    fun B => (Finset.card_filter_add_card_filter_not _).symm
  have memEnc : ∀ s j, j ∈ encF s ↔ (j.val < M ∧ agrees s j) ∨ (M ≤ j.val ∧ j.val < M + c) := by
    intro s j
    simp only [encF, Finset.mem_filter, Finset.mem_univ, true_and]
  have encCard : ∀ s, (encF s).card = k := by
    intro s
    rw [splitCard]
    have e1 : (encF s).filter (fun j => j.val < M) =
        Finset.univ.filter (fun j : Fin K => j.val < M ∧ agrees s j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memEnc]
      by_cases hj : j.val < M
      · have : ¬ M ≤ j.val := by omega
        simp [hj, this]
      · simp [hj]
    have e2 : (encF s).filter (fun j => ¬ j.val < M) = Forced := by
      ext j
      simp only [Forced, Finset.mem_filter, Finset.mem_univ, true_and, memEnc]
      by_cases hj : j.val < M
      · have : ¬ M ≤ j.val := by omega
        simp [hj, this]
      · simp [hj]
    rw [e1, e2, cardLp, cardF]
    omega
  have encInj : Function.Injective encF := by
    intro s t hst
    funext x
    obtain ⟨X, hxX, -, hX⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ x)) (n := r)
      (by simp; omega) (by simp; omega)
    obtain ⟨U, hU, hXU⟩ := hcov X (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX⟩)
    have hxU : x ∈ U := hXU (hxX (Finset.mem_singleton_self x))
    obtain ⟨j, hj, h1, h2⟩ := F5 U hU s
    have hjs : j ∈ encF s := (memEnc s j).mpr (Or.inl ⟨hj, h2⟩)
    rw [hst, memEnc] at hjs
    have hjt : agrees t j := by
      rcases hjs with h | h
      · exact h.2
      · omega
    rw [← h1] at hxU
    rw [h2 x hxU, hjt x hxU]
  have encApp : ∀ s, (⟨encF, encInj⟩ : (Fin v → Bool) ↪ Finset (Fin K)) s = encF s := fun _ => rfl
  refine ⟨adj, ⟨encF, encInj⟩, live, scope, word, encCard, ?_, cardL, ?_, ?_, ?_⟩
  · intro B hB
    constructor
    · intro hcl
      have noIso : ∀ j ∈ B, j.val < M + c := by
        intro j hj
        obtain ⟨i, hi, hij⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) j
        rcases hcl j hj i hi (Ne.symm hij) with h | h
        · omega
        · exact h.1
      set BL := B.filter (fun j => j.val < M) with hBL
      set BF := B.filter (fun j => ¬ j.val < M) with hBF'
      have hBF : BF ⊆ Forced := by
        intro j hj
        simp only [BF, Finset.mem_filter] at hj
        have := noIso j hj.1
        simp only [Forced, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have scopeInj : ∀ i ∈ BL, ∀ j ∈ BL, scope i = scope j → i = j := by
        intro i hi j hj he
        simp only [BL, Finset.mem_filter] at hi hj
        by_contra hne
        rcases hcl i hi.1 j hj.1 hne with h | h
        · exact h.2.2.1 he
        · omega
      have hBLc : BL.card ≤ D.card := by
        rw [← Finset.card_image_of_injOn (fun i hi j hj he => scopeInj i hi j hj he)]
        apply Finset.card_le_card
        intro U hU
        simp only [Finset.mem_image] at hU
        obtain ⟨j, hj, rfl⟩ := hU
        simp only [BL, Finset.mem_filter] at hj
        exact (F1 j hj.2).1
      have hBFc : BF.card ≤ c := cardF ▸ Finset.card_le_card hBF
      have hsplit : B.card = BL.card + BF.card := (Finset.card_filter_add_card_filter_not _).symm
      have eqL : BL.card = D.card := by omega
      have eqF : BF = Forced := Finset.eq_of_subset_of_card_le hBF (by omega)
      let s : Fin v → Bool := fun x => decide (∃ j ∈ BL, x ∈ A j)
      have agr : ∀ j ∈ BL, agrees s j := by
        intro j hj x hx
        have hjM : j.val < M := (Finset.mem_filter.mp hj).2
        by_cases hxA : x ∈ A j
        · simp only [s, word, hxA, decide_true]
          exact decide_eq_true ⟨j, hj, hxA⟩
        · simp only [s, word, hxA, decide_false]
          apply decide_eq_false
          rintro ⟨j', hj', hxA'⟩
          have hj'M : j'.val < M := (Finset.mem_filter.mp hj').2
          have hx' : x ∈ scope j' := (F1 j' hj'M).2 hxA'
          by_cases hjj : j = j'
          · subst hjj
            exact hxA hxA'
          · rcases hcl j (Finset.mem_filter.mp hj).1 j' (Finset.mem_filter.mp hj').1 hjj with h | h
            · exact hxA ((h.2.2.2 x hx hx').mpr hxA')
            · omega
      have BLeq : BL = Finset.univ.filter (fun j : Fin K => j.val < M ∧ agrees s j) := by
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_filter.mp hj).2, agr j hj⟩
        · rw [cardLp, eqL]
      refine ⟨s, ?_⟩
      rw [encApp]
      ext j
      rw [memEnc]
      by_cases hj : j.val < M
      · have e : j ∈ B ↔ j ∈ BL := by simp [BL, hj]
        rw [e, BLeq]
        have : ¬ M ≤ j.val := by omega
        simp [hj, this]
      · have e : j ∈ B ↔ j ∈ BF := by simp [BF]; intro _; omega
        rw [e, eqF]
        simp [Forced, hj]
    · rintro ⟨s, rfl⟩ i hi j hj hij
      rw [encApp, memEnc] at hi hj
      have bi : i.val < M + c := by rcases hi with h | h <;> omega
      have bj : j.val < M + c := by rcases hj with h | h <;> omega
      by_cases hiM : i.val < M
      · by_cases hjM : j.val < M
        · left
          have ai : agrees s i := by
            rcases hi with h | h
            · exact h.2
            · omega
          have aj : agrees s j := by
            rcases hj with h | h
            · exact h.2
            · omega
          refine ⟨hiM, hjM, fun he => hij (F6 s i j hiM hjM he ai aj), ?_⟩
          intro x hxi hxj
          have e1 := ai x hxi
          have e2 := aj x hxj
          simp only [word] at e1 e2
          rw [e1] at e2
          simpa using e2
        · right
          exact ⟨bi, bj, by omega⟩
      · right
        exact ⟨bi, bj, by omega⟩
  · intro j hj
    have hjM : j.val < M := by simpa [live] using hj
    refine ⟨(F1 j hjM).1, fun s => ?_⟩
    rw [encApp, memEnc]
    constructor
    · rintro (h | h)
      · exact h.2
      · omega
    · intro h
      exact Or.inl ⟨hjM, h⟩
  · intro U hU a
    obtain ⟨j, hj, h1, h2⟩ := F5 U hU a
    refine ⟨j, ⟨by simpa [live] using hj, h1, fun i hi => (h2 i (by rw [h1]; exact hi)).symm⟩, ?_⟩
    rintro j' ⟨hj', h1', h2'⟩
    have hj'M : j'.val < M := by simpa [live] using hj'
    exact F6 a j' j hj'M hj (h1'.trans h1.symm) (fun i hi => (h2' i (by rw [← h1']; exact hi)).symm) h2
  · intro X hX U hU hXU pat
    have hXc : X.card = r := (Finset.mem_powersetCard.mp hX).2
    let bad := Finset.univ.filter
      (fun j : Fin K => j.val < M ∧ scope j = U ∧ ∀ i ∈ X, word j i = pat i)
    have memBad : ∀ j, j ∈ bad ↔ j.val < M ∧ scope j = U ∧ ∀ i ∈ X, word j i = pat i := by
      intro j
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨bad, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [memBad] at hj
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj.1
    · rw [← hXc, ← Finset.card_sdiff_of_subset hXU, ← Finset.card_powerset]
      apply Finset.card_bij (fun j _ => A j \ X)
      · intro j hj
        rw [memBad] at hj
        rw [Finset.mem_powerset]
        have : A j ⊆ U := hj.2.1 ▸ (F1 j hj.1).2
        exact Finset.sdiff_subset_sdiff this le_rfl
      · intro i hi j hj he
        rw [memBad] at hi hj
        apply F2 i j hi.1 hj.1 (hi.2.1.trans hj.2.1.symm)
        ext x
        by_cases hx : x ∈ X
        · have e1 := hi.2.2 x hx
          have e2 := hj.2.2 x hx
          simp only [word] at e1 e2
          rw [← e2] at e1
          simpa using e1
        · have := congrArg (fun S => x ∈ S) he
          simpa [hx] using this
      · intro Y hY
        rw [Finset.mem_powerset] at hY
        have hsub : Y ∪ X.filter (fun i => pat i = true) ⊆ U := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_sdiff.mp (hY h)).1
          · exact hXU (Finset.mem_filter.mp h).1
        obtain ⟨j, hj, h1, h2⟩ := F3 U hU _ hsub
        refine ⟨j, ?_, ?_⟩
        · rw [memBad]
          refine ⟨hj, h1, fun i hi => ?_⟩
          have hiY : i ∉ Y := fun h => (Finset.mem_sdiff.mp (hY h)).2 hi
          simp only [word, h2, Finset.mem_union, hiY, Finset.mem_filter, hi, true_and, false_or]
          cases pat i <;> rfl
        · simp only [h2]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨h | h, hx⟩
            · exact h
            · exact absurd h.1 hx
          · intro h
            exact ⟨Or.inl h, (Finset.mem_sdiff.mp (hY h)).2⟩
    · intro j hj
      rw [memBad] at hj
      exact hj.2.1
    · intro s
      constructor
      · intro hs
        obtain ⟨j, hj, h1, h2⟩ := F5 U hU s
        rw [Finset.not_disjoint_iff]
        refine ⟨j, ?_, ?_⟩
        · rw [encApp, memEnc]
          exact Or.inl ⟨hj, h2⟩
        · rw [memBad]
          refine ⟨hj, h1, fun i hi => ?_⟩
          rw [← hs i hi]
          exact (h2 i (by rw [h1]; exact hXU hi)).symm
      · intro hnd i hi
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨j, hj1, hj2⟩ := hnd
        rw [encApp, memEnc] at hj1
        rw [memBad] at hj2
        have aj : agrees s j := by
          rcases hj1 with h | h
          · exact h.2
          · omega
        rw [aj i (by rw [hj2.2.1]; exact hXU hi)]
        exact hj2.2.2 i hi

end Glue
end PEqualNP.Outside.L_meta_60511


theorem PEqualNP.Outside.L_meta_60511 : (∀ v r : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  2 ≤ r → r ≤ v →
  let I := Fin v
  let layer := (Finset.univ : Finset I).powersetCard r
  ∀ D : Finset (Finset I), (∀ U ∈ D, U.card = r ∨ U.card = r+1) →
    (∀ X ∈ layer, ∃ U ∈ D, X ⊆ U) →
    let M := ∑ U ∈ D, 2^U.card
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ ∀ n : Nat,
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (demand : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < demand →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let K := 2*k+1
  let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (B : Finset (Fin K)) =>
    B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
        if j = z then i ∈ B else i ∈ F j)
      valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
  let uniform := fun (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) =>
    T.card ≤ K^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧
      ∀ j : Fin P, j ∉ T → F j = ∅
  K^7 ≤ P →
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (enc : (I → Bool) ↪ Finset (Fin K)) (live : Finset (Fin K))
      (scope : Fin K → Finset I) (word : Fin K → I → Bool),
      uniform T z F ∧ live.card = M ∧ (∀ B, physical z F d B ↔ ∃ s, enc s = B) ∧
      (∀ j ∈ live, scope j ∈ D ∧ ∀ s : I → Bool,
        j ∈ enc s ↔ ∀ i ∈ scope j, s i = word j i) ∧
      (∀ U ∈ D, ∀ a : I → Bool, ∃! j : Fin K,
        j ∈ live ∧ scope j = U ∧ ∀ i ∈ U, word j i = a i) ∧
      ∀ X ∈ layer, ∀ U ∈ D, X ⊆ U → ∀ pat : I → Bool,
        ∃ bad ⊆ live, bad.card = 2^(U.card-r) ∧ (∀ j ∈ bad, scope j = U) ∧
          ∀ s : I → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) := by
  intro v r hr hrv I layer D hD hcov M
  classical
  have hMD : D.card ≤ M := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun U _ => Nat.one_le_two_pow)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M+3) (by omega)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  refine ⟨(p+1)/2, by omega, by omega, ?_⟩
  intro n W bit neg raw need keeps valid b P row lo hi block K physical uniform hKP
  have h2k : 2*((p+1)/2) = p+1 := by omega
  obtain ⟨adj, enc, live, scope, word, hcard, hcl, hlive, hlv, huniq, hbad⟩ :=
    PEqualNP.Outside.L_meta_60511.Glue.core v r (by omega) hrv D hcov ((p+1)/2) (2*((p+1)/2)+1)
      (by omega) (by omega) ((Nat.add_le_add (le_of_eq rfl) (Nat.sub_le _ _) : _ ≤ M + (p+1)/2).trans (by omega))
  let N : Finset (Finset (Fin K)) := (Finset.univ.powersetCard 2).filter
    (fun e => ¬ ∀ i ∈ e, ∀ j ∈ e, i ≠ j → adj i j)
  have hN : ∀ e ∈ N, e.card = 2 := fun e he =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hNiff : ∀ B : Finset (Fin K), (∀ e ∈ N, ¬ e ⊆ B) ↔ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → adj i j := by
    intro B
    constructor
    · intro h i hi j hj hij
      by_contra hn
      refine h {i, j} (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hij⟩, ?_⟩) ?_
      · intro hall
        exact hn (hall i (by simp) j (by simp) hij)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hi
        · exact hj
    · intro h e he heB
      exact (Finset.mem_filter.mp he).2 (fun i hi j hj hij => h i (heB hi) j (heB hj) hij)
  have hq : Nat.Prime (2*((p+1)/2)-1) := by
    rw [show 2*((p+1)/2)-1 = p by omega]
    exact hp
  have hNc : N.card ≤ (2*((p+1)/2)+1) * (2*((p+1)/2)+1) := by
    calc N.card ≤ (Finset.univ.powersetCard 2 : Finset (Finset (Fin K))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = (2*((p+1)/2)+1).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2*((p+1)/2)+1) * (2*((p+1)/2)+1) := by
          rw [Nat.choose_two_right]
          exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hLK : 1 + N.card * ((p+1)/2*((p+1)/2-1) + ((p+1)/2-2)*((p+1)/2+1)) *
      ((2*((p+1)/2)-1)*(2*((p+1)/2)-1-1)) ≤ K^7 := by
    show _ ≤ (2*((p+1)/2)+1)^7
    generalize hkk : (p+1)/2 = k at hNc ⊢
    have hk2 : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    have e3 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    have e4 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
    rw [e1, e2, e3, e4]
    have hX : (m+2)*(m+1) + m*(m+2+1) ≤ (2*(m+2)+1)*(2*(m+2)+1) := by nlinarith
    have hY : (2*m+3)*(2*m+2) ≤ (2*(m+2)+1)*(2*(m+2)+1) := by nlinarith
    have h6 := Nat.mul_le_mul (Nat.mul_le_mul hNc hX) hY
    set t := 2*(m+2)+1 with ht
    have htp : 2 ≤ t := by omega
    have hpos : 0 < (t*t)*(t*t)*(t*t) := by positivity
    have e7 : t^7 = t * ((t*t)*(t*t)*(t*t)) := by ring
    rw [e7]
    nlinarith
  obtain ⟨T, z, F, hT, hz, hFz, hFc, hout, hphys⟩ :=
    PEqualNP.Outside.L_meta_60511.Aux.twoLoss n b row ((p+1)/2) (by omega) hq N hN (le_trans hLK hKP)
  refine ⟨T, z, F, ((p+1)/2-1)*(1 + N.card * ((p+1)/2*((p+1)/2-1) + ((p+1)/2-2)*((p+1)/2+1)) *
      ((2*((p+1)/2)-1)*(2*((p+1)/2)-1-1))) - N.card*((p+1)/2*((p+1)/2-1))*((p+1)/2-2)*(2*((p+1)/2)-1-1)
      - (p+1)/2*((p+1)/2-1)*(2*((p+1)/2)-1-1)*((p+1)/2+1),
    enc, live, scope, word, ⟨by rw [hT]; exact hLK, hz, hFz, hFc, hout⟩, hlive, ?_, hlv, huniq, hbad⟩
  intro B
  constructor
  · rintro ⟨hBk, hH⟩
    exact (hcl B hBk).mp ((hNiff B).mp (((hphys B hBk).2).mp hH))
  · rintro ⟨s, rfl⟩
    have hBk := hcard s
    exact ⟨hBk, ((hphys _ hBk).2).mpr ((hNiff _).mpr ((hcl _ hBk).mpr ⟨s, rfl⟩))⟩
