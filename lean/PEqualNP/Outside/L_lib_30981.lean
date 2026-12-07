import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_30981_aux

abbrev Vertex := Fin 25

def base : List (List Nat) :=
  [[1, 5], [2, 8], [3, 12], [4, 16], [0, 18], [1, 6], [2, 7], [1, 2], [2, 9, 24], [3, 10], [2, 11], [2, 3], [3, 13], [4, 14], [3, 15], [3, 4], [4, 17], [0, 4], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1], [3, 10]]

def baseEdge (v w : Vertex) : Prop := w.val ∈ base.getD v.val []

instance (v w : Vertex) : Decidable (baseEdge v w) := by
  unfold baseEdge
  infer_instance

abbrev Domains := Vertex → Nat

def inMask (mask : Nat) (v : Vertex) : Prop := mask.testBit v.val = true

instance (mask : Nat) (v : Vertex) : Decidable (inMask mask v) := by
  unfold inMask
  infer_instance

def initial : Domains := fun v =>
  ([33554396, 33554169, 33550323, 33488871, 33292270, 33554333, 33554235, 33554297, 256, 33552887, 33551355, 33552371, 33542135, 33529839, 33505271, 33521639, 33357807, 33423342, 32767998, 31981565, 30408702, 27262973, 20971518, 25165820, 16776183] : List Nat).getD v.val 0

def needsArc (v : Vertex) : Prop := v ≠ 8

instance (v : Vertex) : Decidable (needsArc v) := by
  unfold needsArc
  infer_instance

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 14 = true ∧ color mask 22 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ (needsArc v ∧ w = extra v)

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    (needsArc v ∧ ∀ w : Vertex, inMask (D v) w → color mask v = color mask w)

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w,he,hc⟩ | ⟨hv,hc⟩
  · exact ⟨w,Or.inl he,hc⟩
  · exact ⟨extra v,Or.inr ⟨hv,rfl⟩,hc _ (hf v)⟩

def tighten (D : Domains) (mask : Nat) (i : Vertex) : Domains := fun v =>
  if v = i then D v &&& (if color mask v then 33554431 ^^^ mask else mask) else D v

private theorem tightenKeepsCrossColor {D : Domains} {mask : Nat} {i v w : Vertex}
    (hd : inMask (D v) w) (hc : v = i → color mask v ≠ color mask w) :
    inMask (tighten D mask i v) w := by
  by_cases hv : v = i
  · subst v
    have hc' := hc rfl
    have full : (33554431 : Nat).testBit w.val = true :=
      (by decide +kernel : ∀ j : Vertex, (33554431 : Nat).testBit j.val = true) w
    change (D i).testBit w.val = true at hd
    unfold inMask tighten
    rw [ite_eq_left rfl, Nat.testBit_and, hd, Bool.true_and]
    by_cases hside : color mask i = true
    · have hother : color mask w = false := by cases hw : color mask w <;> simp_all
      rw [ite_eq_left hside, Nat.testBit_xor, full]
      change (true ^^ color mask w) = true
      rw [hother] <;> decide
    · have hother : color mask w = true := by cases hw : color mask w <;> simp_all
      rw [ite_eq_right hside]
      exact hother
  · simpa only [tighten, ite_eq_right hv] using hd

def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ needsArc i ∧ (∀ v, v ≠ i → Covered D mask v)

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

def chooseOnly (D : Domains) (i w : Vertex) : Domains := fun v =>
  if v = i then 2 ^ w.val else D v

def excludeChoice (D : Domains) (i w : Vertex) : Domains := fun v =>
  if v = i then D v &&& (33554431 ^^^ (2 ^ w.val)) else D v

private theorem fitsChosen {D : Domains} {extra : Vertex → Vertex} {i w : Vertex}
    (hf : Fits D extra) (he : extra i = w) : Fits (chooseOnly D i w) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    unfold inMask chooseOnly
    rw [ite_eq_left rfl, he] <;> exact Nat.testBit_two_pow_self
  · simpa only [chooseOnly, ite_eq_right hv] using hf v

private theorem fitsExcluded {D : Domains} {extra : Vertex → Vertex} {i w : Vertex}
    (hf : Fits D extra) (he : extra i ≠ w) : Fits (excludeChoice D i w) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    have old : (D i).testBit (extra i).val = true := hf i
    have full : (33554431 : Nat).testBit (extra i).val = true :=
      (by decide +kernel : ∀ j : Vertex, (33554431 : Nat).testBit j.val = true) (extra i)
    have different : w.val ≠ (extra i).val := fun e => he (Fin.ext e.symm)
    unfold inMask excludeChoice
    rw [ite_eq_left rfl, Nat.testBit_and, old, Bool.true_and, Nat.testBit_xor, full,
      Nat.testBit_two_pow_of_ne different] <;> decide
  · simpa only [excludeChoice, ite_eq_right hv] using hf v

inductive PartitionProof
  | finish (mask : Nat)
  | dead (i : Vertex)
  | exclude (mask : Nat) (i : Vertex) (rest : PartitionProof)
  | split (i w : Vertex) (yes no : PartitionProof)

def verify : Domains → PartitionProof → Bool
  | D, .finish mask => decide (Finish D mask)
  | D, .dead i => D i == 0
  | D, .exclude mask i rest =>
    decide (StepOK D mask i) && verify (tighten D mask i) rest
  | D, .split i w yes no => verify (chooseOnly D i w) yes && verify (excludeChoice D i w) no

theorem certificate_sound (D : Domains) (plan : PartitionProof)
    (h : verify D plan = true) (extra : Vertex → Vertex)
    (hf : Fits D extra) : ∃ mask, Stable extra mask := by
  induction plan generalizing D with
  | finish mask =>
    have hfin : Finish D mask := of_decide_eq_true h
    exact ⟨mask,hfin.1,fun v => internal_arc hf (hfin.2 v)⟩
  | dead i =>
    have empty : D i = 0 := beq_iff_eq.mp h
    have present : (D i).testBit (extra i).val = true := hf i
    rw [empty, Nat.zero_testBit] at present
    contradiction
  | exclude mask i rest ih =>
    obtain ⟨hstep,hrest⟩ := Bool.and_eq_true_iff.mp h
    have hc : StepOK D mask i := of_decide_eq_true hstep
    obtain ⟨ha,hi,hcover⟩ := hc
    by_cases he : color mask i = color mask (extra i)
    · refine ⟨mask,ha,fun v => ?_⟩
      by_cases hv : v = i
      · subst v
        exact ⟨extra i,Or.inr ⟨hi,rfl⟩,he⟩
      · exact internal_arc hf (hcover v hv)
    · exact ih (tighten D mask i) hrest
        (fun v => tightenKeepsCrossColor (hf v) (fun hv => by subst v; exact he))
  | split i w yes no ihYes ihNo =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : extra i = w
    · exact ihYes (chooseOnly D i w) hy (fitsChosen hf he)
    · exact ihNo (excludeChoice D i w) hn (fitsExcluded hf he)

set_option maxRecDepth 20000 in
def certificate : PartitionProof :=
  PartitionProof.exclude 901914 13 (
  PartitionProof.exclude 910106 12 (
  PartitionProof.exclude 914202 2 (
  PartitionProof.exclude 520317 11 (
  PartitionProof.exclude 522365 10 (
  PartitionProof.exclude 17694494 7 (
  PartitionProof.exclude 17300605 9 (
  PartitionProof.exclude 523901 24 (
  PartitionProof.exclude 17694622 6 (
  PartitionProof.exclude 3989520 21 (
  PartitionProof.exclude 17301373 1 (
  PartitionProof.exclude 17694686 5 (
  PartitionProof.exclude 1892368 20 (
  PartitionProof.exclude 17694718 0 (
  PartitionProof.exclude 843792 19 (
  PartitionProof.exclude 213512 17 (
  PartitionProof.exclude 319504 18 (
  PartitionProof.exclude 57360 4 (
  PartitionProof.exclude 82440 16 (
  PartitionProof.exclude 16904 3 (
  PartitionProof.exclude 18874367 23 (
  PartitionProof.exclude 17629182 0 (
  PartitionProof.exclude 213513 0 (
  PartitionProof.exclude 213769 0 (
  PartitionProof.exclude 215561 0 (
  PartitionProof.exclude 246281 0 (
  PartitionProof.exclude 16993801 0 (
  PartitionProof.exclude 17039229 1 (
  PartitionProof.exclude 18874333 1 (
  PartitionProof.exclude 16998253 1 (
  PartitionProof.exclude 16994157 1 (
  PartitionProof.exclude 843794 1 (
  PartitionProof.exclude 18874361 2 (
  PartitionProof.exclude 17690906 2 (
  PartitionProof.exclude 848666 2 (
  PartitionProof.exclude 848916 19 (
  PartitionProof.exclude 1897492 20 (
  PartitionProof.exclude 3994644 21 (
  PartitionProof.exclude 845302 0 (
  PartitionProof.exclude 17160 3 (
  PartitionProof.exclude 18952 3 (
  PartitionProof.exclude 49672 3 (
  PartitionProof.exclude 16797192 3 (
  PartitionProof.exclude 541450 3 (
  PartitionProof.exclude 541578 3 (
  PartitionProof.exclude 2638602 3 (
  PartitionProof.exclude 3687178 3 (
  PartitionProof.exclude 803594 3 (
  PartitionProof.exclude 8930058 3 (
  PartitionProof.exclude 17194 3 (
  PartitionProof.exclude 521333 3 (
  PartitionProof.exclude 16940909 1 (
  PartitionProof.exclude 61456 4 (
  PartitionProof.exclude 62484 4 (
  PartitionProof.exclude 64532 4 (
  PartitionProof.exclude 62996 4 (
  PartitionProof.exclude 16839700 4 (
  PartitionProof.exclude 61716 4 (
  PartitionProof.exclude 62548 4 (
  PartitionProof.exclude 62580 4 (
  PartitionProof.exclude 62676 4 (
  PartitionProof.exclude 17629150 5 (
  PartitionProof.exclude 213545 5 (
  PartitionProof.exclude 213801 5 (
  PartitionProof.exclude 17005677 9 (
  PartitionProof.exclude 227437 10 (
  PartitionProof.exclude 225389 11 (
  PartitionProof.exclude 215593 5 (
  PartitionProof.exclude 246313 5 (
  PartitionProof.exclude 16993833 5 (
  PartitionProof.exclude 228973 24 (
  PartitionProof.exclude 845270 5 (
  PartitionProof.exclude 17629086 6 (
  PartitionProof.exclude 213609 6 (
  PartitionProof.exclude 213865 6 (
  PartitionProof.exclude 215657 6 (
  PartitionProof.exclude 246377 6 (
  PartitionProof.exclude 16993897 6 (
  PartitionProof.exclude 845206 6 (
  PartitionProof.exclude 17628958 7 (
  PartitionProof.exclude 213737 7 (
  PartitionProof.exclude 18873841 3 (
  PartitionProof.exclude 213993 7 (
  PartitionProof.exclude 18874105 2 (
  PartitionProof.exclude 2090101 3 (
  PartitionProof.exclude 215785 7 (
  PartitionProof.exclude 246505 7 (
  PartitionProof.exclude 16994025 7 (
  PartitionProof.exclude 16862990 16 (
  PartitionProof.exclude 16994062 17 (
  PartitionProof.exclude 844822 7 (
  PartitionProof.exclude 2089721 12 (
  PartitionProof.exclude 16940141 9 (
  PartitionProof.exclude 16997485 9 (
  PartitionProof.exclude 18873565 9 (
  PartitionProof.exclude 16993389 9 (
  PartitionProof.exclude 844562 9 (
  PartitionProof.exclude 161901 10 (
  PartitionProof.exclude 219245 10 (
  PartitionProof.exclude 2095325 10 (
  PartitionProof.exclude 215149 10 (
  PartitionProof.exclude 845586 10 (
  PartitionProof.exclude 159853 11 (
  PartitionProof.exclude 217197 11 (
  PartitionProof.exclude 2093277 11 (
  PartitionProof.exclude 213101 11 (
  PartitionProof.exclude 847634 11 (
  PartitionProof.exclude 323612 18 (
  PartitionProof.exclude 28684 3 (
  PartitionProof.exclude 61468 4 (
  PartitionProof.exclude 127004 4 (
  PartitionProof.exclude 2089209 12 (
  PartitionProof.exclude 844570 12 (
  PartitionProof.exclude 836378 13 (
  PartitionProof.exclude 17678618 13 (
  PartitionProof.exclude 24576 14 (
  PartitionProof.exclude 28672 14 (
  PartitionProof.exclude 29700 14 (
  PartitionProof.exclude 31748 14 (
  PartitionProof.exclude 16806916 14 (
  PartitionProof.exclude 30212 14 (
  PartitionProof.exclude 28932 14 (
  PartitionProof.exclude 29764 14 (
  PartitionProof.exclude 29796 14 (
  PartitionProof.exclude 29892 14 (
  PartitionProof.exclude 29797 14 (
  PartitionProof.exclude 1078373 14 (
  PartitionProof.exclude 291941 14 (
  PartitionProof.exclude 160869 14 (
  PartitionProof.exclude 226405 14 (
  PartitionProof.exclude 49152 15 (
  PartitionProof.exclude 57344 15 (
  PartitionProof.exclude 61440 15 (
  PartitionProof.exclude 62532 15 (
  PartitionProof.exclude 62564 15 (
  PartitionProof.exclude 62660 15 (
  PartitionProof.exclude 64580 15 (
  PartitionProof.exclude 16839748 15 (
  PartitionProof.exclude 63044 15 (
  PartitionProof.exclude 62565 15 (
  PartitionProof.exclude 1111141 15 (
  PartitionProof.exclude 324709 15 (
  PartitionProof.exclude 193637 15 (
  PartitionProof.exclude 259173 15 (
  PartitionProof.exclude 61700 15 (
  PartitionProof.exclude 16865038 16 (
  PartitionProof.exclude 16893710 16 (
  PartitionProof.exclude 18958094 16 (
  PartitionProof.exclude 25249550 16 (
  PartitionProof.exclude 94220 16 (
  PartitionProof.exclude 188432 4 (
  PartitionProof.exclude 475657 0 (
  PartitionProof.exclude 475689 5 (
  PartitionProof.exclude 475753 6 (
  PartitionProof.exclude 475881 7 (
  PartitionProof.exclude 82060 16 (
  PartitionProof.exclude 606986 16 (
  PartitionProof.exclude 869130 16 (
  PartitionProof.exclude 974866 1 (
  PartitionProof.exclude 975634 9 (
  PartitionProof.exclude 976658 10 (
  PartitionProof.exclude 978706 11 (
  PartitionProof.exclude 1962012 20 (
  PartitionProof.exclude 4059164 21 (
  PartitionProof.exclude 3752714 16 (
  PartitionProof.exclude 82730 16 (
  PartitionProof.exclude 455797 16 (
  PartitionProof.exclude 16996110 17 (
  PartitionProof.exclude 17024782 17 (
  PartitionProof.exclude 19089166 17 (
  PartitionProof.exclude 25380622 17 (
  PartitionProof.exclude 225292 17 (
  PartitionProof.exclude 57361 0 (
  PartitionProof.exclude 89709 24 (
  PartitionProof.exclude 62485 0 (
  PartitionProof.exclude 16992046 17 (
  PartitionProof.exclude 57393 5 (
  PartitionProof.exclude 62517 5 (
  PartitionProof.exclude 16797518 3 (
  PartitionProof.exclude 16863054 16 (
  PartitionProof.exclude 16994126 17 (
  PartitionProof.finish 62581)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem verified_certificate : verify initial certificate = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔
      (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v) :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔
    (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v)) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 25 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧
      (needsArc v → w.val ∈ M.getD v.val []) := by
    by_cases hv : needsArc v
    · have hsmall : (base.getD v.val []).toFinset.card = 2 :=
        (by decide +kernel : ∀ v : Vertex, needsArc v → (base.getD v.val []).toFinset.card = 2) v hv
      have hlarge := (hM v.val v.isLt).2.2
      have hcard : (base.getD v.val []).toFinset.card < (M.getD v.val []).toFinset.card := by omega
      obtain ⟨w,hwm,hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hm := List.mem_toFinset.mp hwm
      obtain ⟨hw,hd⟩ := (hM v.val v.isLt).2.1 w hm
      let u : Vertex := ⟨w,hw⟩
      have hne : u ≠ v := fun he => hd (congrArg Fin.val he)
      have hbase : ¬ baseEdge v u := fun h => hwn (List.mem_toFinset.mpr h)
      exact ⟨u,(initial_edges v u).mpr (by simp [hv,hne,hbase]),fun _ => hm⟩
    · exact ⟨v, (initial_edges v v).mpr (by simp [hv]), fun hn => (hv hn).elim⟩
  let extra (v : Vertex) := Classical.choose (pick v)
  have he (v : Vertex) := Classical.choose_spec (pick v)
  refine ⟨extra,fun v => (he v).1,fun v w hw => ?_⟩
  rcases hw with h | ⟨hv,rfl⟩
  · exact (hM v.val v.isLt).1 _ h
  · exact (he v).2 hv

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 22 ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
      ∀ i j, p i ≠ q j := by
  classical
  let step (v : Vertex) := Classical.choose (h.2 v)
  have hs (v : Vertex) := Classical.choose_spec (h.2 v)
  let walk (v : Vertex) (i : Nat) : Vertex := Nat.rec v (fun _ x => step x) i
  have hcol (v : Vertex) (i : Nat) : color mask (walk v i) = color mask v := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.symm.trans ih
  refine ⟨fun i => (walk 14 i).val,fun i => (walk 22 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 14 i) (step (walk 14 i)) (hs (walk 14 i)).1,
      hM (walk 22 i) (step (walk 22 i)) (hs (walk 22 i)).1⟩
  · intro i j heq
    have hv : walk 14 i = walk 22 j := Fin.ext heq
    have hh := (hcol 14 i).symm.trans ((congrArg (color mask) hv).trans (hcol 22 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_30981_aux

open PEqualNP.Outside.L_lib_30981_aux in
theorem PEqualNP.Outside.L_lib_30981 :
let N : List (List ℕ) := [[1, 5], [2, 8], [3, 12], [4, 16], [0, 18], [1, 6], [2, 7], [1, 2], [2, 9, 24], [3, 10], [2, 11], [2, 3], [3, 13], [4, 14], [3, 15], [3, 4], [4, 17], [0, 4], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1], [3, 10]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra,hfit,hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask,hstable⟩ := certificate_sound initial certificate verified_certificate extra hfit
  exact two_walks M hstable hArc
