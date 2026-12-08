import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_29211_aux

abbrev Vertex := Fin 13

def base : List (List Nat) :=
  [[6, 12], [8, 9], [4, 5], [0, 5], [3, 5], [0, 11], [1, 7], [1, 2], [2, 9, 10], [2, 4, 10], [2, 4], [0, 6], [6, 7]]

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
  ([4030,7421,8139,8150,8135,6110,7997,8057,256,512,7147,6078,3903] : List Nat).getD v.val 0

def needsArc (v : Vertex) : Prop := v ≠ 8 ∧ v ≠ 9

instance (v : Vertex) : Decidable (needsArc v) := by
  unfold needsArc
  infer_instance

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 0 = true ∧ color mask 3 = false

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
  if v = i then D v &&& (if color mask v then 8191 ^^^ mask else mask) else D v

private theorem tightenKeepsCrossColor {D : Domains} {mask : Nat} {i v w : Vertex}
    (hd : inMask (D v) w) (hc : v = i → color mask v ≠ color mask w) :
    inMask (tighten D mask i v) w := by
  by_cases hv : v = i
  · subst v
    have hc' := hc rfl
    have full : (8191 : Nat).testBit w.val = true :=
      (by decide +kernel : ∀ j : Vertex, (8191 : Nat).testBit j.val = true) w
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
  if v = i then D v &&& (8191 ^^^ (2 ^ w.val)) else D v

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
    have full : (8191 : Nat).testBit (extra i).val = true :=
      (by decide +kernel : ∀ j : Vertex, (8191 : Nat).testBit j.val = true) (extra i)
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
  PartitionProof.exclude 4261 3 (
    PartitionProof.exclude 3683 10 (
    PartitionProof.exclude 2147 1 (
    PartitionProof.exclude 2931 2 (
    PartitionProof.exclude 7111 5 (
    PartitionProof.exclude 2145 6 (
    PartitionProof.exclude 4225 7 (
    PartitionProof.exclude 33 0 (
    PartitionProof.exclude 2081 0 (
    PartitionProof.exclude 4229 2 (
    PartitionProof.exclude 49 0 (
    PartitionProof.exclude 1073 0 (
    PartitionProof.exclude 4485 2 (
    PartitionProof.exclude 1329 0 (
    PartitionProof.exclude 4741 2 (
    PartitionProof.exclude 561 0 (
    PartitionProof.exclude 6599 5 (
    PartitionProof.exclude 6855 5 (
    PartitionProof.exclude 3427 10 (
    PartitionProof.exclude 4097 12 (
    PartitionProof.split 2 1
      (PartitionProof.exclude 4551 11 (
    PartitionProof.exclude 113 6 (
    PartitionProof.exclude 625 6 (
    PartitionProof.exclude 1137 6 (
    PartitionProof.exclude 3441 6 (
    PartitionProof.exclude 4487 6 (
    PartitionProof.exclude 6245 3 (
    PartitionProof.exclude 4807 11 (
    PartitionProof.split 3 2
      (PartitionProof.exclude 6321 7 (
    PartitionProof.exclude 6371 1 (
    PartitionProof.exclude 6241 6 (
    PartitionProof.exclude 4755 4 (
    PartitionProof.exclude 5011 4 (
    PartitionProof.exclude 5779 4 (
    PartitionProof.exclude 2133 5 (
    PartitionProof.exclude 6803 4 (
    PartitionProof.exclude 85 11 (
    PartitionProof.exclude 4145 12 (
    PartitionProof.exclude 595 4 (
    PartitionProof.exclude 21 0 (
    PartitionProof.exclude 5763 10 (
    PartitionProof.finish 4245))))))))))))))
      (PartitionProof.exclude 2277 12 (
    PartitionProof.exclude 2919 7 (
    PartitionProof.exclude 37 0 (
    PartitionProof.exclude 165 0 (
    PartitionProof.exclude 2149 6 (
    PartitionProof.exclude 6209 5 (
    PartitionProof.exclude 4161 11 (
    PartitionProof.exclude 595 4 (
    PartitionProof.exclude 327 7 (
    PartitionProof.exclude 1489 4 (
    PartitionProof.exclude 455 12 (
    PartitionProof.finish 4615)))))))))))))))))))))
      (PartitionProof.split 2 6
      (PartitionProof.exclude 4293 11 (
    PartitionProof.exclude 595 4 (
    PartitionProof.exclude 563 0 (
    PartitionProof.exclude 851 4 (
    PartitionProof.exclude 1619 4 (
    PartitionProof.exclude 6341 5 (
    PartitionProof.split 0 2
      (PartitionProof.exclude 37 3 (
    PartitionProof.exclude 4659 12 (
    PartitionProof.exclude 6371 1 (
    PartitionProof.exclude 4273 7 (
    PartitionProof.exclude 7907 10 (
    PartitionProof.exclude 5427 12 (
    PartitionProof.exclude 21 4 (
    PartitionProof.exclude 149 4 (
    PartitionProof.exclude 6739 5 (
    PartitionProof.exclude 2069 4 (
    PartitionProof.finish 4245)))))))))))
      (PartitionProof.split 0 3
      (PartitionProof.split 3 2
      (PartitionProof.exclude 4659 12 (
    PartitionProof.exclude 6371 1 (
    PartitionProof.exclude 4273 7 (
    PartitionProof.exclude 7907 10 (
    PartitionProof.exclude 4245 4 (
    PartitionProof.exclude 2643 5 (
    PartitionProof.finish 6293)))))))
      (PartitionProof.split 3 7
      (PartitionProof.exclude 4659 12 (
    PartitionProof.exclude 3943 7 (
    PartitionProof.exclude 2663 7 (
    PartitionProof.exclude 5425 12 (
    PartitionProof.exclude 6243 1 (
    PartitionProof.exclude 2149 6 (
    PartitionProof.exclude 6241 6 (
    PartitionProof.exclude 4227 1 (
    PartitionProof.exclude 2405 6 (
    PartitionProof.exclude 2165 6 (
    PartitionProof.exclude 3173 6 (
    PartitionProof.exclude 5523 4 (
    PartitionProof.exclude 2661 6 (
    PartitionProof.exclude 6039 4 (
    PartitionProof.exclude 2643 5 (
    PartitionProof.finish 6803))))))))))))))))
      (PartitionProof.exclude 2535 12 (
    PartitionProof.exclude 2919 7 (
    PartitionProof.exclude 2149 6 (
    PartitionProof.exclude 2405 6 (
    PartitionProof.exclude 2165 6 (
    PartitionProof.exclude 3173 6 (
    PartitionProof.exclude 2277 12 (
    PartitionProof.exclude 2661 6 (
    PartitionProof.exclude 2663 7 (
    PartitionProof.exclude 2407 7 (
    PartitionProof.exclude 2273 12 (
    PartitionProof.exclude 455 11 (
    PartitionProof.exclude 4163 1 (
    PartitionProof.exclude 4691 4 (
    PartitionProof.exclude 4161 6 (
    PartitionProof.exclude 4227 1 (
    PartitionProof.exclude 4755 4 (
    PartitionProof.exclude 6039 4 (
    PartitionProof.exclude 6739 5 (
    PartitionProof.exclude 5763 10 (
    PartitionProof.exclude 6293 5 (
    PartitionProof.finish 2643))))))))))))))))))))))))
      (PartitionProof.exclude 131 1 (
    PartitionProof.exclude 165 3 (
    PartitionProof.exclude 4659 12 (
    PartitionProof.exclude 6243 1 (
    PartitionProof.exclude 6241 6 (
    PartitionProof.exclude 7779 10 (
    PartitionProof.exclude 4915 12 (
    PartitionProof.exclude 5683 12 (
    PartitionProof.exclude 6707 12 (
    PartitionProof.split 3 2
      (PartitionProof.exclude 691 6 (
    PartitionProof.exclude 177 7 (
    PartitionProof.exclude 1459 6 (
    PartitionProof.exclude 689 7 (
    PartitionProof.exclude 1201 7 (
    PartitionProof.exclude 2225 7 (
    PartitionProof.exclude 1457 7 (
    PartitionProof.exclude 2273 7 (
    PartitionProof.exclude 2375 5 (
    PartitionProof.exclude 327 11 (
    PartitionProof.exclude 723 4 (
    PartitionProof.exclude 4691 4 (
    PartitionProof.exclude 1699 10 (
    PartitionProof.exclude 149 4 (
    PartitionProof.exclude 2643 5 (
    PartitionProof.finish 2197))))))))))))))))
      (PartitionProof.exclude 2919 7 (
    PartitionProof.exclude 2149 6 (
    PartitionProof.exclude 2405 6 (
    PartitionProof.exclude 2165 6 (
    PartitionProof.exclude 3173 6 (
    PartitionProof.exclude 1427 4 (
    PartitionProof.exclude 5523 4 (
    PartitionProof.exclude 2661 6 (
    PartitionProof.exclude 3991 5 (
    PartitionProof.exclude 2643 4 (
    PartitionProof.finish 1943)))))))))))))))))))))))))))))
      (PartitionProof.exclude 627 11 (
    PartitionProof.exclude 6277 5 (
    PartitionProof.exclude 2643 4 (
    PartitionProof.exclude 819 0 (
    PartitionProof.exclude 6037 1 (
    PartitionProof.exclude 2899 4 (
    PartitionProof.exclude 3667 4 (
    PartitionProof.exclude 4161 6 (
    PartitionProof.exclude 4227 1 (
    PartitionProof.exclude 6039 6 (
    PartitionProof.exclude 193 7 (
    PartitionProof.exclude 4245 10 (
    PartitionProof.exclude 5763 6 (
    PartitionProof.exclude 7907 3 (
    PartitionProof.exclude 2407 7 (
    PartitionProof.exclude 37 0 (
    PartitionProof.exclude 3941 1 (
    PartitionProof.exclude 7619 5 (
    PartitionProof.exclude 5507 6 (
    PartitionProof.finish 3141)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem verified_certificate : verify initial certificate = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔
      (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v) :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔
    (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v)) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 13 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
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
    ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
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
  refine ⟨fun i => (walk 0 i).val,fun i => (walk 3 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 0 i) (step (walk 0 i)) (hs (walk 0 i)).1,
      hM (walk 3 i) (step (walk 3 i)) (hs (walk 3 i)).1⟩
  · intro i j heq
    have hv : walk 0 i = walk 3 j := Fin.ext heq
    have hh := (hcol 0 i).symm.trans ((congrArg (color mask) hv).trans (hcol 3 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_29211_aux

open PEqualNP.Outside.L_lib_29211_aux in
theorem PEqualNP.Outside.L_lib_29211 :
let N : List (List ℕ) := [[6, 12], [8, 9], [4, 5], [0, 5], [3, 5], [0, 11], [1, 7], [1, 2], [2, 9, 10], [2, 4, 10], [2, 4], [0, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra,hfit,hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask,hstable⟩ := certificate_sound initial certificate verified_certificate extra hfit
  exact two_walks M hstable hArc
