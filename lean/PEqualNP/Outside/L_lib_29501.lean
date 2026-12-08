import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29501_aux

abbrev Vertex := Fin 20

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]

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
  ([1042430,1040377,1048547,1048519,1032143,950239,1048127,655231,1046783,1047038,523262,2048,1044473,1040371,1032095,32768,982847,131072,785663,524284] : List Nat).getD v.val 0

def needsArc (v : Vertex) : Prop := v ≠ 11 ∧ v ≠ 15 ∧ v ≠ 17

instance (v : Vertex) : Decidable (needsArc v) := by
  unfold needsArc
  infer_instance

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 4 = true ∧ color mask 19 = false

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
  if v = i then D v &&& (if color mask v then 1048575 ^^^ mask else mask) else D v

private theorem tightenKeepsCrossColor {D : Domains} {mask : Nat} {i v w : Vertex}
    (hd : inMask (D v) w) (hc : v = i → color mask v ≠ color mask w) :
    inMask (tighten D mask i v) w := by
  by_cases hv : v = i
  · subst v
    have hc' := hc rfl
    have full : (1048575 : Nat).testBit w.val = true :=
      (by decide +kernel : ∀ j : Vertex, (1048575 : Nat).testBit j.val = true) w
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

def verify : Domains → List (Nat × Vertex) → Nat → Bool
  | D, [], last => decide (Finish D last)
  | D, (mask,i) :: rest, last => decide (StepOK D mask i) &&
      verify (tighten D mask i) rest last

theorem certificate_sound (D : Domains) (steps : List (Nat × Vertex))
    (last : Nat) (h : verify D steps last = true) (extra : Vertex → Vertex)
    (hf : Fits D extra) : ∃ mask, Stable extra mask := by
  induction steps generalizing D with
  | nil =>
    have hfin : Finish D last := of_decide_eq_true h
    exact ⟨last,hfin.1,fun v => internal_arc hf (hfin.2 v)⟩
  | cons st rest ih =>
    obtain ⟨mask,i⟩ := st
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

def propagation : List (Nat × Vertex) :=
  [(19797, 9), (19285, 18), (297653, 3), (412500, 7), (297661, 13), (412628, 16), (338621, 1),
    (510932, 5), (309951, 19), (281237, 14), (18517, 6), (264853, 4), (17748, 10), (16724, 8),
    (519166, 12), (523257, 2), (523262, 0), (519164, 1), (18773, 8), (305853, 1), (174781, 1),
    (307901, 1), (387325, 1), (166581, 3), (330421, 3), (299701, 3), (379125, 3), (510964, 3),
    (133781, 4), (137877, 4), (166549, 4), (3605, 4), (330389, 4), (24, 4), (512981, 5),
    (379093, 5), (248533, 5), (48, 5), (16432, 5), (19029, 6), (21077, 6), (84565, 6),
    (150101, 6), (51797, 6), (20053, 6), (281173, 6), (412565, 14), (396181, 4), (49264, 6),
    (414549, 7), (22869, 8), (150229, 16), (223805, 1), (215605, 3), (433073, 12), (426673, 0),
    (508657, 0), (114928, 7), (383729, 12), (178873, 2), (280789, 16), (84029, 13), (96319, 19),
    (174771, 19), (96318, 0), (309945, 2), (211641, 2), (176825, 2), (165296, 10), (22, 4),
    (16470, 6), (16472, 6), (84309, 8), (280917, 8), (149845, 8), (51541, 8), (16726, 8),
    (197040, 8), (16728, 8), (21845, 9), (17236, 18), (426672, 9), (377584, 9), (426928, 9),
    (62841, 2), (30041, 2), (427696, 10), (460464, 10), (427704, 10), (32086, 0), (427706, 10),
    (429754, 10), (30036, 1), (430771, 19), (30040, 2), (20498, 14), (21842, 10), (25944, 2),
    (430777, 12)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem verified_propagation : verify initial propagation 64881 = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔
      (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v) :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔
    (if needsArc v then w ≠ v ∧ ¬ baseEdge v w else w = v)) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 20 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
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
    ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 19 ∧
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
  refine ⟨fun i => (walk 4 i).val,fun i => (walk 19 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 4 i) (step (walk 4 i)) (hs (walk 4 i)).1,
      hM (walk 19 i) (step (walk 19 i)) (hs (walk 19 i)).1⟩
  · intro i j heq
    have hv : walk 4 i = walk 19 j := Fin.ext heq
    have hh := (hcol 4 i).symm.trans ((congrArg (color mask) hv).trans (hcol 19 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_29501_aux

open PEqualNP.Outside.L_lib_29501_aux in
theorem PEqualNP.Outside.L_lib_29501 :
let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra,hfit,hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask,hstable⟩ := certificate_sound initial propagation 64881 verified_propagation extra hfit
  exact two_walks M hstable hArc
