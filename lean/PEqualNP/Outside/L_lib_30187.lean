import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30187_aux

-- The partition checker adapts the method in L-lib-29793, OpenGoat PR #221246.

abbrev Vertex := Fin 15
abbrev Domains := Vertex → Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6]]

def baseEdge (v w : Vertex) : Prop := w.val ∈ base.getD v.val []

instance (v w : Vertex) : Decidable (baseEdge v w) := by
  unfold baseEdge
  infer_instance

def inMask (mask : Nat) (v : Vertex) : Prop := mask.testBit v.val = true

instance (mask : Nat) (v : Vertex) : Decidable (inMask mask v) := by
  unfold inMask
  infer_instance

def initial : Domains := fun v =>
  ([32636, 32249, 30707, 28647, 24527, 32670, 32700, 32381, 32505, 31227, 31731,
    30695, 28623, 8159, 16287] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 1 = true ∧ color mask 9 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ w = extra v

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    ∀ w : Vertex, inMask (D v) w → color mask v = color mask w

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w, he, hc⟩ | hc
  · exact ⟨w, Or.inl he, hc⟩
  · exact ⟨extra v, Or.inr rfl, hc _ (hf v)⟩

def restrict (D : Domains) (i : Vertex) (allowed : Nat) : Domains := fun v =>
  if v = i then D v &&& allowed else D v

theorem restrict_fits {D : Domains} {i : Vertex} {allowed : Nat} {extra : Vertex → Vertex}
    (hf : Fits D extra) (h : inMask allowed (extra i)) : Fits (restrict D i allowed) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    have allowedBit : allowed.testBit (extra i).val = true := h
    have previousBit : (D i).testBit (extra i).val = true := hf i
    simp [restrict, inMask, allowedBit, previousBit]
  · simpa only [restrict, ite_eq_right hv] using hf v

def tighten (D : Domains) (mask : Nat) (i : Vertex) : Domains :=
  restrict D i (if color mask i then 32767 ^^^ mask else mask)

private theorem tighten_fits {D : Domains} {mask : Nat} {i : Vertex} {extra : Vertex → Vertex}
    (hf : Fits D extra) (hc : color mask i ≠ color mask (extra i)) :
    Fits (tighten D mask i) extra := by
  apply restrict_fits hf
  by_cases hside : color mask i = true
  · have hother : color mask (extra i) = false := by cases hw : color mask (extra i) <;> simp_all
    have full : (32767 : Nat).testBit (extra i).val = true :=
      (by decide +kernel : ∀ j : Vertex, (32767 : Nat).testBit j.val = true) (extra i)
    unfold inMask
    rw [ite_eq_left hside, Nat.testBit_xor, full]
    change (true ^^ color mask (extra i)) = true
    rw [hother] <;> decide
  · have hother : color mask (extra i) = true := by cases hw : color mask (extra i) <;> simp_all
    rwa [ite_eq_right hside]

def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ ∀ v, v ≠ i → Covered D mask v

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

/-- Each split either gives both walks or narrows the one remaining arc. -/
def verify : Domains → List (Nat × Vertex) → Nat → Bool
  | D, [], last => decide (Finish D last)
  | D, (mask, i) :: rest, last =>
      decide (StepOK D mask i) && verify (tighten D mask i) rest last

theorem certificate_sound (D : Domains) (steps : List (Nat × Vertex))
    (last : Nat) (h : verify D steps last = true) (extra : Vertex → Vertex)
    (hf : Fits D extra) : ∃ mask, Stable extra mask := by
  induction steps generalizing D with
  | nil =>
      have hfin : Finish D last := of_decide_eq_true h
      exact ⟨last, hfin.1, fun v => internal_arc hf (hfin.2 v)⟩
  | cons st rest ih =>
      obtain ⟨mask, i⟩ := st
      obtain ⟨hstep, hrest⟩ := Bool.and_eq_true_iff.mp h
      have hc : StepOK D mask i := of_decide_eq_true hstep
      obtain ⟨ha, hcover⟩ := hc
      by_cases he : color mask i = color mask (extra i)
      · refine ⟨mask, ha, fun v => ?_⟩
        by_cases hv : v = i
        · subst v
          exact ⟨extra i, Or.inr rfl, he⟩
        · exact internal_arc hf (hcover v hv)
      · exact ih (tighten D mask i) hrest (tighten_fits hf he)

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 15 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧ w.val ∈ M.getD v.val [] := by
    have hsmall : (base.getD v.val []).toFinset.card = 2 :=
      (by decide +kernel : ∀ v : Vertex, (base.getD v.val []).toFinset.card = 2) v
    have hlarge := (hM v.val v.isLt).2.2
    have hcard : (base.getD v.val []).toFinset.card < (M.getD v.val []).toFinset.card := by omega
    obtain ⟨w, hwm, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hm := List.mem_toFinset.mp hwm
    obtain ⟨hw, hd⟩ := (hM v.val v.isLt).2.1 w hm
    let u : Vertex := ⟨w, hw⟩
    have hne : u ≠ v := fun he => hd (congrArg Fin.val he)
    have hbase : ¬ baseEdge v u := fun h => hwn (List.mem_toFinset.mpr h)
    exact ⟨u, (initial_edges v u).mpr ⟨hne, hbase⟩, hm⟩
  let extra (v : Vertex) := Classical.choose (pick v)
  have he (v : Vertex) := Classical.choose_spec (pick v)
  refine ⟨extra, fun v => (he v).1, fun v w hw => ?_⟩
  rcases hw with h | rfl
  · exact (hM v.val v.isLt).1 _ h
  · exact (he v).2

def selectedSteps : List (Nat × Vertex) :=
  [(26710, 8), (26966, 7), (27094, 0), (27095, 5), (27127, 12), (31223, 3),
    (31231, 10), (6, 2), (1026, 10), (1034, 3), (1090, 10), (1098, 3),
    (5130, 12), (5162, 5), (5163, 6), (5194, 12), (5226, 14), (10647, 13),
    (17474, 10), (17482, 3), (21578, 12), (21610, 13), (25666, 10), (25674, 3),
    (25682, 10), (25690, 11), (27031, 14), (27730, 10), (27738, 2), (29770, 12),
    (29802, 4), (14, 3), (1091, 10), (1099, 3), (1154, 10), (1162, 3),
    (1282, 10), (1290, 3), (5155, 6), (5195, 12), (5218, 14), (5258, 12),
    (5290, 5), (5386, 12), (5418, 5), (10655, 13), (13402, 11), (15450, 2),
    (21594, 11), (23642, 2), (25714, 10), (27119, 4), (29722, 11)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem selected_verified :
    verify (restrict initial 1 1024) selectedSteps 29778 = true := by
  decide +kernel

def otherSteps : List (Nat × Vertex) :=
  [(66, 1), (16450, 1), (24642, 1), (24658, 1), (26706, 1), (26710, 8),
    (26966, 7), (27094, 0), (27095, 5), (27127, 12), (31223, 3), (31231, 10),
    (3, 1), (6, 2), (130, 1), (258, 1), (4138, 5), (4139, 6),
    (4202, 14), (10647, 13), (20586, 13), (27031, 14), (28778, 4), (28794, 11),
    (30842, 2), (31207, 4), (4266, 5), (4394, 5), (98, 1), (487, 2),
    (2439, 11), (2455, 4), (2535, 11), (2551, 12), (4106, 12), (4170, 12),
    (29175, 3), (4171, 12), (4234, 12), (4362, 12), (12378, 11), (14426, 2),
    (20570, 11), (22598, 8), (22618, 2), (22854, 7), (22982, 0), (22983, 5),
    (24698, 1), (30786, 12), (32243, 3), (4131, 6), (4194, 14), (20578, 13),
    (28754, 3), (4102, 2), (4110, 10), (5134, 9), (6150, 8), (6178, 5),
    (6406, 7), (6534, 0), (6535, 6), (6599, 5), (8278, 13), (12306, 3),
    (16470, 4), (20562, 3), (24654, 10), (24790, 0), (25678, 9), (25686, 9)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem other_verified :
    verify (restrict initial 1 31743) otherSteps 24662 = true := by
  decide +kernel

theorem stable_partition (extra : Vertex → Vertex) (hf : Fits initial extra) :
    ∃ mask, Stable extra mask := by
  by_cases selected : inMask 1024 (extra 1)
  · exact certificate_sound _ selectedSteps 29778 selected_verified extra (restrict_fits hf selected)
  · have complement : ∀ w : Vertex, ¬ inMask 1024 w → inMask 31743 w := by decide +kernel
    exact certificate_sound _ otherSteps 24662 other_verified extra
      (restrict_fits hf (complement (extra 1) selected))

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
      (∀ i, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      ∀ i j, p i ≠ q j := by
  classical
  let step (v : Vertex) := Classical.choose (h.2 v)
  have hs (v : Vertex) := Classical.choose_spec (h.2 v)
  let walk (v : Vertex) (i : Nat) : Vertex := Nat.rec v (fun _ x => step x) i
  have hcol (v : Vertex) (i : Nat) : color mask (walk v i) = color mask v := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.symm.trans ih
  refine ⟨fun i => (walk 1 i).val, fun i => (walk 9 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨hM (walk 1 i) (step (walk 1 i)) (hs (walk 1 i)).1,
      hM (walk 9 i) (step (walk 9 i)) (hs (walk 9 i)).1⟩
  · intro i j heq
    have hv : walk 1 i = walk 9 j := Fin.ext heq
    have hh := (hcol 1 i).symm.trans ((congrArg (color mask) hv).trans (hcol 9 j))
    rw [h.1.1, h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_30187_aux

open PEqualNP.Outside.L_lib_30187_aux in
theorem PEqualNP.Outside.L_lib_30187 :
let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra, hfit, hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask, hstable⟩ := stable_partition extra hfit
  exact two_walks M hstable hArc
