import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29793_aux

-- The partition checker adapts the method in L-lib-29501, OpenGoat PR #220248.

abbrev Vertex := Fin 14
abbrev Domains := Vertex → Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2],
    [2, 3], [3, 11], [3, 4], [5, 6], [0, 6]]

def baseEdge (v w : Vertex) : Prop := w.val ∈ base.getD v.val []

instance (v w : Vertex) : Decidable (baseEdge v w) := by
  unfold baseEdge
  infer_instance

def inMask (mask : Nat) (v : Vertex) : Prop := mask.testBit v.val = true

instance (mask : Nat) (v : Vertex) : Decidable (inMask mask v) := by
  unfold inMask
  infer_instance

def initial : Domains := fun v =>
  ([16252, 15865, 15347, 16327, 12239, 8095, 16316, 15997, 16121, 15859, 13303,
    14311, 12191, 8126] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 4 = true ∧ color mask 6 = false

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
  restrict D i (if color mask i then 16383 ^^^ mask else mask)

private theorem tighten_fits {D : Domains} {mask : Nat} {i : Vertex} {extra : Vertex → Vertex}
    (hf : Fits D extra) (hc : color mask i ≠ color mask (extra i)) :
    Fits (tighten D mask i) extra := by
  apply restrict_fits hf
  by_cases hside : color mask i = true
  · have hother : color mask (extra i) = false := by cases hw : color mask (extra i) <;> simp_all
    have full : (16383 : Nat).testBit (extra i).val = true :=
      (by decide +kernel : ∀ j : Vertex, (16383 : Nat).testBit j.val = true) (extra i)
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

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 14 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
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
  [(2064, 4), (3088, 4), (3092, 4), (3348, 4), (3476, 4), (3477, 4),
   (4112, 12), (6160, 12), (7184, 12), (7188, 12), (7444, 12), (7572, 12),
   (7573, 12), (11669, 4), (11701, 3), (11709, 9), (12221, 1), (12223, 6),
   (15765, 12), (24, 4), (48, 5), (56, 5), (4120, 12), (4144, 5),
   (4626, 9), (6674, 9), (6682, 10), (7698, 9), (7702, 8), (7706, 2),
   (7958, 7), (8086, 0), (8087, 6), (8248, 13), (8249, 0), (8377, 7),
   (8633, 8), (12344, 13), (12345, 0), (12473, 7), (12729, 8), (16061, 1),
   (16189, 1), (16313, 2), (5654, 8), (5910, 7), (6038, 0), (6039, 6),
   (6678, 8), (6934, 7), (7062, 0), (7063, 6), (7198, 12), (7828, 1),
   (7952, 9), (8080, 9), (8081, 9), (9137, 3), (13201, 9), (13209, 11),
   (15253, 1), (15257, 10), (30, 4), (5680, 5), (5682, 5), (5780, 1),
   (8378, 13), (8506, 13), (8507, 6), (2096, 5), (3124, 5), (3509, 3),
   (10288, 13), (11193, 10), (11312, 13), (11316, 13), (11832, 2), (8251, 6)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem selected_verified :
    verify (restrict initial 11 514) selectedSteps 8752 = true := by
  decide +kernel

def otherSteps : List (Nat × Vertex) :=
  [(2064, 4), (3088, 4), (3092, 4), (3348, 4), (3476, 4), (3477, 4),
   (4112, 12), (6160, 12), (7184, 12), (7188, 12), (7444, 12), (7572, 12),
   (7573, 12), (11669, 4), (11701, 3), (11709, 9), (12221, 1), (12223, 6),
   (15765, 12), (24, 4), (48, 5), (536, 4), (538, 4), (4144, 5),
   (4634, 11), (6682, 10), (7706, 2), (7710, 8), (7966, 7), (8094, 0),
   (8095, 6), (8248, 13), (8249, 0), (8377, 7), (8633, 8), (8637, 9),
   (8760, 13), (8761, 0), (8762, 13), (8763, 6), (8889, 7), (9145, 8),
   (9149, 1), (15541, 3), (15549, 9), (15669, 3), (15677, 9), (15793, 3),
   (15796, 3), (15801, 2), (15804, 9), (16061, 1), (16189, 1), (16316, 1),
   (574, 5), (698, 5), (826, 5), (7349, 3), (7357, 9), (7869, 1),
   (8251, 6), (8755, 6), (8766, 13), (8890, 13), (9018, 13), (12848, 13),
   (12849, 0), (12977, 7), (13233, 8), (8629, 2), (11320, 2), (14773, 3),
   (1080, 5), (9272, 13), (9273, 0), (9401, 7), (9657, 8), (10298, 10),
   (10552, 10), (13365, 0), (13493, 7), (13621, 0), (14261, 1), (5270, 12),
   (5782, 12), (15516, 9), (16028, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem other_verified :
    verify (restrict initial 11 15869) otherSteps 9653 = true := by
  decide +kernel

theorem stable_partition (extra : Vertex → Vertex) (hf : Fits initial extra) :
    ∃ mask, Stable extra mask := by
  by_cases selected : inMask 514 (extra 11)
  · exact certificate_sound _ selectedSteps 8752 selected_verified extra (restrict_fits hf selected)
  · have complement : ∀ w : Vertex, ¬ inMask 514 w → inMask 15869 w := by decide +kernel
    exact certificate_sound _ otherSteps 9653 other_verified extra
      (restrict_fits hf (complement (extra 11) selected))

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  refine ⟨fun i => (walk 4 i).val, fun i => (walk 6 i).val, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨hM (walk 4 i) (step (walk 4 i)) (hs (walk 4 i)).1,
      hM (walk 6 i) (step (walk 6 i)) (hs (walk 6 i)).1⟩
  · intro i j heq
    have hv : walk 4 i = walk 6 j := Fin.ext heq
    have hh := (hcol 4 i).symm.trans ((congrArg (color mask) hv).trans (hcol 6 j))
    rw [h.1.1, h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_29793_aux

open PEqualNP.Outside.L_lib_29793_aux in
theorem PEqualNP.Outside.L_lib_29793 :
let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra, hfit, hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask, hstable⟩ := stable_partition extra hfit
  exact two_walks M hstable hArc
