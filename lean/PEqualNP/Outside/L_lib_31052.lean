import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_31052_aux

abbrev Vertex := Fin 33

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 32], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [0, 2], [0, 1]]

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
  ([8589934580, 8589932537, 4294967290, 8589934565, 8589934539, 8589934493, 8589934395, 8589934205, 8589933819, 8589933053, 8589933561, 8589928443, 8589922302, 8589910011, 8589885438, 8589836283, 8589737982, 8589541371, 8589148158, 8588361723, 8586788862, 8583643131, 8577351678, 8564768763, 8539602942, 8489271291, 8388607998, 8187281403, 7784628222, 6979321851, 5368709118, 6442450938, 4294967292] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 6 = true ∧ color mask 29 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ w = extra v

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

def complement (mask : Nat) : Nat := 8589934591 ^^^ mask

theorem bit_complement (mask : Nat) (w : Vertex) :
    (complement mask).testBit w.val = !(mask.testBit w.val) := by
  have h : (8589934591 : Nat).testBit w.val = true :=
    (by decide +kernel : ∀ w : Vertex, (8589934591 : Nat).testBit w.val = true) w
  rw [complement, Nat.testBit_xor, h, Bool.true_xor]

def outside (mask : Nat) (v : Vertex) : Nat :=
  if color mask v then complement mask else mask

theorem bit_outside (mask : Nat) (v w : Vertex) :
    inMask (outside mask v) w ↔ color mask v ≠ color mask w := by
  unfold inMask outside
  cases hv : color mask v
  · change color mask w = true ↔ false ≠ color mask w
    cases color mask w <;> decide
  · change (complement mask).testBit w.val = true ↔ true ≠ color mask w
    rw [bit_complement]
    change (!color mask w) = true ↔ true ≠ color mask w
    cases color mask w <;> decide

-- Only vertices without an original arc of their own color need their new arc.
def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    D v &&& outside mask v = 0

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w, he, hc⟩ | hzero
  · exact ⟨w, Or.inl he, hc⟩
  · refine ⟨extra v, Or.inr rfl, ?_⟩
    by_contra hn
    have hb := (bit_outside mask v (extra v)).mpr hn
    have hf' := hf v
    unfold inMask at hb hf'
    have hz := congrArg (fun n : Nat => n.testBit (extra v).val) hzero
    simp [Nat.testBit_and, hf', hb] at hz

def restrict (D : Domains) (picks : Nat) (i : Vertex) : Domains := fun v =>
  if v = i then D v &&& picks else D v

theorem fits_restrict {D : Domains} {extra : Vertex → Vertex} {i : Vertex}
    {picks : Nat} (hf : Fits D extra) (hp : inMask picks (extra i)) :
    Fits (restrict D picks i) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    have hi := hf i
    unfold inMask at hi hp ⊢
    simp [restrict, Nat.testBit_and, hi, hp]
  · simpa only [restrict, ite_eq_right hv] using hf v

def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ ∀ v, v ≠ i → Covered D mask v

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop := Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

-- Each cut either supplies the walks or removes the choices at its one unchecked vertex.
def verify : Domains → List (Nat × Vertex) → Nat → Bool
  | D, [], last => decide (Finish D last)
  | D, (mask, i) :: rest, last => decide (StepOK D mask i) &&
      verify (restrict D (outside mask i) i) rest last

theorem certificate_sound (D : Domains) (steps : List (Nat × Vertex)) (last : Nat)
    (h : verify D steps last = true) (extra : Vertex → Vertex) (hf : Fits D extra) :
    ∃ mask, Stable extra mask := by
  induction steps generalizing D with
  | nil =>
    have hfin : Finish D last := of_decide_eq_true h
    exact ⟨last, hfin.1, fun v => internal_arc hf (hfin.2 v)⟩
  | cons st rest ih =>
    obtain ⟨mask, i⟩ := st
    obtain ⟨hcheck, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hc : StepOK D mask i := of_decide_eq_true hcheck
    by_cases he : color mask i = color mask (extra i)
    · refine ⟨mask, hc.1, fun v => ?_⟩
      by_cases hv : v = i
      · subst v
        exact ⟨extra i, Or.inr rfl, he⟩
      · exact internal_arc hf (hc.2 v hv)
    · exact ih (restrict D (outside mask i) i) hrest
        (fits_restrict hf ((bit_outside mask i (extra i)).mpr he))

def propagation : List (Nat × Vertex) :=
  [(93, 31), (6710880252, 32), (2147484765, 30), (536346617, 10), (4831837154, 28),
    (3221226589, 29), (4563401698, 27), (6442454982, 5), (6442452966, 4), (4429183970, 26),
    (4362075106, 25), (33553401, 9), (6442455030, 3), (4328520674, 24), (6442455038, 0),
    (4311743458, 23), (4303354850, 22), (4299160546, 21), (535828985, 8), (4297063394, 20),
    (8386681, 6), (4296014818, 19), (4295490530, 18), (535822585, 7), (4295228386, 17),
    (4295097314, 16), (2148524148, 2), (4294982626, 13), (4294971362, 11), (1074262265, 7),
    (63714, 15), (2095609, 8), (30946, 14), (520093817, 6), (6370, 12),
    (520094713, 9), (2095331, 32), (6442465732, 1), (1017716, 2), (6442465404, 1),
    (4295985094, 5), (6443468798, 0), (6443468790, 3), (4294983678, 0), (4294983670, 3),
    (4294983654, 4), (4294982140, 1), (4294996195, 2), (4294967417, 6), (3221225949, 29),
    (2148499956, 2), (7518275577, 10), (4295985278, 0), (4295985270, 3), (4295985254, 4),
    (4295985222, 5), (5369168377, 8), (5368726521, 9), (5369168121, 7), (2147484671, 30),
    (270516473, 7), (29360249, 6), (1048574, 0), (3221227509, 29), (2147485685, 30),
    (1048566, 3), (1048550, 4), (1048518, 5), (4295029698, 15), (4294968258, 1),
    (6710856180, 32), (6442463740, 11), (1073744123, 11), (3221252323, 12), (4295029244, 11),
    (4294995906, 14), (270527483, 12), (4295020996, 13), (501955, 14), (6443389436, 14),
    (4295184836, 15), (2009283, 16), (4298985924, 17), (6446207484, 16), (8038595, 18),
    (7514331, 17), (4311044548, 19), (4309995972, 18), (32155843, 20), (30058715, 19),
    (4359279044, 21), (4355084740, 20), (128624835, 22), (120236235, 21), (4552217028, 23),
    (4535439812, 22), (514500803, 24), (480946379, 23), (44738779, 25), (3333073099, 24),
    (4518662652, 25), (447391971, 26), (3400181987, 27), (178956539, 27), (6800364028, 28),
    (536866754, 28), (7874105796, 29), (3579160826, 0), (3579144418, 31), (268431298, 27),
    (6393, 7), (2037, 31), (8030695634, 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem verified_propagation : verify initial propagation 77 = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔ w ≠ v ∧ ¬ baseEdge v w) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 33 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧ w.val ∈ M.getD v.val [] := by
    have hsmall : (base.getD v.val []).toFinset.card = 2 :=
      (by decide +kernel : ∀ u : Vertex, (base.getD u.val []).toFinset.card = 2) v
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

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 29 ∧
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
  refine ⟨fun i => (walk 6 i).val,fun i => (walk 29 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 6 i) (step (walk 6 i)) (hs (walk 6 i)).1,
      hM (walk 29 i) (step (walk 29 i)) (hs (walk 29 i)).1⟩
  · intro i j heq
    have hv : walk 6 i = walk 29 j := Fin.ext heq
    have hh := (hcol 6 i).symm.trans ((congrArg (color mask) hv).trans (hcol 29 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_31052_aux

open PEqualNP.Outside.L_lib_31052_aux in
theorem PEqualNP.Outside.L_lib_31052 :
  let N : List (List ℕ) := [[1, 3], [2, 11], [0, 32], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 29 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra, hfit, hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask, hstable⟩ := certificate_sound initial propagation 77 verified_propagation extra hfit
  exact two_walks M hstable hArc
