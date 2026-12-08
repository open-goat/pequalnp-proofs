import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124074__k13
abbrev boolBranch : Bool → Bool → Bool → Bool := Bool.rec (motive := fun _ => Bool)

namespace Lower74Signed
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma gkey_comm (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
  unfold gkey
  cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
  · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    omega
  · simp
  · simp
  · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    subst this; simp
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 10) (hb : rb ≤ 10) (ha' : ra' ≤ 10) (hb' : rb' ≤ 10)
    (he : gkey ra rb d = gkey ra' rb' d') : d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
  unfold gkey at he
  cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
  all_goals first
    | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 := Nat.le_of_ble_eq_true h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | omega
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveL R lb m T k t (insert (a ^^^ m) U) →
      LiveL R lb m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 314
def AA : Nat := 0x1fffeffff7fffbfffdfffeffff7fffbfffdfffeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfe
def HX : Nat := 0x10040100401004010040100401004010040100400
def HY : Nat := 0x2000100008000400020001000080004000200000000000000000000000000000000000000000000
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.shiftRight s NN)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (boolBranch ((boolBranch (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (boolBranch (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (boolBranch (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => boolBranch
      (boolBranch (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (boolBranch (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => boolBranch ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => boolBranch ih
  (boolBranch true (boolBranch (boolBranch true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => boolBranch (boolBranch (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => boolBranch (ih (fun r => h (w :: r))) (boolBranch (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  boolBranch false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (boolBranch ((boolBranch ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (boolBranch ((boolBranch ((boolBranch (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((boolBranch (false) ((boolBranch ((boolBranch (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((boolBranch (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((boolBranch (false) ((boolBranch (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (boolBranch (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (boolBranch (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (boolBranch (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (boolBranch (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (boolBranch (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (boolBranch (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (boolBranch (false) (scan (fun c => (boolBranch (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (boolBranch (false) (scan (fun c => (boolBranch (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  boolBranch (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (boolBranch (ih) (true) ((boolBranch ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (boolBranch ((boolBranch (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((boolBranch (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
namespace OverlapCount

noncomputable def force (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f 0) (fun m _ => f m) (Nat.succ n)

private lemma force_eq (n : Nat) (f : Nat → Nat) : force n f = f n := by cases n <;> rfl

noncomputable def accum (d : Bool) (l : Nat) (v : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ t => t) (fun w _ step seen overlap =>
    force (sp d l w.s) fun bits =>
    force (seen ||| bits) fun newSeen =>
    force (overlap ||| (seen &&& bits)) fun newOverlap => step newSeen newOverlap) v

theorem accum_eq (d : Bool) (l : Nat) (v : List W) (seen overlap : Nat) :
    accum d l v seen overlap = overlap ||| ((seen &&& cov d l v) ||| twice d l v) := by
  induction v generalizing seen overlap with
  | nil => simp [accum,cov,twice]
  | cons w v ih =>
    change force _ _ = overlap ||| ((seen &&& ((sp d l w.s) ||| cov d l v)) |||
      (((sp d l w.s) &&& cov d l v) ||| twice d l v))
    simp only [force_eq]
    change accum d l v _ _ = _
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or,Nat.testBit_and]
    cases seen.testBit i <;> cases overlap.testBit i <;> cases (sp d l w.s).testBit i <;>
      cases (cov d l v).testBit i <;> cases (twice d l v).testBit i <;> rfl

theorem eq_spec (d : Bool) (l : Nat) (v : List W) : accum d l v 0 0 = twice d l v := by
  simp [accum_eq]

end OverlapCount
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (OverlapCount.accum d l v 0 0)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => boolBranch (go (pair (f0 h)) xs)
    (boolBranch (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  b && (d || Nat.beq (cov d l v) l)
def signedBits (l s : ℕ) (plus : Bool) : ℕ :=
  Nat.land (sp true l s) (bif plus then s else Nat.shiftRight s NN)

def tryDirection (l rest : ℕ) (k : ℕ → Bool) (seen : ℕ) : Bool :=
  st seen fun c => Nat.beq c l || (Nat.beq (Nat.lor c rest) l && k c)

def signsSearch (l : ℕ) (v : List W) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun c => Nat.beq c l)
    (fun w r k c => st (cov true l r) fun rest =>
      tryDirection l rest k (Nat.lor c (signedBits l w.s true)) ||
      tryDirection l rest k (Nat.lor c (signedBits l w.s false))) v

def representativePairs (l : ℕ) : ℕ := Nat.land l (2 ^ 160 - 1)

def signsBad (d : Bool) (l o : ℕ) (v : List W) : Bool :=
  (d && !(signsSearch (representativePairs l) v 0)) || rect d l o v []

def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => boolBranch
    (boolBranch (F 0) (boolBranch (boolBranch (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (boolBranch (F 0) false (signsBad d l (wst d l v) v)) (Nat.beq n e)) v.length
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
def cvIf (accept : Nat → Bool) (q : Nat) (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  accept q && cv d l v b
def moveIf (accept : Nat → Bool) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => boolBranch (prd t (fun s => nots (fun q z v => cvIf accept q (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      boolBranch (prd s (fun s => nots (fun q' z v => cvIf accept q' (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
abbrev mv := moveIf (fun _ => true)
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    boolBranch
      (boolBranch false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (boolBranch false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => boolBranch (go (pairO lb (fun nl => f0 (h nl))) xs)
    (boolBranch (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      boolBranch (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (boolBranch e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, OverlapCount.eq_spec, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(0, 10), (10, 20), (20, 30), (30, 40), (40, 50), (50, 60), (60, 70), (70, 80), (80, 90), (90, 100), (100, 110), (110, 120), (120, 130), (130, 140), (140, 150), (150, 160)]
def segsY : List (ℕ × ℕ) := [(160, 177), (177, 194), (194, 211), (211, 228), (228, 245), (245, 262), (262, 279), (279, 296), (296, 313)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (boolBranch (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (boolBranch (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (boolBranch (boolBranch (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (boolBranch (ins o v (fun r => h (w :: r)))
        (boolBranch (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (boolBranch
        (boolBranch (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (boolBranch (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (boolBranch (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (boolBranch (star (t.map F)) (boolBranch true (boolBranch
          (boolBranch true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    feasible (pos' t) l (k + 1 - t) v = true := by
  have hl := hm.1
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have hsz := hm.size
  have hcard := hs.rep.card
  have hle : v.length ≤ k + 1 - t := by omega
  simp only [feasible, Nat.ble_eq_true_of_le hle, hcov, Bool.and_self]
omit X
def directionAt (N x i : ℕ) (s : Bool) : Prop :=
  x.testBit i = s ∧ x.testBit (N+i) = !s

lemma direction_op {N a b i : ℕ} {d s : Bool} (h : directionAt N (op d a b) i s) :
    directionAt N a i s ∨ directionAt N b i s := by
  unfold directionAt at *
  simp only [op_bit] at h
  revert h
  cases d <;> cases s <;> cases a.testBit i <;> cases b.testBit i <;>
    cases a.testBit (N+i) <;> cases b.testBit (N+i) <;> decide

lemma monotoneDirections {N m T k t : ℕ} {R : ℕ → ℕ} {S : Finset ℕ}
    (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) :
    ∃ f : ℕ → Bool, ∀ i, Lg N m T i → ∃ x ∈ S, directionAt N x i (f x) := by
  induction hl with
  | stop =>
    refine ⟨fun _ => true, fun i hi => ⟨T, by simp, hi.2.2.1, hi.2.2.2⟩⟩
  | @un k t a U hl ih =>
    obtain ⟨ha,_,hc',hmin⟩ := un_tight hl hm (by simpa using hc)
    obtain ⟨f,hf⟩ := ih hmin.2 hc'
    refine ⟨fun w => if w = a then !(f (a ^^^ m)) else f w, ?_⟩
    intro i hi
    obtain ⟨w,hw,hd⟩ := hf i hi
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨a,by simp,?_⟩
      simp only [if_true]
      unfold directionAt at *
      simp only [Nat.testBit_xor, hi.1, hi.2.1, Bool.xor_true] at hd
      exact ⟨by simpa using congrArg Bool.not hd.1, by simpa using congrArg Bool.not hd.2⟩
    · exact ⟨w,Finset.mem_insert_of_mem hw,by simpa [show w ≠ a from fun e => ha (e ▸ hw)] using hd⟩
  | @bi k t d a b U hab hal hl ih =>
    obtain ⟨ha,hb,_,hc',hmin⟩ := bi_tight hab hal hl hm (by simpa using hc)
    obtain ⟨f,hf⟩ := ih hmin.2 hc'
    refine ⟨fun w => if w=a ∨ w=b then f (op d a b) else f w, ?_⟩
    intro i hi
    obtain ⟨w,hw,hd⟩ := hf i hi
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rcases direction_op hd with good | good
      · exact ⟨a,by simp,by simpa using good⟩
      · exact ⟨b,by simp,by simpa using good⟩
    · have hne : ¬(w=a ∨ w=b) := by rintro (rfl | rfl) <;> contradiction
      exact ⟨w,by simp [hw],by simpa [hne] using hd⟩

lemma signedBits_bit (l s i : ℕ) (side : Bool) : (signedBits l s side).testBit i = true ↔
    l.testBit i = true ∧ directionAt NN s i side := by
  cases side <;> simp only [signedBits, directionAt, Bool.cond_false, Bool.cond_true, nl, nsr,
    Nat.testBit_and, Nat.testBit_shiftRight, sp_bit, sepb] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN+i) <;> decide

lemma direction_separates {l s i : ℕ} {side : Bool} (h : (signedBits l s side).testBit i = true) :
    (sp true l s).testBit i = true := by
  obtain ⟨hl,hd⟩ := (signedBits_bit _ _ _ _).1 h
  simp only [sp_bit, hl, Bool.true_and, sepb, Bool.cond_true, hd.1, hd.2]
  cases side <;> rfl

lemma signSearch_ok (l : ℕ) (f : ℕ → Bool) (v : List W) (c : ℕ)
    (hc : ∀ i, c.testBit i = true → l.testBit i = true)
    (hw : ∀ i, l.testBit i = true → c.testBit i = true ∨ ∃ w ∈ v, (signedBits l w.s (f w.s)).testBit i = true) :
    signsSearch l v c = true := by
  induction v generalizing c with
  | nil =>
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases h : l.testBit i with
      | false => exact Bool.eq_false_iff.2 fun e => by rw [hc _ e] at h; contradiction
      | true => simpa using hw i h
    change Nat.beq c l = true
    rw [eq, Nat.beq_refl]
  | cons w v ih =>
    let x := c ||| signedBits l w.s (f w.s)
    have sub : ∀ i, x.testBit i = true → l.testBit i = true := by
      intro i hh
      change (c ||| signedBits l w.s (f w.s)).testBit i = true at hh
      rcases (by simpa only [Nat.testBit_or, Bool.or_eq_true] using hh :
          c.testBit i = true ∨ (signedBits l w.s (f w.s)).testBit i = true) with e | e
      · exact hc i e
      · exact ((signedBits_bit _ _ _ _).1 e).1
    have cover : ∀ i, l.testBit i = true → x.testBit i = true ∨
        ∃ a ∈ v, (signedBits l a.s (f a.s)).testBit i = true := by
      intro i hh
      specialize hw i hh
      simp only [List.mem_cons] at hw
      rcases hw with e | ⟨a, rfl | ha, e⟩
      · exact Or.inl (by simp [x,e])
      · exact Or.inl (by simp [x,e])
      · exact Or.inr ⟨a,ha,e⟩
    have eq : Nat.lor x (cov true l v) = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      change (x ||| cov true l v).testBit i = _
      simp only [Nat.testBit_or]
      cases hi : l.testBit i with
      | false =>
        have no1 := Bool.eq_false_iff.2 (fun e : x.testBit i = true => by rw [sub i e] at hi; contradiction)
        have no2 : (cov true l v).testBit i = false := by
          apply Bool.eq_false_iff.2
          intro e
          obtain ⟨a,_,ha⟩ := (cov_bit _ _ _ _).1 e
          simp [sp_bit,hi] at ha
        simp [no1,no2]
      | true =>
        rcases cover i hi with e | ⟨a,ha,hh⟩
        · simp [e]
        · have e := (cov_bit _ _ _ _).2 ⟨a,ha,direction_separates hh⟩
          simp [e]
    have go : tryDirection l (cov true l v) (signsSearch l v) x = true := by
      simp only [tryDirection, st_eq, eq, Nat.beq_refl, ih x sub cover, Bool.and_self, Bool.or_true]
    change (st (cov true l v) (fun rest =>
      tryDirection l rest (signsSearch l v) (Nat.lor c (signedBits l w.s true)) ||
        tryDirection l rest (signsSearch l v) (Nat.lor c (signedBits l w.s false)))) = true
    rw [st_eq, Bool.or_eq_true]
    cases e : f w.s with
    | false => exact Or.inr (by simpa [x,e] using go)
    | true => exact Or.inl (by simpa [x,e] using go)

lemma signsBad_ok {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
    {R : ℕ → ℕ} {t k k' z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : v.length + t = k + 1) : signsBad (pos' t) l (wst (pos' t) l v) v = false := by
  have rectProof := rect_ok X hs hm hk hn
  unfold signsBad
  rw [rectProof, Bool.or_false]
  cases e : pos' t with
  | false => rfl
  | true =>
    have hsz := hm.size
    have hcard := hs.rep.card
    obtain ⟨f,hf⟩ := monotoneDirections (N := NN) hm.1 hm.2 (by omega)
    have good : signsSearch (representativePairs l) v 0 = true := by
      apply signSearch_ok _ f v 0 (by simp)
      intro i hi
      have hlive : l.testBit i = true := by
        cases h : l.testBit i with
        | false => simp [representativePairs, nl, Nat.testBit_and, h] at hi
        | true => rfl
      obtain ⟨s,hS,hd⟩ := hf i (X.lg i hlive).1
      obtain ⟨w,hw,rfl⟩ := hs.rep.mem.1 hS
      exact Or.inr ⟨w,hw,(signedBits_bit _ _ _ _).2 ⟨hi,hd⟩⟩
    simp [good]

include X
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif signsBad (pos' t) l (wst (pos' t) l v) v then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (boolBranch
      (boolBranch (F 0) (boolBranch (boolBranch (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (boolBranch (F 0) false (signsBad (pos' t) l (wst (pos' t) l v) v)) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := signsBad_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simpa only [cv, hcov, Bool.or_true, Bool.and_true] using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (boolBranch (nots f m g e n z q v r) true (boolBranch
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        boolBranch (boolBranch false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (boolBranch false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (boolBranch (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (boolBranch (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : Lower74Signed.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma moveIf_false (accept : Nat → Bool) (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : moveIf accept F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cvIf accept q (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cvIf accept q' (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (boolBranch (prd t (fun s => nots (fun q z v => cvIf accept q (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (boolBranch (prd s (fun s => nots (fun q' z v => cvIf accept q' (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
abbrev mv_false := moveIf_false (fun _ => true)
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Lower74Signed.X → Lower74Signed.X → Bool) → List Lower74Signed.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Lower74Signed.X → Lower74Signed.X → Bool) → List Lower74Signed.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hlb,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
      · have har : Al R d0 a b := by
          by_contra hc; simp only [Al, not_or] at hc; exact hW hc
        exact Or.inl (.bi hab har h)
    · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
          ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
            LiveL R (gkey (R a1) (R b1) d1 + 1) m T k1 t S1' := by
        intro hal_next
        set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this
          rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z
          by_cases hz : z = o
          · subst hz
            simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi hab hal_next ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
        · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
          rw [e1]
          exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
        · exfalso
          obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
          · have e1a : a = x := hRinj a x hW.1 e1'
            have e2b : b = y := hRinj b y hW.2 e2'
            subst e1a e2b
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr hgt)))
      · have har : R a = 0 ∨ R b = 0 := by
          by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma or_false' {a b : Bool} (h : (boolBranch b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
end sound
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
class Config where
  inputs : List ℕ
  extraWord : Nat
  extraGood : (segsX.all (segGood extraWord 0) && segsY.all (segGood extraWord NN)) = true
  count : inputs.length = 10
  good : inputs.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true
variable [cfg : Config]
def rawP : List ℕ := cfg.inputs
def baseRawP : List ℕ := [0x1fffeffff7fff80e0380e0380e0380e0380e0380e0380e0380e0380006000300018000c0006000300018000c000600000000000000000000000000000000000ffbfe, 0xffff7fffbfffc0000000000000701c0701c0701c0701c0701c0701c0701c0701c00018000c0006000300018000c0006000300018000000000000000000000000000000ffbfe00000, 0x1fffe00000000000000000000000000802008020080200802008020080200802008020001e000f00078003c001e000f00078003c001e000000000000000000000ffbfeffbfe0000000000, 0x3fffc00000000000000000000000000000100401004010040100401004010040100401004001e000f00078003c001e000f00078003c001e000000000000ffbfeffbfe00000000000000000000, 0x7fff800000000000000000000000000000000020080200802008020080200802008020080200801e000f00078003c001e000f00078003c001e000ffbfeffbfe000000000000000000000000000000, 0x3fffc000000000000010040100401004010040100401004010040100402222111108888444422221111088884444222200000003fe00000003fe00000003fe00000003fe, 0x7fff802008020080200802008020080200802008020084448222411120889044482224111208890444800000ff80000000ff80000000ff800003fe00000, 0x7fff8000000000000000000000000000000000200802008020080200802008020080200802008000894044a0225011280894044a02250112808940000000000003fe00000003fe00000ff800ff800, 0x3fffc000000007fff800000000ffff00001244912449124491244912449124491244912449081004080204010200810040802040102008100003fe000000000000000ff800000000000000000, 0x1fffeffff000000001fffe000000000c8320c8320c8320c8320c8320c8320c8320c832110008800440022001100088004400220011000ff80000000ff8000000000000000000000000000]
def xw (_ : ℕ × ℕ) : ℕ := cfg.extraWord
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := [(0,0)]
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (baseRawP.getD i 0) (Nat.shiftRight (baseRawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by
  change (cfg.inputs ++ [cfg.extraWord]).all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true
  rw [List.all_append, cfg.good]
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] using cfg.extraGood
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
lemma rIdxAux_bound (P : List ℕ) (m s k : ℕ) : rIdxAux P m s k = 0 ∨ (k ≤ rIdxAux P m s k ∧ rIdxAux P m s k < k + P.length) := by
  induction P generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
lemma rIdxAux_inj (P : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux P m s k ≠ 0 → rIdxAux P m s k = rIdxAux P m s' k → s = s' := by
  induction P with
  | nil => intro s s' k _ h1; simp [rIdxAux] at h1
  | cons w ws ih =>
    intro s s' k hk h1 he
    unfold rIdxAux at h1 he
    cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
    · exact ih (by omega) h1 he
    · rcases rIdxAux_bound ws m s (k + 1) with h0 | ⟨hb, _⟩
      · exact absurd h0 h1
      · omega
    · rcases rIdxAux_bound ws m s' (k + 1) with h0 | ⟨hb, _⟩
      · rw [he] at h1; exact absurd h0 h1
      · omega
    · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma rIdxAux_pos (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ P, w &&& m = s) → rIdxAux P m s k ≠ 0 := by
  induction P with
  | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
  | cons w ws ih =>
    intro k hk ⟨w', hw', he⟩
    unfold rIdxAux
    cases c1 : Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false]
      refine ih (by omega) ⟨w', ?_, he⟩
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · rw [nl, he, Nat.beq_refl] at c1; simp at c1
      · exact hw'
    · simp only [Bool.cond_true]; omega
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 10 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 10 := cfg.count
    change rIdx m s < 1 + rawP.length at h; omega
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
lemma mkW_ok (P : List ℕ) (m s : ℕ) : WOk P (mkW P m s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => boolBranch (boolBranch false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 181
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => boolBranch ih true
    (scan (fun x => boolBranch false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    boolBranch (boolBranch false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := boolBranch
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => boolBranch ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  boolBranch false (boolBranch false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil =>
    intro c h hc hh r hr hcov
    obtain rfl := List.sublist_nil.1 hr
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hl : l.testBit i with
      | false =>
        cases hb : c.testBit i with
        | false => rfl
        | true => have bad := hc i hb; simp [hl] at bad
      | true =>
        rcases hcov i hl with good | bad
        · exact good
        · simp [cov] at bad
    simpa [anySub, eq] using hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (boolBranch (boolBranch false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P m (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (boolBranch (pairsC H h r) true
      (scan (fun x => boolBranch false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => boolBranch false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => boolBranch false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
end Lower74Signed

namespace Lower74Signed.BlockedSearch

structure Reserve (blocked : List Nat) (m target k : Nat) (stock : Finset Nat) : Prop where
  free : ∀ word ∈ blocked, ∀ q < k, ¬ Sol Z0 m target q (C m (insert word stock : Finset Nat))
  seen : ∀ word ∈ blocked, word ∈ stock → ∀ q ≤ k, ¬ Sol Z0 m target q (C m stock)

lemma root {B : List Nat} {m target k : Nat} {S : Finset Nat}
    (free : ∀ w ∈ B, ∀ q ≤ k, ¬ Sol Z0 m target q (C m (insert w S : Finset Nat)))
    (separate : ∀ w ∈ B, w ∉ S) : Reserve B m target (k+1) S :=
  ⟨fun w hw q h => free w hw q (by omega),fun w hw h => (separate w hw h).elim⟩

lemma Reserve.shrink {B : List Nat} {m T k : Nat} {S U : Finset Nat}
    (h : Reserve B m T k S) (sub : U ⊆ S) : Reserve B m T k U := by
  constructor
  · intro w hw q less sol
    apply h.free w hw q less (sol.mono le_rfl (C_mono ?_))
    exact_mod_cast Finset.insert_subset_insert w sub
  · intro w hw wU q small sol
    exact h.seen w hw (sub wU) q small (sol.mono le_rfl (C_mono (by exact_mod_cast sub)))

lemma extendUnary {m x : Nat} {S U : Finset Nat} (step : Un m x S U) (w : Nat) :
    Un m x (insert w S) (insert w U) := by
  obtain ⟨V,rfl,rfl⟩ := step
  exact ⟨insert w V,Finset.insert_comm _ _ _,Finset.insert_comm _ _ _⟩

lemma extendBinary {R : Nat → Nat} {d : Bool} {x y : Nat} {S U : Finset Nat}
    (step : Bi R d x y S U) (w : Nat) : Bi R d x y (insert w S) (insert w U) := by
  obtain ⟨ne,V,rfl,rfl,hal⟩ := step
  refine ⟨ne,insert w V,?_,Finset.insert_comm _ _ _,hal⟩
  ext z
  simp only [Finset.mem_insert]
  tauto

lemma Reserve.advance {B : List Nat} {m T k generated : Nat} {S U : Finset Nat}
    (h : Reserve B m T (k+1) S) (sub : U ⊆ insert generated S)
    (prependGate : ∀ q, Sol Z0 m T q (C m U) → Sol Z0 m T (q+1) (C m S))
    (supplied : ∀ w q, Sol Z0 m T q (C m (insert w U : Finset Nat)) →
      Sol Z0 m T (q+1) (C m (insert w S : Finset Nat))) : Reserve B m T k U := by
  constructor
  · intro w hw q less sol
    exact h.free w hw (q+1) (by omega) (supplied w q sol)
  · intro w hw wU q small sol
    rcases Finset.mem_insert.1 (sub wU) with rfl | old
    · apply h.free w hw q (by omega) (sol.mono le_rfl (C_mono ?_))
      exact_mod_cast sub
    · exact h.seen w hw old (q+1) (by omega) (prependGate q sol)

lemma Reserve.un {B : List Nat} {m T k x : Nat} {S U : Finset Nat}
    (h : Reserve B m T (k+1) S) (step : Un m x S U) : Reserve B m T k U :=
  h.advance step.sub.2 (fun _ => step.sol) (fun w _ => (extendUnary step w).sol)

lemma Reserve.bi {B : List Nat} {R : Nat → Nat} {m T k x y : Nat} {d : Bool} {S U : Finset Nat}
    (h : Reserve B m T (k+1) S) (step : Bi R d x y S U) : Reserve B m T k U :=
  h.advance step.sub.2.2 (fun _ => step.sol) (fun w _ => (extendBinary step w).sol)

structure Index where
  words : List Nat
  fingerprint : Nat

def clear (B : Index) (v : List W) : Bool := B.words.isEmpty || v.all fun w =>
  w.r != 0 || !(B.fingerprint.testBit (w.s % 1021) && B.words.contains w.s)

lemma Reserve.clear {B : Index} {R : Nat → Nat} {m T k k' t : Nat} {S : Finset Nat}
    {v : List W} (guard : Reserve B.words m T k S) (represented : Rep v S) (small : k' ≤ k)
    (solution : Live R m T k' t S) : BlockedSearch.clear B v = true := by
  rw [BlockedSearch.clear,Bool.or_eq_true]
  right
  apply List.all_eq_true.2
  intro w hw
  have empty : B.words.contains w.s = false := by
    apply Bool.eq_false_iff.2
    intro has
    exact guard.seen w.s (List.contains_iff_mem.1 has) (represented.mem.2 ⟨w,hw,rfl⟩)
      k' small (solution.sol.mono le_rfl (sub_C m S))
  change (w.r != 0 || !(B.fingerprint.testBit (w.s % 1021) && B.words.contains w.s)) = true
  rw [empty]
  simp

end Lower74Signed.BlockedSearch

namespace Lower74Signed.BlockedSearch
variable {R : Nat → Nat}
def usable (B : Index) (q : Nat) : Bool :=
  if B.words.isEmpty then true else !(B.fingerprint.testBit (q % 1021) && B.words.contains q)

lemma usableOut {R : Nat → Nat} {B : Index} {m T q k k' t : Nat} {S U : Finset Nat}
    (re : Reserve B.words m T (k+1) S) (step : Un m q S U)
    (live : Live R m T k' t U) (small : k' ≤ k) : usable B (q ^^^ m) = true := by
  have mem : q ^^^ m ∈ U := by obtain ⟨V,_,rfl⟩ := step; simp
  have free : B.words.contains (q ^^^ m) = false := by
    apply Bool.eq_false_iff.2
    intro bad
    exact (re.un step).seen _ (List.contains_iff_mem.1 bad) mem _ small
      (live.sol.mono le_rfl (sub_C m U))
  rw [usable,free]
  simp

lemma afterUnary {B : Index} {q : Nat} {d : Bool} {l : Nat} {v : List W} {b : Bool}
    (allowed : usable B q = true) (h : cvIf (usable B) q d l v b = false) : cv d l v b = false := by
  simpa only [cvIf,allowed,Bool.true_and] using h

noncomputable def look (B : Index) (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => clear B v && feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => clear B v && boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => moveIf (usable B) ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
noncomputable def look1 (B : Index) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => clear B v && feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => clear B v && boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      boolBranch (moveIf (usable B) (look B l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
noncomputable def topC (B : Index) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  boolBranch (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    boolBranch (boolBranch false (moveIf (usable B) (look B l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 B l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
section
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T) (B : Index)
include X
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → Reserve B.words m T k S → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (reserve : Reserve B.words m T k S) (hlen : 2 ≤ v.length)
    (h : moveIf (usable B) F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := moveIf_false (usable B) F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg Lower74Signed.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) (reserve.bi hb) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 (afterUnary (usableOut reserve hu hl1 (by omega)) hf1)
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) ((reserve.un hu).bi hb) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 (afterUnary (usableOut reserve hu hl2 (by omega)) hf1)
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 (afterUnary (usableOut (reserve.un hu) hu' hl1 (by omega)) hf3)
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) (((reserve.un hu).un hu').bi hb) k0 (by simpa using hk) (hb.min hl hm2.2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look B l m g fuel k t z v = false → StOk P T l k z v S → Cod R v → Reserve B.words m T k S →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t z v S h hs _ guard k' hk hm
    have hc := guard.clear (B := B) hs.rep hk hm.1
    change (clear B v && _) = false at h
    rw [hc, Bool.true_and] at h
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod guard k' hk hm
    have hc := guard.clear (B := B) hs.rep hk hm.1
    change (clear B v && _) = false at h
    rw [hc, Bool.true_and] at h
    change (boolBranch (tst (pos t) l (k + 1 - t) v (fun y => moveIf (usable B) (look B l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs hm hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X B hR ih hs hcod guard hlen hy k' hk hm hyk
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) → Reserve B.words m T k S →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (guard : Reserve B.words m T k S) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : moveIf (usable B) (look B l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (Lower74Signed.X → Lower74Signed.X → Bool) → List Lower74Signed.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X B hR (look_sound X B hR K) hs (fun w hw => Or.inr (hcod w hw)) guard hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, ewa⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, ewb⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb (by rw [ewa, ewb]; exact hb.1) (by rw [hcod wa hwa, ewa]; exact ha) (by rw [hcod wb hwb, ewb]; exact hb')
    obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toZ0 hy) hb hl1.toZ0
      (fun w1 w2 hw1 hw2 ew1 ew2 => by
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        rw [hcod w1 hw1, hcod w2 hw2, ewa, ewb]; exact hlb)
      (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
        subst hxs
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        exact hg2 h hp) hg1
    have hwa' : wa = a' := hs.rep.inj hwa ha' (ewa.trans ea'.symm)
    have hwb' : wb = c' := hs.rep.inj hwb hc' (ewb.trans ec'.symm)
    rw [← hwa', ← hwb', hcod wa hwa, hcod wb hwb, ewa, ewb] at hf
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ S1 hf hst ?_ (guard.bi hb) k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 B l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) → Reserve B.words m T k S →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ guard k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩
    have hc := guard.clear (B := B) hs.rep hk hl.toZ0
    change (clear B v && _) = false at h
    rw [hc, Bool.true_and] at h
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod guard k' hk hl hmW
    have hc := guard.clear (B := B) hs.rep hk hl.toZ0
    change (clear B v && _) = false at h
    rw [hc, Bool.true_and] at h
    change (boolBranch (tst (pos t) l (k + 1 - t) v (fun y => boolBranch (moveIf (usable B) (look B l m g K) l m g k t z v y) true
        (nodeO lb (look1 B l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X B hR hRle hRinj ih hs hcod guard hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Lower74Signed.X.s e))
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma topC_sound [Config] (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC B l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    (guard : Reserve B.words m T k S) {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      boolBranch (boolBranch false (moveIf (usable B) (look B l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 B l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (boolBranch (tst (pos t) l (k + 1 - t) v (fun y =>
      boolBranch (boolBranch false (moveIf (usable B) (look B l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 B l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X B hR hRle hRinj (K := K) (lb := 0) (f := look1 B l m g K K) (look1_sound X B hR hRle hRinj (K := K) K) hs hcod guard (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : Lower74Signed.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Lower74Signed.X.s e)) hpb
end
end Lower74Signed.BlockedSearch

namespace Lower74Signed
variable {R : ℕ → ℕ}
variable [cfg : Config]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have empty : BlockedSearch.Reserve [] m T k S := ⟨by simp, by simp⟩
  exact BlockedSearch.topC_sound X ⟨[],0⟩ hR hRle hRinj hM h hs hcod empty hk hl hmW
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => boolBranch ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (boolBranch (List.rec (motive := fun _ => Bool) false (fun w' _ ih => boolBranch ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · obtain ⟨w, hw, h⟩ := hx
    exact Or.inl ⟨w, List.mem_append_left _ (by simpa [rawL] using hw), h⟩
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h

end Lower74Signed

namespace Table124074

open Lower74Signed
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def relabelBits (p : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  p.foldr (fun e tail => bif x.testBit e.1 then e.2 ||| tail else tail ^^^ (tail &&& e.2)) 0

def sampleAt (p : List (ℕ × ℕ)) (i : ℕ) : Option ℕ :=
  p.foldr (fun e tail => bif e.2.testBit i then some e.1 else tail) none

lemma relabel_test (p : List (ℕ × ℕ)) (x i : ℕ) :
    (relabelBits p x).testBit i = ((sampleAt p i).map (x.testBit ·)).getD false := by
  induction p with
  | nil => simp [relabelBits,sampleAt]
  | cons e p ih =>
    change (bif x.testBit e.1 then e.2 ||| relabelBits p x else
      relabelBits p x ^^^ (relabelBits p x &&& e.2)).testBit i = _
    change _ = ((bif e.2.testBit i then some e.1 else sampleAt p i).map (x.testBit ·)).getD false
    cases h : x.testBit e.1 <;> cases k : e.2.testBit i <;>
      simp [h,k,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,ih]

lemma relabel_zero (p : List (ℕ × ℕ)) : relabelBits p 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [relabel_test]
  cases sampleAt p i <;> simp

lemma relabel_binary (p : List (ℕ × ℕ)) (d : Bool) (a b : ℕ) :
    relabelBits p (op d a b) = op d (relabelBits p a) (relabelBits p b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [relabel_test,op_bit,relabel_test,relabel_test]
  cases sampleAt p i <;> cases d <;> simp [op_bit]

lemma relabel_not (p : List (ℕ × ℕ)) (a m : ℕ) :
    relabelBits p (a ^^^ m) = relabelBits p a ^^^ relabelBits p m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [relabel_test,Nat.testBit_xor,relabel_test,relabel_test]
  cases sampleAt p i <;> simp

lemma relabel_solution (p : List (ℕ × ℕ)) {m T k : ℕ} {S : Set ℕ} (h : Sol Z0 m T k S) :
    ∀ {U : Set ℕ}, (∀ x ∈ S, relabelBits p x ∈ U) → Sol Z0 (relabelBits p m) (relabelBits p T) k U := by
  induction h with
  | done h => exact fun hw => Sol.done (hw _ h)
  | @un k S a ha _ ih =>
    intro U hw
    apply Sol.un (hw _ ha)
    apply ih
    rintro x (rfl | hx)
    · simp [relabel_not]
    · exact Or.inr (hw _ hx)
  | @bi k S d a b ha hb _ _ ih =>
    intro U hw
    apply Sol.bi (d := d) (hw _ ha) (hw _ hb) (al0 _ _ _)
    apply ih
    rintro x (rfl | hx)
    · simp [relabel_binary]
    · exact Or.inr (hw _ hx)

end Table124074

namespace Table124074
open Lower74Signed
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def mask5 : ℕ := 0x1ffffff
def target5 : ℕ := 29080773
def primary : List ℕ := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def available : Set ℕ := C mask5 (primary.toFinset : Set ℕ)

lemma sameBits {m T k i j : ℕ} {S : Set ℕ} (h : Sol Z0 m T k S)
    (hm : m.testBit i = m.testBit j) (hs : ∀ x ∈ S, x.testBit i = x.testBit j) :
    T.testBit i = T.testBit j := by
  induction h with
  | done hx => exact hs _ hx
  | un ha _ ih =>
    apply ih
    rintro x (rfl | hx)
    · simp only [Nat.testBit_xor, hs _ ha, hm]
    · exact hs _ hx
  | @bi q U d a b ha hb _ _ ih =>
    apply ih
    rintro x (rfl | hx)
    · simp only [op_bit, hs _ ha, hs _ hb]
    · exact hs _ hx

lemma onFive (D : Circuit) (fan : FanInTwo D)
    (correct : Represents (fun (i j : Fin 5) => target5.testBit (5*i.val+j.val)) D) :
    Sol Z0 mask5 target5 D.size available := by
  obtain ⟨gs,out⟩ := D
  have sub : ∀ x ∈ primary, x &&& mask5 = x := by
    intro x hx
    exact beq_iff_eq.1 (List.all_eq_true.1 (show primary.all (fun v => (v &&& mask5) == v) = true by decide +kernel) x hx)
  apply ex_sol mask5 gs primary available (fun x hx => Or.inl (List.mem_toFinset.2 hx))
    (Or.inr (by simp)) (Or.inr (by simp)) fan
  refine ⟨out,?_⟩
  have bounded := getD_mem (S := {x | x &&& mask5 = x}) (ex_sub mask5 sub (gs:=gs)) (by simp) out
  change (ex mask5 gs primary).getD out 0 &&& mask5 = _ at bounded
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases h : b < 25
  · have sample : ∀ k : Fin 25, ∃ i j : Fin 5,
        primary.map (fun x => x.testBit k.val) = oneEach i j ∧
        target5.testBit (5*i.val+j.val) = target5.testBit k.val ∧ mask5.testBit k.val = true := by decide +kernel
    obtain ⟨i,j,eq,truth,active⟩ := sample ⟨b,h⟩
    rw [← getD_map, ex_bit mask5 active gs primary fan, eq]
    exact (correct i j).trans truth
  · have le : 25 ≤ b := by omega
    have off : mask5.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show mask5 < 2^25 by decide) (Nat.pow_le_pow_right (by omega) le))
    have answer : target5.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show target5 < 2^25 by decide) (Nat.pow_le_pow_right (by omega) le))
    have hh := congrArg (fun x : ℕ => x.testBit b) bounded
    simp only [Nat.testBit_and,off,Bool.and_false] at hh
    exact hh.symm.trans answer.symm

end Table124074

namespace Lower74Cuts
open Table124074
open Lower74Signed

def stock (g s : ℕ) : List ℕ :=
  g :: ((List.range 10).filter (s.testBit ·)).map (primary.getD · 0)

def cutBound (g s n b : ℕ) : Prop :=
  ∀ q < b, ¬ Sol Z0 n (target5 &&& n) q (C n (Im n (stock g s).toFinset))

def fits (p : List (ℕ × ℕ)) (m T n U : ℕ) (V W : List ℕ) : Bool :=
  (relabelBits p m == n) && (relabelBits p T == U) &&
  V.all (fun v =>
    let y := relabelBits p (v &&& m)
    (y == 0) || (y == n) || W.any (fun w => (w &&& n) == y))

lemma byMap {p : List (ℕ × ℕ)} {m T n U q : ℕ} {V W : List ℕ}
    (fit : fits p m T n U V W = true)
    (h : Sol Z0 m T q (C m (Im m V.toFinset))) :
    Sol Z0 n U q (C n (Im n W.toFinset)) := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at fit
  have mapped := relabel_solution p h (U := C n (Im n W.toFinset)) (by
    rintro x (⟨v,hv,rfl⟩ | hc)
    · have w := List.all_eq_true.1 fit.2 v (List.mem_toFinset.1 hv)
      simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at w
      rcases w with (h | h) | ⟨z,hz,he⟩
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inl ⟨z,List.mem_toFinset.2 hz,he⟩
    · rcases (show x=0 ∨ x=m by simpa using hc) with rfl | rfl
      · exact Or.inr (by simp [relabel_zero])
      · exact Or.inr (by simp [fit.1.1]))
  rwa [fit.1.1,fit.1.2] at mapped

lemma transport {p : List (ℕ × ℕ)} {g s n h t m a b : ℕ}
    (fit : fits p n (target5 &&& n) m (target5 &&& m) (stock g s) (stock h t) = true)
    (small : a ≤ b) (lower : cutBound h t m b) : cutBound g s n a :=
  fun q hq run => lower q (lt_of_lt_of_le hq small) (byMap fit run)

def bitsToPairs (z : ℕ) : List (ℕ × ℕ) :=
  (List.range 25).map fun i => (i,
    ((Lower74Signed.baseRawP.getD (i/5) 0) &&& (Lower74Signed.baseRawP.getD (5+i % 5) 0)) &&& Lower74Signed.mz z)

lemma fromChecker [Lower74Signed.Config] {g s n z b : ℕ}
    (fit : fits (bitsToPairs z) n (target5 &&& n) (Lower74Signed.mz z) (Lower74Signed.tz z)
      (stock g s) Lower74Signed.rawP = true)
    (lower : Lower74Signed.Imp [] z b) : cutBound g s n b := by
  intro q hq run
  apply lower q hq
  have mapped := byMap fit run
  apply mapped.mono le_rfl
  rintro x (⟨v,hv,rfl⟩ | hc)
  · exact Or.inl ⟨v,by simpa [Lower74Signed.rawL] using List.mem_toFinset.1 hv,rfl⟩
  · exact Or.inr hc
end Lower74Cuts

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

structure Entry where
  s : ℕ
  n : ℕ
  b : ℕ
deriving Inhabited, DecidableEq

inductive Plan where
  | same (i j : ℕ)
  | useCut (i : ℕ)
  | split (v : ℕ) (yes no : Plan)

def validatesAt (limit g : ℕ) (cuts : List Entry) (lo hi : List ℕ) : Plan → Bool
  | .same i j =>
    (mask5.testBit i == mask5.testBit j) &&
    (target5.testBit i != target5.testBit j) &&
    hi.all (fun v => v.testBit i == v.testBit j)
  | .useCut i =>
    let e := cuts.getD i default
    let n := e.n
    (i < cuts.length) && (mask5 &&& n == n) &&
    ((target5 &&& n) != 0) && ((target5 &&& n) != n) &&
    (limit < e.b + (lo.toFinset.filter (Cst n)).card) &&
    hi.all (fun v => (stock g e.s).contains v)
  | .split v yes no =>
    validatesAt limit g cuts (v::lo) hi yes &&
    validatesAt limit g cuts lo (hi.filter (· != v)) no

lemma validatedAt (limit : ℕ) {g : ℕ} {cuts : List Entry}
    (certs : ∀ e ∈ cuts, cutBound g e.s e.n e.b) (p : Plan) :
    ∀ lo hi : List ℕ, validatesAt limit g cuts lo hi p = true →
    ∀ {k t : ℕ} {S : Finset ℕ}, k ≤ limit → Min Z0 mask5 target5 k t S →
    lo.toFinset ⊆ S → (S : Set ℕ) ⊆ C mask5 hi.toFinset → False := by
  induction p with
  | same i j =>
    intro lo hi v k t S _ hm _ upper
    simp only [validatesAt,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at v
    apply v.1.2
    apply sameBits hm.1.sol v.1.1
    intro x hx
    rcases upper hx with hx | hc
    · exact beq_iff_eq.1 (List.all_eq_true.1 v.2 x (List.mem_toFinset.1 hx))
    · rcases (show x=0 ∨ x=mask5 by simpa using hc) with rfl | rfl
      · simp
      · exact v.1.1
  | useCut i =>
    intro lo hi v k t S ten hm lower upper
    let e := cuts.getD i default
    change (((((decide (i < cuts.length) && (mask5 &&& e.n == e.n)) &&
        ((target5 &&& e.n) != 0)) && ((target5 &&& e.n) != e.n)) &&
        decide (limit < e.b + (lo.toFinset.filter (Cst e.n)).card)) &&
        hi.all (fun a => (stock g e.s).contains a)) = true at v
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,bne_iff_ne] at v
    obtain ⟨⟨⟨⟨⟨idx,mask⟩,nonzero⟩,nonfull⟩,charged⟩,incl⟩ := v
    have he : e ∈ cuts := by
      simp [e,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx]
    obtain ⟨q,hq,sol⟩ := hm.const (n := e.n) (by rwa [Nat.and_comm]) nonzero nonfull
    have card := Finset.card_le_card (Finset.filter_subset_filter (Cst e.n) lower)
    apply certs e he q (by omega)
    apply sol.mono le_rfl
    rintro x (⟨v,hv,rfl⟩ | hc)
    · rcases upper hv with h | h
      · exact Or.inl ⟨v,List.mem_toFinset.2 (List.contains_iff_mem.1 (List.all_eq_true.1 incl v (List.mem_toFinset.1 h))),rfl⟩
      · rcases (show v=0 ∨ v=mask5 by simpa using h) with rfl | rfl
        · exact Or.inr (by simp)
        · exact Or.inr (by simp [mask])
    · exact Or.inr hc
  | split y yes no ihY ihN =>
    intro lo hi v k t S ten hm lower upper
    have both : validatesAt limit g cuts (y::lo) hi yes = true ∧ validatesAt limit g cuts lo (hi.filter (· != y)) no = true := by
      simpa only [validatesAt,Bool.and_eq_true] using v
    obtain ⟨left,right⟩ := both
    by_cases mem : y ∈ S
    · apply ihY (y::lo) hi left ten hm _ upper
      intro x hx
      rcases List.mem_cons.1 (List.mem_toFinset.1 hx) with rfl | h
      · exact mem
      · exact lower (List.mem_toFinset.2 h)
    · apply ihN lo (hi.filter (· != y)) right ten hm lower
      intro x hx
      rcases upper hx with h | h
      · have ne : x ≠ y := fun eq => mem (eq ▸ hx)
        exact Or.inl (List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_toFinset.1 h,bne_iff_ne.2 ne⟩))
      · exact Or.inr h

def raw : List ℕ := 0 :: mask5 :: primary

lemma raw_mem {x : ℕ} : x ∈ available ↔ x ∈ raw := by
  simp [available,C,raw]

def blockedAt (limit g : ℕ) : Prop := ¬ Sol Z0 mask5 target5 limit (insert g available)

def allFirst (gates : List ℕ) : Bool :=
  let allowed := fun v => raw.contains v || gates.contains v
  raw.all (fun a => allowed (a ^^^ mask5) &&
    raw.all (fun b => allowed (op false a b) && allowed (op true a b)))

lemma firstLowerAt (limit : ℕ) (base : ¬ Sol Z0 mask5 target5 limit available) {gates : List ℕ} (check : allFirst gates = true)
    (bans : ∀ g ∈ gates, blockedAt limit g) {k : ℕ} (sol : Sol Z0 mask5 target5 k available) : limit + 2 ≤ k := by
  by_contra! small
  have full := sol.mono (show k ≤ limit + 1 by omega) (Set.Subset.rfl)
  have dispatch (g : ℕ) (good : (raw.contains g || gates.contains g) = true)
      (tail : Sol Z0 mask5 target5 limit (insert g available)) : False := by
    rw [Bool.or_eq_true] at good
    rcases good with h | h
    · have rawg := raw_mem.2 (List.contains_iff_mem.1 h)
      exact base (tail.mono le_rfl (Set.insert_subset rawg Set.Subset.rfl))
    · exact bans g (List.contains_iff_mem.1 h) tail
  cases full with
  | done h =>
    exact (show target5 ∉ raw by decide +kernel) (raw_mem.1 h)
  | @un _ _ a ha tail =>
    have pp := List.all_eq_true.1 check a (raw_mem.1 ha)
    rw [Bool.and_eq_true] at pp
    exact dispatch _ pp.1 tail
  | @bi _ _ d a b ha hb _ tail =>
    have pa := List.all_eq_true.1 check a (raw_mem.1 ha)
    rw [Bool.and_eq_true] at pa
    have pp := List.all_eq_true.1 pa.2 b (raw_mem.1 hb)
    rw [Bool.and_eq_true] at pp
    cases d
    · exact dispatch _ pp.1 tail
    · exact dispatch _ pp.2 tail

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

def bitPack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if f n then 2^n else 0) + bitPack f n

lemma packSmall (f : ℕ → Bool) (n : ℕ) : bitPack f n < 2^n := by
  induction n with
  | zero => simp [bitPack]
  | succ n ih =>
    simp only [bitPack,Nat.pow_succ]
    split <;> omega

lemma packAt (f : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    (bitPack f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i
      cases v : f n <;> simp [bitPack, v, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (packSmall f n)]
    · have less : i < n := by omega
      cases v : f n <;> simp [bitPack, v, Nat.testBit_two_pow_add_gt less,ih less]

def liveBan (limit g s : ℕ) : Prop :=
  ∀ k ≤ limit, ∀ t, ¬ Min Z0 mask5 target5 k t (stock g s).toFinset

lemma exactStock {g : ℕ} {S : Finset ℕ} (gmem : g ∈ S)
    (within : (S : Set ℕ) ⊆ insert g available) (proper : 0 ∉ S ∧ mask5 ∉ S) :
    ∃ s < 1024, S = (stock g s).toFinset := by
  let f := fun j => decide (primary.getD j 0 ∈ S)
  let s := bitPack f 10
  have small : s < 1024 := packSmall f 10
  refine ⟨s,small,?_⟩
  ext x
  constructor
  · intro hx
    rcases within hx with rfl | hp | hc
    · exact List.mem_toFinset.2 (List.mem_cons_self)
    · have keys : primary.all (fun x => (List.range 10).any (fun j => primary.getD j 0 == x)) = true := by decide +kernel
      have key := List.all_eq_true.1 keys x (List.mem_toFinset.1 hp)
      obtain ⟨j,hj,eq⟩ := List.any_eq_true.1 key
      have eq' := beq_iff_eq.1 eq
      have bit : s.testBit j = true := by
        rw [show s.testBit j = f j from packAt f (List.mem_range.1 hj)]
        exact decide_eq_true (eq'.symm ▸ hx)
      apply List.mem_toFinset.2
      apply List.mem_cons.2 (Or.inr _)
      exact List.mem_map.2 ⟨j,List.mem_filter.2 ⟨hj,bit⟩,eq'⟩
    · rcases (show x = 0 ∨ x = mask5 by simpa using hc) with rfl | rfl
      · exact (proper.1 hx).elim
      · exact (proper.2 hx).elim
  · intro hx
    rcases List.mem_cons.1 (List.mem_toFinset.1 hx) with rfl | hh
    · exact gmem
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.1 hh
      obtain ⟨hj,bit⟩ := List.mem_filter.1 mem
      have v := packAt f (List.mem_range.1 hj)
      have := v.symm.trans bit
      exact of_decide_eq_true this

lemma restrictedLive {bank : Set ℕ} (limit g : ℕ) (prior : ¬Sol Z0 mask5 target5 limit available)
    (masked : g &&& mask5 = g) (incl : bank ⊆ insert g available) (constants : ({0,mask5} : Set ℕ) ⊆ bank)
    (all : ∀ s < 1024, ((stock g s).toFinset : Set ℕ) ⊆ bank → 0 ∉ (stock g s).toFinset →
      mask5 ∉ (stock g s).toFinset → liveBan limit g s) : ¬Sol Z0 mask5 target5 limit bank := by
  classical
  intro run
  let e : ∃ k, Sol Z0 mask5 target5 k bank := ⟨limit,run⟩
  obtain ⟨k,kh,t,S,hs,live⟩ := (Nat.find_spec e).live
  have whole : (S : Set ℕ) ⊆ insert g available := fun x hx => incl (hs hx)
  have small : k ≤ limit := le_trans kh (Nat.find_min' e run)
  have hm : Min Z0 mask5 target5 k t S := by
    refine ⟨live,?_⟩
    intro q hq tail
    apply Nat.find_min e (lt_of_lt_of_le hq kh)
    apply tail.mono le_rfl
    rintro x (h | h)
    · exact hs h
    · exact constants h
  have gmem : g ∈ S := by
    by_contra absent
    apply prior (live.sol.mono small ?_)
    intro x hx
    rcases whole hx with rfl | h
    · exact (absent hx).elim
    · exact h
  have proper := hm.proper (by decide : target5 &&& mask5 = target5)
    (by decide : target5 ≠ 0) (by decide : target5 ≠ mask5) (by
      intro x hx
      rcases whole hx with rfl | hp | hc
      · exact masked
      · have bits : primary.all (fun x => x &&& mask5 == x) = true := by decide +kernel
        exact beq_iff_eq.1 (List.all_eq_true.1 bits x (List.mem_toFinset.1 hp))
      · rcases (show x=0 ∨ x=mask5 by simpa using hc) with rfl | rfl <;> simp)
  obtain ⟨s,sh,seq⟩ := exactStock gmem whole proper
  have sub : ((stock g s).toFinset : Set ℕ) ⊆ bank := by rwa [←seq]
  rw [seq] at proper hm
  exact all s sh sub proper.1 proper.2 k small t hm

lemma blockedOfLive (limit g : ℕ) (prior : ¬Sol Z0 mask5 target5 limit available)
    (masked : g &&& mask5 = g) (all : ∀ s < 1024, liveBan limit g s) : blockedAt limit g := by
  apply restrictedLive limit g prior masked (fun _ h => h) (fun _ h => Or.inr (Or.inr h))
  exact fun s hs _ _ _ => all s hs

def clashes (g s i j : ℕ) : Bool :=
  (mask5.testBit i == mask5.testBit j) && (target5.testBit i != target5.testBit j) &&
  (stock g s).all (fun w => w.testBit i == w.testBit j)

lemma liveBanOfClash (limit g s i j : ℕ) (c : clashes g s i j = true) : liveBan limit g s := by
  intro k _ t hm
  simp only [clashes,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at c
  apply c.1.2
  apply sameBits hm.1.sol c.1.1
  intro x hx
  exact beq_iff_eq.1 (List.all_eq_true.1 c.2 x (List.mem_toFinset.1 hx))

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

def round (p r : List (ℕ × ℕ)) (x : ℕ) : Prop := relabelBits r (relabelBits p x) = x

lemma liveRelabel (p r : List (ℕ × ℕ)) {m T k t : ℕ} {S : Finset ℕ}
    (live : Live Z0 m T k t S) (mask : round p r m) (bank : ∀ x ∈ S, round p r x) :
    Live Z0 (relabelBits p m) (relabelBits p T) k t (S.image (relabelBits p)) := by
  induction live with
  | stop => simpa using (Live.stop (R := Z0) (m := relabelBits p m) (T := relabelBits p T))
  | @un k t a U prev ih =>
    have ha := bank a (by simp)
    have extended : ∀ x ∈ insert (a ^^^ m) U, round p r x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hu
      · unfold round at ha mask ⊢
        simp only [relabel_not,ha,mask]
      · exact bank x (by simp [hu])
    have next := ih extended
    simp only [Finset.image_insert,relabel_not] at next ⊢
    exact .un next
  | @bi k t d a b U neq _ prev ih =>
    have ha := bank a (by simp)
    have hb := bank b (by simp)
    have distinct : relabelBits p a ≠ relabelBits p b := by
      intro eq
      apply neq
      calc a = relabelBits r (relabelBits p a) := ha.symm
           _ = relabelBits r (relabelBits p b) := congrArg _ eq
           _ = b := hb
    have extended : ∀ x ∈ insert (op d a b) U, round p r x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hu
      · unfold round at ha hb ⊢
        simp only [relabel_binary,ha,hb]
      · exact bank x (by simp [hu])
    have next := ih extended
    simp only [Finset.image_insert,relabel_binary] at next ⊢
    exact .bi distinct (al0 _ _ _) next

lemma minRelabel (p r : List (ℕ × ℕ)) {m T k t : ℕ} {S : Finset ℕ}
    (hm : Min Z0 m T k t S) (mask : round p r m) (target : round p r T)
    (bank : ∀ x ∈ S, round p r x) :
    Min Z0 (relabelBits p m) (relabelBits p T) k t (S.image (relabelBits p)) := by
  refine ⟨liveRelabel p r hm.1 mask bank,?_⟩
  intro q hq smaller
  apply hm.2 q hq
  have mapped := relabel_solution r smaller (U := C m S) (by
    rintro x (h | hc)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 h
      rw [show relabelBits r (relabelBits p w) = w from bank w hw]
      exact Or.inl hw
    · rcases (show x = 0 ∨ x = relabelBits p m by simpa using hc) with rfl | rfl
      · exact Or.inr (by simp [relabel_zero])
      · exact Or.inr (by simp [show relabelBits r (relabelBits p m) = m from mask]))
  rwa [show relabelBits r (relabelBits p m) = m from mask,
       show relabelBits r (relabelBits p T) = T from target] at mapped

def symmetryFits (p r : List (ℕ × ℕ)) (g s h t : ℕ) : Bool :=
  (relabelBits p mask5 == mask5) && (relabelBits r mask5 == mask5) &&
  (relabelBits p target5 == target5) && (relabelBits r target5 == target5) &&
  (stock g s).all (fun x => relabelBits r (relabelBits p x) == x) &&
  ((stock g s).toFinset.image (relabelBits p) == (stock h t).toFinset)

lemma transferBan (limit : ℕ) {p r : List (ℕ × ℕ)} {g s h t : ℕ}
    (pass : symmetryFits p r g s h t = true) (ban : liveBan limit h t) : liveBan limit g s := by
  intro k ksmall v hm
  simp only [symmetryFits,Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨m1,m2⟩,t1⟩,t2⟩,bank⟩,mapped⟩ := pass
  have next := minRelabel p r hm (by simp [round,m1,m2]) (by simp [round,t1,t2]) (by
    intro x hx
    exact beq_iff_eq.1 (List.all_eq_true.1 bank x (List.mem_toFinset.1 hx)))
  rw [m1,t1,mapped] at next
  exact ban k ksmall v next

def firstFits (p : List (ℕ × ℕ)) (g h : ℕ) : Bool :=
  (relabelBits p mask5 == mask5) && (relabelBits p target5 == target5) &&
  (relabelBits p g == h) && primary.all (fun x => primary.contains (relabelBits p x))

lemma transferFirst (limit : ℕ) {p : List (ℕ × ℕ)} {g h : ℕ}
    (fits : firstFits p g h = true) (ban : blockedAt limit h) : blockedAt limit g := by
  intro run
  apply ban
  simp only [firstFits,Bool.and_eq_true,beq_iff_eq] at fits
  obtain ⟨⟨⟨mask,trg⟩,gate⟩,primaryMap⟩ := fits
  have mapped := relabel_solution p run (U := insert h available) (by
    rintro x (rfl | (hp | hc))
    · exact Or.inl gate
    · exact Or.inr (Or.inl (List.mem_toFinset.2 (List.contains_iff_mem.1
        (List.all_eq_true.1 primaryMap x (List.mem_toFinset.1 hp)))))
    · rcases (show x=0 ∨ x=mask5 by simpa using hc) with rfl | rfl
      · exact Or.inr (Or.inr (by simp [relabel_zero]))
      · exact Or.inr (Or.inr (by simp [mask])))
  rwa [mask,trg] at mapped

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

def pays (limit g s s₀ n b : ℕ) : Bool :=
  validatesAt limit g [⟨s₀,n,b⟩] (stock g s) (stock g s) (.useCut 0)

theorem liveBanOfPaid (limit g s s₀ n b : ℕ) (enough : pays limit g s s₀ n b = true)
    (lower : cutBound g s₀ n b) : liveBan limit g s := by
  intro k hk t hm
  apply validatedAt limit (g := g) (cuts := [⟨s₀,n,b⟩]) _ (.useCut 0) _ _ enough hk hm
  · exact Finset.Subset.rfl
  · exact sub_C _ _
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    exact lower

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

structure Change where
  forward : List (ℕ × ℕ)
  reverse : List (ℕ × ℕ)
deriving Inhabited

structure OrbitRow where
  gate : ℕ
  supports : List ℕ
  words : List ℕ

structure Route where
  gate : ℕ
  canonical : ℕ
  index : ℕ

def routeFits (trans : List Change) (rows : List OrbitRow) (r : Route) : Bool :=
  rows.any (fun row => row.gate == r.canonical) &&
  firstFits (trans.getD r.index default).forward r.gate r.canonical

def receipts (rows : List OrbitRow) : List (ℕ × ℕ) :=
  rows.flatMap (fun row => row.supports.map (fun s => (row.gate,s)))

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Signed

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Cuts
open Lower74Signed

abbrev forwardCells : List (ℕ × ℕ) := bitsToPairs 0

def reverseCells : List (ℕ × ℕ) :=
  forwardCells.map (fun e => (e.2.log2,2^e.1))

def encodeTable (x : ℕ) : ℕ := relabelBits forwardCells x

def signedFits (g s : ℕ) (wires : List ℕ) : Bool :=
  (stock g s).all (fun x => relabelBits reverseCells (encodeTable x) == x) &&
  ((stock g s).toFinset.image encodeTable == wires.toFinset)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem encodedMask : encodeTable mask5 = Lower74Signed.mz 0 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem encodedTarget : encodeTable target5 = Lower74Signed.tz 0 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem maskRound : round forwardCells reverseCells mask5 := by unfold round; decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem targetRound : round forwardCells reverseCells target5 := by unfold round; decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem encodedPrimary : primary.map encodeTable = Lower74Signed.baseRawP := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem liftSignedMin {g s k t : ℕ} {wires : List ℕ}
    (fit : signedFits g s wires = true) (min : Min Z0 mask5 target5 k t (stock g s).toFinset) :
    Lower74Signed.Min Lower74Signed.Z0 (Lower74Signed.mz 0) (Lower74Signed.tz 0) k t wires.toFinset := by
  simp only [signedFits,Bool.and_eq_true,beq_iff_eq] at fit
  have lifted := minRelabel forwardCells reverseCells min maskRound targetRound (by
    intro x hx
    exact beq_iff_eq.1 (List.all_eq_true.1 fit.1 x (List.mem_toFinset.1 hx)))
  change Min Z0 (encodeTable mask5) (encodeTable target5) k t ((stock g s).toFinset.image encodeTable) at lifted
  rw [encodedMask,encodedTarget,fit.2] at lifted
  exact lifted

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem liveBanOfSigned (limit g s : ℕ) (wires : List ℕ)
    (fit : signedFits g s wires = true)
    (ban : ∀ k ≤ limit, ∀ t, ¬ Lower74Signed.Min Lower74Signed.Z0
      (Lower74Signed.mz 0) (Lower74Signed.tz 0) k t wires.toFinset) : liveBan limit g s :=
  fun k small t min => ban k small t (liftSignedMin fit min)

end Lower74Assembly

namespace Lower74Assembly
open Table124074 Lower74Cuts
open Lower74Signed

structure RuleRow where
  gate : ℕ
  supports : List ℕ
  rules : List ℕ
  moves : List ℕ

def orbitView (r : RuleRow) : OrbitRow := ⟨r.gate,r.supports,[]⟩

def ruleMask (r : ℕ) := r % 1024
def leftCell (r : ℕ) := r / 1024 % 32
def rightCell (r : ℕ) := r / 32768

def ruleValid (g r : ℕ) : Bool :=
  let i := leftCell r
  let j := rightCell r
  (mask5.testBit i == mask5.testBit j) && (target5.testBit i != target5.testBit j) &&
  (g.testBit i == g.testBit j) && (List.range 10).all (fun k =>
    (ruleMask r).testBit k || ((primary.getD k 0).testBit i == (primary.getD k 0).testBit j))

lemma banFromRule (limit g s r : ℕ) (valid : ruleValid g r = true)
    (absent : s &&& ruleMask r = 0) : liveBan limit g s := by
  apply liveBanOfClash limit g s (leftCell r) (rightCell r)
  simp only [ruleValid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at valid
  simp only [clashes,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨⟨valid.1.1.1,valid.1.1.2⟩,List.all_eq_true.2 ?_⟩
  intro a ha
  apply beq_iff_eq.2
  rcases List.mem_cons.1 ha with rfl | h
  · exact valid.1.2
  obtain ⟨k,mem,rfl⟩ := List.mem_map.1 h
  obtain ⟨hk,bit⟩ := List.mem_filter.1 mem
  have atK := congrArg (fun x : ℕ => x.testBit k) absent
  have off : (ruleMask r).testBit k = false := by
    simpa only [Nat.testBit_and,bit,Bool.true_and,Nat.zero_testBit] using atK
  have matchBits := List.all_eq_true.1 valid.2 k hk
  simpa only [off,Bool.false_or,beq_iff_eq] using matchBits

def origin (m : ℕ) := m % 1024
def destination (m : ℕ) := m / 1024 % 1024

def routeValid (changes : List Change) (row : RuleRow) (m : ℕ) : Bool :=
  let op := changes.getD (m / 1048576) default
  row.supports.contains (destination m) &&
    symmetryFits op.forward op.reverse row.gate (origin m) row.gate (destination m)

def ruleClaims (changes : List Change) (row : RuleRow) : Bool :=
  (row.gate &&& mask5 == row.gate) && row.rules.all (ruleValid row.gate) &&
  row.moves.all (routeValid changes row)

def supportCovered (row : RuleRow) (s : ℕ) : Bool :=
  row.rules.any (fun r => (s &&& ruleMask r) == 0) ||
    row.supports.contains s || row.moves.any (fun m => origin m == s)

def allSupports (row : RuleRow) : Bool :=
  (List.range 16).all (fun b => (List.range 64).all (fun j => supportCovered row (b*64+j)))

lemma blockedByRules (limit : ℕ) (prior : ¬ Sol Z0 mask5 target5 limit available)
    (changes : List Change) (row : RuleRow) (claims : ruleClaims changes row = true)
    (coverage : allSupports row = true)
    (ban : ∀ s ∈ row.supports, liveBan limit row.gate s) : blockedAt limit row.gate := by
  simp only [ruleClaims,Bool.and_eq_true,beq_iff_eq] at claims
  apply blockedOfLive limit row.gate prior claims.1.1
  intro s hs
  have bb := List.all_eq_true.1 coverage (s/64) (List.mem_range.2 (by omega))
  have hit := List.all_eq_true.1 bb (s % 64) (List.mem_range.2 (by omega))
  rw [show s/64*64+s % 64 = s by omega] at hit
  simp only [supportCovered,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,beq_iff_eq] at hit
  rcases hit with (⟨r,hr,off⟩ | where_) | ⟨m,hm,eq⟩
  · exact banFromRule limit row.gate s r (List.all_eq_true.1 claims.1.2 r hr) off
  · exact ban s where_
  · have moved := List.all_eq_true.1 claims.2 m hm
    simp only [routeValid,Bool.and_eq_true,List.contains_iff_mem] at moved
    rw [←eq]
    exact transferBan limit moved.2 (ban _ moved.1)

lemma minimumByRules (limit : ℕ) (changes : List Change) (rows : List RuleRow) (moves : List Route)
    (hs : ∀ r ∈ rows, ruleClaims changes r = true ∧ allSupports r = true)
    (first : allFirst (moves.map Route.gate) = true)
    (dispatch : moves.all (routeFits changes (rows.map orbitView)) = true)
    (bans : ∀ p ∈ receipts (rows.map orbitView), liveBan limit p.1 p.2)
    {k : ℕ} (sol : Sol Z0 mask5 target5 k available) : limit + 2 ≤ k := by
  classical
  by_contra! small
  let ex : ∃ n, Sol Z0 mask5 target5 n available := ⟨k,sol⟩
  have best := Nat.find_spec ex
  have short := Nat.find_min' ex sol
  have nz : Nat.find ex ≠ 0 := by
    intro h
    have zero : Sol Z0 mask5 target5 0 available := by simpa only [h] using best
    cases zero with
    | done ht => exact (show target5 ∉ raw by decide +kernel) (raw_mem.1 ht)
  let q := Nat.find ex - 1
  have prior : ¬ Sol Z0 mask5 target5 q available := Nat.find_min ex (by dsimp [q]; omega)
  have low : q ≤ limit := by dsimp [q]; omega
  have noFirst : ∀ g ∈ moves.map Route.gate, blockedAt q g := by
    intro g hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hg
    have step := List.all_eq_true.1 dispatch r hr
    simp only [routeFits,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at step
    obtain ⟨⟨v,hv,eq⟩,fit⟩ := step
    obtain ⟨row,mem,rfl⟩ := List.mem_map.1 hv
    apply transferFirst q fit
    rw [←eq]
    have ok := hs row mem
    apply blockedByRules q prior changes row ok.1 ok.2
    intro s sh n hn t hm
    apply bans (row.gate,s) _ n (le_trans hn low) t hm
    apply List.mem_flatMap.2
    refine ⟨orbitView row,List.mem_map.2 ⟨row,mem,rfl⟩,?_⟩
    exact List.mem_map.2 ⟨s,sh,rfl⟩
  have impossible := firstLowerAt q prior first noFirst best
  dsimp [q] at impossible
  omega

end Lower74Assembly
namespace Lower74Assembly.MinimalCanonical
open Table124074 Lower74Cuts
open Lower74Signed
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def digits (width : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, word => (word % 2^width) :: digits width n (word >>> width)

private def changeOf (p : List ℕ) : Change :=
  ⟨(List.range 25).map (fun i => (i,2^(p.getD i 0))),
   (List.range 25).map (fun i => (p.getD i 0,2^i))⟩

def orbitTransforms : List Change := [changeOf (digits 5 25 0x18bdab49ca307b9ac5a928398a418820), changeOf (digits 5 25 0x17c5ab46b98b54a7183d09398a320820), changeOf (digits 5 25 0x18bda959ca2f839ac52c831002941ca6), changeOf (digits 5 25 0x17c5a956b98a5ca717c0641002849ca6), changeOf (digits 5 25 0x715a2c306b0594147a924c4dc81de4d), changeOf (digits 5 25 0x23da2c0168f504d582c89c4dc345e4d), changeOf (digits 5 25 0x715991306ab8141453d03bb649261d3), changeOf (digits 5 25 0x23d9910168a784d55c068bb6444e1d3)]

private def row0 : RuleRow := ⟨1, digits 10 26 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf7fdfb7dddf6f7fdfe7f5fb7ddef, digits 20 20 0x6bb00112803264053a2010d80321407c920088c029ca0298608d818658142d0120d4116c80c2bc0a0c0092a8060ac0509803, digits 23 10 0xfeffd9f5fdb3dbf76777decbff7f97fafe2fedfa5f7becbf77b97beef⟩

private def row1 : RuleRow := ⟨2, digits 10 26 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf7fdfb7dddf6f7fdfe7f5fb7ddef, digits 20 20 0x6bb0011280326400122010d803214000d20ad8c029ca0298608d818658142d012158116c80c2bc0a24c092a8061b40501403, digits 23 10 0xfeffd9f5fdb3dbf76777decbff7f97fafe2fedfa5f7becbf77b97beef⟩

private def row2 : RuleRow := ⟨4, digits 10 26 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf7fdfb7dddf6f7fdfe7f5fb7ddef, digits 20 20 0x6bb003a68032640012203a1803214000d20ad8c029ca0004608d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 10 0xfeffd9f5fdb3dbf76777decbff7f97fafe2fedfa5f7becbf77b97beef⟩

private def row3 : RuleRow := ⟨8, digits 10 21 0x3fff7fdbeffbbedf7fdef77dbeffbfafbbdeef7fdfe7f5fb7ddef, digits 20 20 0x6bb001128032640012203a180321407c920088c029ca0004608d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 15 0x12ffffa3fffecf7ffb9dffef37ffbe5f7ef47efdd9ddfaf37bf3e5efdf47dfbd9bbf5f2efdfa3dfbec7fafd⟩

private def row4 : RuleRow := ⟨1023, digits 10 29 0x3ffff7f7fd7effb7bfefbbdedfb6ed7afebbaddff7dddf75dbf6d7fdfd7edf97ddf57bded, digits 20 14 0x6bb0011280326400122010d803214000d20088c029ca0004608d818658146c80c01403, digits 23 43 0xbfdff8feffdbfd7fa3faff2bf5fd97dbf72effdf5defbcbbef75f6fedbed7da7db7b2bb7f5d76beb2edbd55d7f9ebadf3975de69edfbb3db7747b5ee56fbbf1ddf7b7baef4775de56ebbb2db76e2ffdfedfdbf8bfb7e97defb6fadf45f5be4bf77bb7e6f62fcdea5efbbdbdb7717b6ed4febfc9f97e93eafb27b5ee⟩

private def row5 : RuleRow := ⟨1024, digits 10 21 0x3fff7fdbeffbbedf7fdef77dbeffbfafbbdeef7fdfe7f5fb7ddef, digits 20 20 0x6bb0011280326400122010d803214000d20088c029ca0004608d818658142d0120d4116c80c2bc0a0c009434060ac0501403, digits 23 15 0x12ffffa3fffecf7ffb9dffef37ffbe5f7ef47efdd9ddfaf37bf3e5efdf47dfbd9bbf5f2efdfa3dfbec7fafd⟩

private def row6 : RuleRow := ⟨4096, digits 10 26 0xffffdfeff7fbfbfefbbdeefb7ebf7fdf77bddf6fbfefdbeef7bbdff7f5fb7ddef, digits 20 20 0x6bb0011280326400122010d803214000d20088c029ca0004608d818760142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 10 0x17fbff2effdf5defbcbbef75777edaedfd75d7f9eb7ddf95fb7f27f5fe⟩

private def row7 : RuleRow := ⟨31775, digits 10 72 0xffffeff7fcfeff9fdff6fcfeffbbebf7fdef77dcf6fd9f5fd6f4fcff3bcbeffbeef7bceefb9edfb6ecfafebbabdff7edf77cdef79ddf76dcf6fdbb6bbfefebf6fcbeef9bdef6bceefbbaeb7fdfe7f5fc7edf97ddf67cdef7b9eb, digits 20 14 0x6bb0011280326400122010d803214000d20088c029ca0004608d8182d0122bc0a0ac05, []⟩

private def row8 : RuleRow := ⟨1047552, digits 10 29 0x3ffff7f7fd7eff9fbfefbbdedfb6ed7afe9f7fdf777dd76fd9dff7f5fb7e5f77d5ef7ade7, digits 20 14 0x6bb0011280326400122010d803214000d20088c029ca0004602d0120d4116c80c01403, digits 23 43 0xbfdff8feffdbfd7fa3faff2bf5fd8fcff5aeffdf5defbcbbef75f6fedbed7da7db7b2bb7f5d76beb2edbd55d7f9efa7f2d74fe39edfbb3db7747b5ee4f4fd5adf77e3bbef6f75de8eebbcadd7763b3ed65ffbfdbfb7f17f6fd2fbdf6df5be8beb7c97eef76fcdec5f9bd4bdf77979eeb2f5dce9fd7f93f2fd27d5f6⟩

private def row9 : RuleRow := ⟨1048575, digits 10 28 0xffffdfdfeffb7e7effbeef7b7ebfaeeb7a7dff7dddf6fdb7677fdfd7edf77bded7ade7, digits 20 16 0x6bb0011280326400122010d803214000d20088c029ca0004606c80c2bc0a0c0092a8060ac0501403, digits 23 32 0x5feffc7f7fed7dbf71f9feb5dffbebbdf7977deebedfdb5dbfaebaff3d75be72ebbcd7d3f96ba7f1cf6fdd9e9fab5beefc777ded6dbb71d9f6b2ffdfedfdbf8bfb7e97defb2fddee5efbbdbdb7717b6ed2f3dd65ebb9d3faff27b5ee⟩

private def row10 : RuleRow := ⟨1082431, digits 10 44 0xffffeff7f7fdbeffbbdff7bddf5fd6f3fceeffbeef7b7edbafebb7fdfb7dddf76dbf6ed7f5ed7757d5b4fd39ff7f9fd7edfa7ddf67bdee, digits 20 16 0x6bb0011280326400122010d803214000d20088c0004608d818658142d0126c80c2bc0a2a80601403, digits 23 19 0x7f7fecfedfd1f5fdb3eb7b47b7eecf6ddd1ddf7b3bb6f4757d6ceadad17feff2ff5fc5fdbf4bef7d97dafa2fddee5fabd8bdf7797baee⟩

private def row11 : RuleRow := ⟨1083361, digits 10 32 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf7fdfb7dddf6f7fdfe7f5fb7ddef77dde775db75dcf, digits 20 18 0x6bb00112803264010d8032140088c029ca0298608d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 16 0x3fbff67d7f6cf6fdd9ddf7b2ffdfe5febf8bfb7e97defb2fddee5efbbcbbf6f977ade2eedba5d7b6cbb76b973ecf⟩

private def row12 : RuleRow := ⟨1113121, digits 10 45 0x3fff7fdbeffbbedf9fe6f97e4f7fdef77dcf6fd7f5bd5f53d3f4bbfefebeef7bceefbaedfb7adbb6ad7b4ecfb2dff7f9fd7edfa7ddf37bdeb, digits 20 14 0x6bb00112803264053a2010d8032140088c08d8182d0120d4112bc0a0c0092a80601403, digits 23 36 0x97fffd1ffff67bffdcb7ffa9dffef39ffce6fff7cd7feb97dfbd1fbf765b7ed4eefd79cdfa737bf3e6b7e5cbdfbe8fbf7b2d7eea72fd9cddfaf9abf572f3e7a3e7cecb4f9a9b9f1f353e2e5dfbf47bf7d967ef534fdae5d7af47af5d965eb51febf65bd7d47eadd⟩

private def row13 : RuleRow := ⟨4194304, digits 10 11 0x3ffeffb7dff77dbdff7f5fb7ddef, digits 20 20 0x6bb0011280326400122010d803214000d20088c029ca00046095c18760142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 25 0x67fffe8ffffb7bffee77ffbcdffef5dffbf9f7f7a3f7eebedfdb5dbfafb77f3f3f7df47dfbd3dbf77377ebf3dfbf47bf7d3bbef65ffbfdbfb7f17f6fd2fbdf65fbbdcbdf77a7f5fe⟩

private def row14 : RuleRow := ⟨4329631, digits 10 44 0xffffeff7fcfdff6fbfdff7bddf73d7f5bcfeffbeef7bcedfb6ebf7fdfb7ddf377ddb6fd7f5ed775cd5f56d3dff7f9fd7f1fb7e9f77d9ef, digits 20 16 0x6bb0011280326400122010d803214000d20088c0004608d818658142d012158116c80c2bc0a2a806, digits 23 19 0x7f7fecfedfd1f5fdb3eb7b47b7eecf6ddd1ddf7b3bb6f4757d6ceadad17feff2ff5fc5fdbf4bf97e17defb2fb5f45fbbdcbf57b17beef⟩

private def row15 : RuleRow := ⟨4357252, digits 10 53 0x3ffff7fbfe7f7fcfefeffbeef7bbeebb9edfb3ebf7fdf77bde777dcf6fcff3ecf73bceb39cdf33cbeffbf6fbbe6f7bceef9fe7d9ee799de739bdff7f5fb7e5f77cdef, digits 20 14 0x6bb0063a8032640012203214000d20004608d818658142d0120d4112bc0a0c00901403, digits 23 28 0x5feffcbf9fe977fefaef7de5df7babbbf6d773ed2eebd95dbfaebb3f4d75fe7adf77e5bcef4b3fd7d67baf2cfb5d59deb6b39d69675acacdf57599ea6b2fd3d5fb7f2be6fa53ecfca799e93faff27e5fa⟩

private def row16 : RuleRow := ⟨5412005, digits 10 48 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf9fe7b9de5f8fdff7edf777dbf3fcfb3dcdf2f7fdfe7f5fb7ddef77dde775db75dcf5fd7e5f57b5dd6f, digits 20 14 0x6bb00326403214029ca08d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 24 0x3fbff67d7f6cf6fdd9e5f9b3bbef6737cecbff7f97fafe2fedfa5f7becbf77b97beef2efdbe5deb78bbb6e975edb2eddae5cfb3caff3f95fa7e2becfa5779ecaf73b95be6f⟩

private def row17 : RuleRow := ⟨8659231, digits 10 36 0xfffdff6fbfeefb7dff7bddf6fbfefebeef7bbebfafabbadeb6abdff7f9fd7edf77d9ef3fcfe3f4fc3ecf73d8ef, digits 20 16 0x11280326400122010d8000d20088c029ca0004608d818658142d0121dc116c80c2bc0a2a8061b405, digits 23 28 0x97fffd1ffff61fffe4f7ffb9dffef2bffda6fff7cbefde8fdfbb0fbf72777ebcaefd69bdf9f2f7efa3efdec3dfbc95bf6d377ebe5dfbf47bf7d877ef92afdda3fd7ec3fafc95f5ed1f6af61ed5e43f5fc⟩

private def row18 : RuleRow := ⟨12988812, digits 10 48 0xffffdfeff7fbfbfefbbdeefb7ebf7fdf77bddf6fcff3ecf73bcdf2fbfefdbeef7bbebfafabdaeeb7abdff7f5fb7ddef5fd7d5ed775bcff3f4fb3dcef, digits 20 14 0x326400122010d80004608d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 24 0x5feffcbbff7d77bef2efbdd5ddfb6bb7f5d75fe7adf77e59febeb3dd7967daeacef5b59beaeb2fd3d5fb7f2afedf55edbcabeb755776daaded7557d9e9fd7f92fabf23f4fe⟩

private def row19 : RuleRow := ⟨16236015, digits 10 42 0xffffdfeff7fbfbfefbbdeefb7ebf7fdf77bddf6fbfefdbeef7bbdff7f5fb7ddef6fdbe6f5bb6ddaf5fd7d5ed775bcff3f4fb3dcef, digits 20 16 0x10d803214000d20088c029ca0004608d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 18 0x17fbff2effdf5defbcbbef75777edaedfd75d7f9eb7ddf95fb7f27f5fe4dfbbe9bd77937ceea6eddb4dbbae9af73d2fabf23f4fe⟩

private def row20 : RuleRow := ⟨31389629, digits 10 42 0xffffeff7f7fbfdff7bddf5fcfeffbeef7b7ebf9fe7b9de5f8fdff7edf777dbf3fcfb3dcdf2f7fdfe7f5fb7ddef6fdbe6f5bb6ddaf, digits 20 16 0x6bb00112800122010d8000d2029ca08d818658142d0120d4116c80c2bc0a0c0092a8060ac0501403, digits 23 18 0xfeffd9f5fdb3dbf76797e6ceefbd9cdf3b2ffdfe5febf8bfb7e97defb2fddee5efbbcb7f5f96fabe2ded7a5b7aecb775b96beaf⟩

private def row21 : RuleRow := ⟨32641156, digits 10 11 0x3ffeffb7dff77dbdff7f5fb7ddef, digits 20 20 0x6bb00b62803264001220b5d803214000d20ad8c0a58a0004608d818658143d812158116c80c2bc0a0c0092a8060ac0501403, digits 23 25 0x67fffe8ffffb7bffee77ffbcdffef5dffbf9f7f7a3f7eebedfdb5dbfafb77f3f3f7df47dfbd3dbf77377ebf3dfbf47bf7d3bbef65ffbfdbfb7f17f6fd2fbdf65fbbdcbdf77a7f5fe⟩

private def families : List RuleRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21]

set_option maxRecDepth 100000 in
private def gateRoutes : List Route := [⟨1,1,0⟩, ⟨2,2,0⟩, ⟨4,4,0⟩, ⟨8,8,0⟩, ⟨16,8,1⟩, ⟨32,2,2⟩, ⟨64,1,2⟩, ⟨128,4,2⟩, ⟨256,8,2⟩, ⟨512,8,3⟩, ⟨1023,1023,0⟩, ⟨1024,1024,0⟩, ⟨2048,1024,2⟩, ⟨4096,4096,0⟩, ⟨8192,1,4⟩, ⟨16384,2,5⟩, ⟨31775,31775,0⟩, ⟨32736,31775,2⟩, ⟨32768,1024,1⟩, ⟨65536,1024,3⟩, ⟨131072,4096,1⟩, ⟨262144,2,4⟩, ⟨524288,1,5⟩, ⟨1015839,31775,1⟩, ⟨1016800,31775,3⟩, ⟨1047552,1047552,0⟩, ⟨1048575,1048575,0⟩, ⟨1048576,4096,4⟩, ⟨1082431,1082431,0⟩, ⟨1083361,1083361,0⟩, ⟨1113121,1113121,0⟩, ⟨2065441,1113121,1⟩, ⟨2097152,4096,6⟩, ⟨2164831,1083361,2⟩, ⟨2165730,1082431,2⟩, ⟨2194498,1113121,2⟩, ⟨3115074,1113121,3⟩, ⟨3247203,1047552,4⟩, ⟨4194304,4194304,0⟩, ⟨4329631,4329631,0⟩, ⟨4330468,4329631,2⟩, ⟨4357252,4357252,0⟩, ⟨5214340,4357252,1⟩, ⟨5412005,5412005,0⟩, ⟨6494406,5412005,2⟩, ⟨8388608,4,4⟩, ⟨8659231,8659231,0⟩, ⟨8659944,8659231,2⟩, ⟨8682760,1082431,4⟩, ⟨9412872,1083361,5⟩, ⟨9741609,31775,4⟩, ⟨10824010,31775,6⟩, ⟨12988812,12988812,0⟩, ⟨16236015,16236015,0⟩, ⟨16777216,4,5⟩, ⟨17318431,8659231,1⟩, ⟨17318896,8659231,3⟩, ⟨17333776,1083361,4⟩, ⟨17809936,1082431,5⟩, ⟨18400817,31775,5⟩, ⟨19483218,31775,7⟩, ⟨21648020,12988812,1⟩, ⟨24895223,16236015,1⟩, ⟨25977624,1023,4⟩, ⟨29224827,1048575,4⟩, ⟨31389629,31389629,0⟩, ⟨32472030,31389629,2⟩, ⟨32505887,12988812,4⟩, ⟨32506848,12988812,6⟩, ⟨32537600,5412005,4⟩, ⟨32538623,31389629,4⟩, ⟨32539681,4357252,4⟩, ⟨32573506,4357252,6⟩, ⟨32641156,32641156,0⟩, ⟨32776456,4329631,4⟩, ⟨33047056,4329631,5⟩, ⟨33521664,5412005,5⟩, ⟨33522687,31389629,5⟩, ⟨33553439,16236015,4⟩, ⟨33554400,16236015,6⟩]

def exactCases : List (ℕ × ℕ) := receipts (families.map orbitView)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactCaseCount : exactCases.length = 760 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allFirstGates : allFirst (gateRoutes.map Route.gate) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstTransforms : gateRoutes.all (routeFits orbitTransforms (families.map orbitView)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass0 : ruleClaims orbitTransforms row0 = true ∧ allSupports row0 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass1 : ruleClaims orbitTransforms row1 = true ∧ allSupports row1 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass2 : ruleClaims orbitTransforms row2 = true ∧ allSupports row2 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass3 : ruleClaims orbitTransforms row3 = true ∧ allSupports row3 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass4 : ruleClaims orbitTransforms row4 = true ∧ allSupports row4 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass5 : ruleClaims orbitTransforms row5 = true ∧ allSupports row5 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass6 : ruleClaims orbitTransforms row6 = true ∧ allSupports row6 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass7 : ruleClaims orbitTransforms row7 = true ∧ allSupports row7 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass8 : ruleClaims orbitTransforms row8 = true ∧ allSupports row8 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass9 : ruleClaims orbitTransforms row9 = true ∧ allSupports row9 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass10 : ruleClaims orbitTransforms row10 = true ∧ allSupports row10 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass11 : ruleClaims orbitTransforms row11 = true ∧ allSupports row11 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass12 : ruleClaims orbitTransforms row12 = true ∧ allSupports row12 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass13 : ruleClaims orbitTransforms row13 = true ∧ allSupports row13 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass14 : ruleClaims orbitTransforms row14 = true ∧ allSupports row14 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass15 : ruleClaims orbitTransforms row15 = true ∧ allSupports row15 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass16 : ruleClaims orbitTransforms row16 = true ∧ allSupports row16 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass17 : ruleClaims orbitTransforms row17 = true ∧ allSupports row17 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass18 : ruleClaims orbitTransforms row18 = true ∧ allSupports row18 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass19 : ruleClaims orbitTransforms row19 = true ∧ allSupports row19 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass20 : ruleClaims orbitTransforms row20 = true ∧ allSupports row20 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pass21 : ruleClaims orbitTransforms row21 = true ∧ allSupports row21 = true := by constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem passed : ∀ t ∈ families, ruleClaims orbitTransforms t = true ∧ allSupports t = true := by
  simp only [families,List.forall_mem_cons]
  exact ⟨pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21,by simp⟩

private def caseCode (p : ℕ × ℕ) : ℕ := p.1*1024+p.2
private def rising (bound : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x::xs => (bound < caseCode x) && rising (caseCode x) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem uniqueWhenRising (xs : List (ℕ × ℕ)) :
    ∀ bound, rising bound xs = true → xs.Nodup ∧ ∀ x ∈ xs, bound < caseCode x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro b good
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨nd,after⟩ := ih (caseCode x) good.2
    constructor
    · exact List.nodup_cons.2 ⟨fun h => (Nat.lt_irrefl _ (after x h)),nd⟩
    · intro y mem
      rcases List.mem_cons.1 mem with rfl | h
      · exact good.1
      · exact Nat.lt_trans good.1 (after y h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listedOnce : exactCases.Nodup := (uniqueWhenRising _ 0 (by decide +kernel)).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem thirteenOfExactCases
    (checks : ∀ p ∈ exactCases, liveBan 11 p.1 p.2)
    (D : Circuit) (fan : FanInTwo D)
    (correct : Represents (fun (i j : Fin 5) => (29080773 : Nat).testBit (5*i.val+j.val)) D) :
    13 ≤ D.size :=
  minimumByRules 11 orbitTransforms families gateRoutes passed allFirstGates firstTransforms checks
    (onFive D fan correct)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minimumFromCasesAt (limit : Nat) (checks : ∀ p ∈ exactCases, liveBan limit p.1 p.2)
    {k : Nat} (sol : Sol Z0 mask5 target5 k available) : limit + 2 ≤ k :=
  minimumByRules limit orbitTransforms families gateRoutes passed allFirstGates firstTransforms checks sol

abbrev seedRows := families
abbrev seedRoutes := gateRoutes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seedRowsChecked : ∀ r ∈ seedRows, ruleClaims orbitTransforms r = true ∧ allSupports r = true := passed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seedRoutesChecked : seedRoutes.all (routeFits orbitTransforms (seedRows.map orbitView)) = true := firstTransforms

end Lower74Assembly.MinimalCanonical

namespace Lower74Signed
variable [Config]
def exactWireList (E Q : List (ℕ × ℕ)) (Z : ℕ) (V : List ℕ) : List W :=
  (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => V.contains w.s)

noncomputable def topStock (E Q : List (ℕ × ℕ)) (Z K t : ℕ) (V : List ℕ) (H ph : ℕ) : Bool :=
  let v := exactWireList E Q Z V
  topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K H ph K t
    (pL (Q.map fun e => 16 + (K - e.2)) - sumc v) v

lemma excludeExact {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {V : List ℕ}
    (hE6 : ∀ e ∈ E, e ∈ six) (hp : pOk Z Q = true) (hk : k < L) (hL : L ≤ 16)
    (inside : V.all (fun v => (rawL E).any (fun w => v == (w &&& mz Z))) = true)
    (prim : rawP.all (fun w => let v := w &&& mz Z; v == 0 || v == mz Z || V.contains v) = true)
    (hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) V.toFinset)))
    (tests : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, topStock E Q Z (L-1) t V p.1 p.2 = false) :
    ¬ Min Z0 (mz Z) (tz Z) k t V.toFinset := by
  classical
  intro hm
  let S := V.toFinset
  change Min Z0 (mz Z) (tz Z) k t S at hm
  have hl := hm.1
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h eq => by rw [eq, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    obtain ⟨w, hw, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 inside x (List.mem_toFinset.1 hx))
    exact ⟨w, hw, beq_iff_eq.1 he⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  obtain ⟨M,hMf,hchk⟩ := tests
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have veq : exactWireList E Q Z V = v := by
    apply List.filter_congr
    intro w _
    simp [S, List.contains_iff_mem, Bool.eq_iff_iff]
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p h
    simpa only [topStock, veq] using hchk p h
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq trial
  apply hm.2 q hq (trial.mono le_rfl ?_)
  rw [rIdx_WZ]
  rintro x ((hx | hx) | hx)
  · obtain ⟨w, hw, rfl⟩ := hx
    have h := List.all_eq_true.1 prim w (by simpa [rawL] using hw)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with ((h | h) | h)
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
    · exact Or.inl (List.mem_toFinset.2 h)
  · exact Or.inl hx
  · exact Or.inr hx
end Lower74Signed

namespace Lower74Signed.GridCertificate
open Lower74Assembly

def properWord (w : Nat) : Bool := segsX.all (segGood w 0) && segsY.all (segGood w NN)

def safeWord (g : Nat) : Nat :=
  let w := encodeTable g
  if properWord w then w else 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma safeWordOk (g : Nat) : properWord (safeWord g) = true := by
  change properWord (if properWord (encodeTable g) then encodeTable g else 0) = true
  split
  · assumption
  · decide +kernel

def inputsFor (s : Nat) : List Nat :=
  (List.range 10).map fun i => if s.testBit i then baseRawP.getD i 0 else 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def machine (g s : Nat) : Config where
  inputs := inputsFor s
  extraWord := safeWord g
  extraGood := safeWordOk g
  count := by simp [inputsFor]
  good := by
    have goodBase : baseRawP.all properWord = true := by decide +kernel
    apply List.all_eq_true.2
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hw
    split
    · apply List.all_eq_true.1 goodBase
      have small : i < baseRawP.length := by
        have h : baseRawP.length = 10 := rfl
        rw [h]
        exact List.mem_range.1 hi
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem small]
      exact List.getElem_mem small
    · decide +kernel

def E : List (Nat × Nat) := [(0,0)]
def wires (g s : Nat) : List Nat :=
  safeWord g :: (((List.range 10).filter (fun i => s.testBit i)).map (fun i => baseRawP.getD i 0))

def ready (g s : Nat) : Bool :=
  letI := machine g s
  let V := wires g s
  signedFits g s V && V.all (fun v => (rawL E).any (fun w => v == (w &&& mz 0))) &&
    rawP.all (fun w => let v := w &&& mz 0; v == 0 || v == mz 0 || V.contains v)

noncomputable def part (g s t : Nat) : Bool :=
  letI := machine g s
  topStock E [] 0 11 t (wires g s) FF 1

noncomputable def allParts (g s : Nat) : Bool :=
  (List.range (13 - (wires g s).toFinset.card)).all fun t => !(part g s t)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma caseFromParts (g s : Nat) (setup : ready g s = true)
    (tests : allParts g s = true) : liveBan 11 g s := by
  letI := machine g s
  simp only [ready, Bool.and_eq_true] at setup
  apply liveBanOfSigned 11 g s (wires g s) setup.1.1
  intro k hk t hm
  have size := hm.size.1
  have ht : t ∈ List.range (13 - (wires g s).toFinset.card) := List.mem_range.2 (by omega)
  have pass := List.all_eq_true.1 tests t ht
  have check : topStock E [] 0 11 t (wires g s) FF 1 = false := by
    simpa only [part,Bool.not_eq_true'] using pass
  exact (excludeExact (E := E) (Q := []) (Z := 0) (L := 12) (V := wires g s)
    (by simp [E,six]) (by decide +kernel) (by omega) (by decide) setup.1.2 setup.2
    (by simp) ⟨[(FF,1)],ffull,by simpa using check⟩) hm

end Lower74Signed.GridCertificate

namespace Lower74Signed.GridCertificate
open Lower74Assembly

def referencesValid (g s : Nat) (Q : List (Nat × Nat)) : Prop :=
  ∀ d ∈ Q, ∀ q < d.2,
    ¬ Sol Z0 (mz d.1) (tz 0 &&& mz d.1) q (C (mz d.1) (Im (mz d.1) (wires g s).toFinset))

noncomputable def constrainedPart (g s : Nat) (Q : List (Nat × Nat)) (t H ph : Nat) : Bool :=
  letI := machine g s
  topStock E Q 0 11 t (wires g s) H ph

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma caseFromReferences (g s : Nat) (Q : List (Nat × Nat)) (setup : ready g s = true)
    (legal : pOk 0 Q = true) (refs : referencesValid g s Q)
    (tests : ∀ t < 13 - (wires g s).toFinset.card, ∃ M : List (Nat × Nat),
      mFull M = true ∧ ∀ p ∈ M, constrainedPart g s Q t p.1 p.2 = false) : liveBan 11 g s := by
  letI := machine g s
  simp only [ready, Bool.and_eq_true] at setup
  apply liveBanOfSigned 11 g s (wires g s) setup.1.1
  intro k hk t hm
  have size := hm.size.1
  have pass := tests t (by omega)
  exact (excludeExact (E := E) (Q := Q) (Z := 0) (L := 12) (V := wires g s)
    (by simp [E,six]) legal (by omega) (by decide) setup.1.2 setup.2 refs pass) hm

end Lower74Signed.GridCertificate

namespace Lower74Assembly
open Table124074
open Lower74Cuts

theorem projectedNoSol (p : List (ℕ × ℕ)) {m T n g s b : ℕ} {V : List ℕ}
    (fit : fits p m T n (target5 &&& n) V (stock g s) = true)
    (bound : cutBound g s n b) :
    ∀ q < b, ¬ Lower74Signed.Sol Lower74Signed.Z0 m T q
      (Lower74Signed.C m (Lower74Signed.Im m V.toFinset)) :=
  fun q hq run => bound q hq (byMap fit run)

end Lower74Assembly

namespace Lower74Signed
variable [Config]
abbrev RectStep := ℕ × ℕ
def gateStripe (step slot : Nat) : Nat :=
  (List.range MM).foldl (fun bits i => if i % step == slot then bits ||| (2^i) else bits) 0
def decodeRow : ℕ → ℕ → List RectStep
  | 0, _ => []
  | n+1, value => ((value % 32768) / 32, value % 32) :: decodeRow n (value / 32768)
def runRows (base : List RectStep) : List (List RectStep) → List RectStep
  | [] => base
  | row :: more => runRows (row ++ base) more
noncomputable def rowsPass (base : List RectStep) : List (List RectStep) → Bool
  | [] => true
  | row :: more => (row.all (fun e => okE [] (pr base e.1) e)) && rowsPass (row ++ base) more
abbrev validRows (base : List RectStep) := ∀ e ∈ base, Imp [] e.1 e.2
lemma rowsSound {xs : List (List RectStep)} {base : List RectStep} (good : validRows base)
    (test : rowsPass base xs = true) : validRows (runRows base xs) := by
  induction xs generalizing base with
  | nil => exact good
  | cons row more ih =>
    change (_ && _) = true at test
    rw [Bool.and_eq_true] at test
    exact ih (apI (okAll test.1 good) good) test.2
lemma rowsEmpty {xs : List (List RectStep)} (test : rowsPass [] xs = true) : validRows (runRows [] xs) :=
  rowsSound (by simp [validRows]) test
lemma checkedCons {α : Type} {f : α → Bool} {a : α} {tail : List α} (h : f a = true)
    (more : tail.all f = true) : (a::tail).all f = true := by simp [h,more]
end Lower74Signed

namespace Table124074
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def candidate13 : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 16]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.and, [15, 21]⟩], 22⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper13 : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
    Represents (fun (i j : Fin 5) => (29080773 : Nat).testBit (5*i.val+j.val)) C := by
  refine ⟨candidate13,?_,?_,by decide +kernel,?_⟩
  · intro g hg
    simp only [candidate13,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin (candidate13.gates.length),
        ∀ i ∈ (NestedCover.gateAt candidate13 j.val).inputs, i < 10+j.val := by decide +kernel
    intro j hj
    exact h ⟨j,hj⟩
  · decide +kernel

end Table124074

namespace Lower74Cuts
open Table124074
open Lower74Signed

structure CutReceipt where
  g : ℕ
  s : ℕ
  n : ℕ
  b : ℕ
  deriving DecidableEq

def coords (code : ℕ) : List (ℕ × ℕ) :=
  (List.range 25).filterMap fun i =>
    let destination := (code >>> (5*i)) % 32
    if destination < 25 then some (i, 2^destination) else none

def goes (a b : CutReceipt) (code : ℕ) : Bool :=
  (a.b ≤ b.b) && fits (coords code) a.n (target5 &&& a.n) b.n (target5 &&& b.n)
    (stock a.g a.s) (stock b.g b.s)

lemma recover {a b : CutReceipt} {code : ℕ} (h : goes a b code = true)
    (lower : cutBound b.g b.s b.n b.b) : cutBound a.g a.s a.n a.b := by
  simp only [goes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact transport h.2 h.1 lower

def checkedFamily (xs : List (CutReceipt × ℕ)) : List CutReceipt :=
  xs.map Prod.fst

lemma recoverFamily {xs : List (CutReceipt × ℕ)} {rep : CutReceipt}
    (h : xs.all (fun e => goes e.1 rep e.2) = true)
    (lower : cutBound rep.g rep.s rep.n rep.b) :
    ∀ a ∈ checkedFamily xs, cutBound a.g a.s a.n a.b := by
  intro a ha
  obtain ⟨⟨a',p⟩,hp,rfl⟩ := List.mem_map.1 ha
  exact recover (List.all_eq_true.1 h (a',p) hp) lower
end Lower74Cuts

namespace PaidRows74
open Lower74Assembly Lower74Cuts
structure Family where
  cut : CutReceipt
  code : ℕ
  supports : List ℕ
def labels (row : Family) : List (ℕ × ℕ) := row.supports.map fun s => (row.cut.g,s)
def confirms (src : CutReceipt) (row : Family) : Bool :=
  goes row.cut src row.code && row.supports.all fun s => pays 11 row.cut.g s row.cut.s row.cut.n row.cut.b
def Bans (xs : List (ℕ × ℕ)) : Prop := ∀ p ∈ xs, liveBan 11 p.1 p.2
lemma appendBans {xs ys : List (ℕ × ℕ)} (left : Bans xs) (right : Bans ys) : Bans (xs ++ ys) :=
  fun p hp => (List.mem_append.1 hp).elim (left p) (right p)
lemma fromFamilies {src : CutReceipt} {rows : List Family}
    (lower : cutBound src.g src.s src.n src.b) (checked : rows.all (confirms src) = true) :
    Bans (rows.flatMap labels) := by
  intro p hp
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.1 hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 mem
  have pass := List.all_eq_true.1 checked r hr
  change (_ && _) = true at pass
  rw [Bool.and_eq_true] at pass
  exact liveBanOfPaid 11 r.cut.g s r.cut.s r.cut.n r.cut.b (List.all_eq_true.1 pass.2 s hs) (recover pass.1 lower)
end PaidRows74

namespace Lower74Signed
theorem receiptCons {α : Type} {f : α → Bool} {a : α} {tail : List α}
    (head : f a = true) (rest : tail.all f = true) : (a::tail).all f = true := by simp [head,rest]
end Lower74Signed
namespace Lower74Signed.CertificateSchedules
theorem completeSchedule [Config] {prior : List RectStep} (z b : Nat)
    (parts : List (List (Nat × Nat × Nat))) (previous : validRows prior)
    (cover : okP prior z b parts.flatten = true)
    (pass : parts.all (fun part => part.all (okS prior z (b-1))) = true) : Imp [] z b :=
  imp_run parts.flatten previous cover (by simpa only [List.all_flatten] using pass)
def Pattern0 : List (List (Nat × Nat × Nat)) := [[(0,FF,1), (3,FF,1), (4,FF,1)],
[(5,FF,1), (6,FF,1), (7,FF,1)],
[(8,FF,1), (9,FF,1), (10,FF,1)],
[(1,0,1), (1,gateStripe 8 0,0), (1,gateStripe 8 1,0)],
[(1,gateStripe 8 2,0), (1,gateStripe 8 3,0), (1,gateStripe 8 4,0)],
[(1,gateStripe 8 5,0), (1,gateStripe 8 6,0), (1,gateStripe 8 7,0)],
[(2,0,1), (2,gateStripe 8 0,0), (2,gateStripe 8 1,0)],
[(2,gateStripe 8 2,0), (2,gateStripe 8 3,0), (2,gateStripe 8 4,0)],
[(2,gateStripe 8 5,0), (2,gateStripe 8 6,0), (2,gateStripe 8 7,0)]]

def Pattern1 : List (List (Nat × Nat × Nat)) := [[(0,FF,1), (3,FF,1), (4,FF,1)],
[(5,FF,1), (6,FF,1), (7,FF,1)],
[(8,FF,1), (9,FF,1), (1,0,1)],
[(1,gateStripe 8 0,0), (1,gateStripe 8 1,0), (1,gateStripe 8 2,0)],
[(1,gateStripe 8 3,0), (1,gateStripe 8 4,0), (1,gateStripe 8 5,0)],
[(1,gateStripe 8 6,0), (1,gateStripe 8 7,0), (2,0,1)],
[(2,gateStripe 8 0,0), (2,gateStripe 8 1,0), (2,gateStripe 8 2,0)],
[(2,gateStripe 8 3,0), (2,gateStripe 8 4,0), (2,gateStripe 8 5,0)],
[(2,gateStripe 8 6,0), (2,gateStripe 8 7,0)]]

def Pattern2 : List (List (Nat × Nat × Nat)) := [[(0,FF,1), (3,FF,1), (4,FF,1)],
[(5,FF,1), (6,FF,1), (7,FF,1)],
[(8,FF,1), (1,0,1), (1,gateStripe 8 0,0)],
[(1,gateStripe 8 1,0), (1,gateStripe 8 2,0), (1,gateStripe 8 3,0)],
[(1,gateStripe 8 4,0), (1,gateStripe 8 5,0), (1,gateStripe 8 6,0)],
[(1,gateStripe 8 7,0), (2,0,1), (2,gateStripe 8 0,0)],
[(2,gateStripe 8 1,0), (2,gateStripe 8 2,0), (2,gateStripe 8 3,0)],
[(2,gateStripe 8 4,0), (2,gateStripe 8 5,0), (2,gateStripe 8 6,0)],
[(2,gateStripe 8 7,0)]]

def Pattern3 : List (List (Nat × Nat × Nat)) := [[(0,FF,1), (3,FF,1), (4,FF,1)],
[(5,FF,1), (6,FF,1), (7,FF,1)],
[(1,0,1), (1,gateStripe 8 0,0), (1,gateStripe 8 1,0)],
[(1,gateStripe 8 2,0), (1,gateStripe 8 3,0), (1,gateStripe 8 4,0)],
[(1,gateStripe 8 5,0), (1,gateStripe 8 6,0), (1,gateStripe 8 7,0)],
[(2,0,1), (2,gateStripe 8 0,0), (2,gateStripe 8 1,0)],
[(2,gateStripe 8 2,0), (2,gateStripe 8 3,0), (2,gateStripe 8 4,0)],
[(2,gateStripe 8 5,0), (2,gateStripe 8 6,0), (2,gateStripe 8 7,0)]]
end Lower74Signed.CertificateSchedules

namespace Lower74Signed
def inputFrom (table : Nat) : Nat :=
  let a := baseRawP.getD (table % 16) 0
  let b := baseRawP.getD ((table / 16) % 16) 0
  match table / 256 with
  | 0 => if table = 0 then 0 else baseRawP.getD (table-1) 0
  | 1 => a &&& b
  | 2 => a ||| b
  | _ => a ^^^ (2^(NN+NN)-1)
def configValues (encoded : Nat) : List Nat :=
  (List.range 10).map (fun j => inputFrom ((encoded >>> (10*j)) % 1024))
def decodedConfig (encoded : Nat)
    (valid : (configValues encoded).all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true) : Config where
  inputs := configValues encoded
  extraWord := 0
  extraGood := by decide +kernel
  count := by simp [configValues]
  good := valid
end Lower74Signed
namespace Lower74Signed
open Lower74Cuts Table124074
structure RectangleRun where
  configuration : Config
  prior : List RectStep
  verified : @validRows configuration prior

def RectangleRun.read (code : Nat) (stages : List (List RectStep))
    (legal : (configValues code).all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true)
    (checks : @rowsPass (decodedConfig code legal) [] stages = true) : RectangleRun :=
  ⟨decodedConfig code legal,runRows [] stages,@rowsEmpty (decodedConfig code legal) stages checks⟩

theorem RectangleRun.close (r : RectangleRun) {g s n b : Nat} (z : Nat)
    (fit : fits (bitsToPairs z) n (target5 &&& n) (mz z) (tz z) (stock g s) (@rawP r.configuration) = true)
    (checked : @Imp r.configuration [] z b) : cutBound g s n b :=
  @fromChecker r.configuration g s n z b fit checked

theorem RectangleRun.scheduledCut (r : RectangleRun) {g s n b : Nat} (z : Nat)
    (parts : List (List (Nat × Nat × Nat)))
    (fit : fits (bitsToPairs z) n (target5 &&& n) (mz z) (tz z) (stock g s) (@rawP r.configuration) = true)
    (cover : (letI := r.configuration; okP r.prior z b parts.flatten) = true)
    (pass : (letI := r.configuration; parts.all (fun part => part.all (okS r.prior z (b-1)))) = true) :
    cutBound g s n b :=
  r.close z fit (@CertificateSchedules.completeSchedule r.configuration r.prior z b parts r.verified cover pass)
theorem rowSlice {α : Type} {xs : List α} {f : α → Bool} (n : Nat)
    (first : (xs.take n).all f = true) (rest : (xs.drop n).all f = true) : xs.all f = true := by
  have both : (xs.take n ++ xs.drop n).all f = true := by simp only [List.all_append, first, rest, Bool.and_self]
  rwa [List.take_append_drop] at both

theorem rowStage [Config] {base row : List RectStep} {more : List (List RectStep)}
    (head : row.all (fun e => okE [] (pr base e.1) e) = true)
    (rest : rowsPass (row ++ base) more = true) : rowsPass base (row :: more) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true_iff.2 ⟨head,rest⟩
end Lower74Signed

open Lower74Signed.CertificateSchedules (Pattern0 Pattern1 Pattern2 Pattern3)
open Lower74Cuts (cutBound)
namespace Lower74Signed
def rect3 : RectangleRun := RectangleRun.read 0x280902007019740100300801 [decodeRow 8 0xe609ca129c1b3833c86788cd321664,
decodeRow 28 0xe409680eb01d304a50b490e911ba036c06cc1594232436446780cd821a8434886894b8216842c8a58909c1934326464b0c9519264,
decodeRow 8 0xa40cc818d031606260c4a189231226,
decodeRow 1 0x1209]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle3 : cutBound 4194304 1023 913275 9 := by
  apply rect3.close 144 (by decide +kernel)
  exact rect3.verified (144,9) (by decide +kernel)

def rect13 : RectangleRun := RectangleRun.read 0x2809020070180501003c0801 [decodeRow 19 0x195132624d44998931922e244e45a88b31163225c44ac8790ce3216641cc837106b20ce4,
decodeRow 28 0xc889510e622c6438a8b131a2323443588a990d2a324c548c87110b229543298651907220d46198c31983a186c30cc817102b204e4,
decodeRow 8 0x888e911ca228c470c8c15182630466,
decodeRow 1 0x449]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle13 : cutBound 33522687 1023 32471070 9 := by
  apply rect13.close 34 (by decide +kernel)
  exact rect13.verified (34,9) (by decide +kernel)

def rect29 : RectangleRun := RectangleRun.read 0x280902007018050100300b00 [decodeRow 24 0xd249a2930d24d24994931924d248e48b4913916922ca458c8a6914b225a44ac8788ce321a641cc836906b20ce4,
decodeRow 59 0x1a09309260a4b047488e851cc259447249645348648a49129623242a3834b0391c11b2236246b095511a926514aa191292a4a448c88c8d0d2a16438486894c9198a330c85890a9194a328c84c8c95192641c4834986530c6616462a8c53209a412c8239039186a30cc816942b204e4,
decodeRow 36 0xc0494092413c42584490496053c0646048a09d212a224424e82950321825284a489889210a420c8309c5130926114c21983128527094e119819202a404c806940b200e4,
decodeRow 9 0x4027404e40984148428044e049c0538066,
decodeRow 1 0x2a]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle29 : cutBound 33554400 1023 33554400 10 := by
  apply rect29.close 1 (by decide +kernel)
  exact rect29.verified (1,10) (by decide +kernel)

def rect30 : RectangleRun := RectangleRun.read 0x280902007018050129000801 [decodeRow 29 0x7284e309a6134526584c9898e130e261a4a70736126624ca49389269247245c48b4913916c1acc35948a70d4d225c34b48370c6d20ce4,
decodeRow 66 0x38426884c9098a130c360c4c149620ea41d285a309430e851cc849507261a462c8a68d07161a26344a587090b0e151c1c5834b0391c41b4836508c6116422a83530ca311452a6834b0c9311252238443888694d4218c331465a10a6194a327064b0c9518d84198c32985618aa31388269047206c30d4617102d284e4,
decodeRow 36 0xc10d421a4434486850b061e063c0a7610aa21d243a285430e83150529885290a4a188c210c4214832185428986118e22983428586098c129c1c202c4054807140d280e4,
decodeRow 9 0x40894110421c4440488050e062006380a7,
decodeRow 1 0x8a]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle30 : cutBound 17318431 1023 33522687 10 := by
  apply rect30.close 4 (by decide +kernel)
  exact rect30.verified (4,10) (by decide +kernel)

def rect102 : RectangleRun := RectangleRun.read 0x280002007018050100300980 [decodeRow 34 0x3942f185d309a2932c2e4c5c70b87170d253849b0933126524b8393872692472c5c48b4b1395d41b9836708b611662aca45706a7154d225c44b4837106d20ce5,
decodeRow 69 0x7086d109921b1436186c18d8292c41d483a50b4616861d0a399092a0e4c348c5914d1a0e2c344c6894b0e16161c2a3838b069607338846906ca158c2ac855508a61946328a54d069619262a4a4470a87150d29a843306630cc5196842986528c9c212c32546438c6c20cc6194c2e0c5618aa3138a269047306c30d4617102d284e6,
decodeRow 36 0xc10f421a4434487850d0622063c0a7610ca21d243a286430e83190529885290a4a1c8c290c4214832185428986118e229c3428586098e129c1c282c4054807140d280e7,
decodeRow 9 0x40894110422044404890510062006400a8]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle102 : cutBound 8 766 33522687 11 := by
  apply rect102.scheduledCut 4 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect103 : RectangleRun := RectangleRun.read 0x280902007000050115200801 [decodeRow 2 0x39c21e64,
decodeRow 26 0x3982f285b607690ed11d703ac87588e9c2d343a5874a8dd41b643670acd0d9619f033c8a7894dc19b4335866994b919665,
decodeRow 27 0x1c816d025604a60d4a1a922d2247406d80d983328664887818d821a84348c6898b8216842c8c58989c3134426464b109519265,
decodeRow 8 0xa410c81cd039607260e4a1c9241227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle103 : cutBound 1024 987 913275 10 := by
  apply rect103.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect104 : RectangleRun := RectangleRun.read 0x280900007018059d00300801 [decodeRow 29 0x7304e309a60f491e583ca878e130e1e1a39b07350e691c9c39347170e2d1b3835b06b50d691a9c35346a58d2e1a5a34ac6370c6d18d63,
decodeRow 67 0x1c4134826504c609861b0a26124b207540e98251849a092c0e4c3494492491c0e2c345448a490e120e241a482c6e40da81b3056308c50d891ad035606a6194a229264e0696192a3252447088d0d191a1c443488590d82194332465c10aa1952327064d0c9918d841a8c34985a18b23138826904b207430e4617102d20564,
decodeRow 36 0xc20f4416483c507860b061e0a2c125620ca4192832305430e851d09399052a0a4c188c21144224834185828987128e249c38285870a8e149c1c20344064807140d28165,
decodeRow 9 0x41084212441c4840508060e06200a40128]
  (by decide +kernel) (by decide +kernel)
def refinedSchedule104 : List (List (Nat × Nat × Nat)) :=
  (Pattern0.flatten.flatMap fun p =>
    if p == (1,gateStripe 8 6,0) then
      (List.range 8).map fun i => (1,gateStripe 64 (6+8*i),0)
    else [p]).map fun p => [p]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle104 : cutBound 32641156 895 32538623 11 := by
  apply rect104.scheduledCut 8 refinedSchedule104 (by decide +kernel) (by decide +kernel)
  iterate 34 (apply receiptCons (by decide +kernel))
  rfl
end Lower74Signed

namespace Lower74Signed.CompactRect109
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def cfg : Config where
  inputs := [0, (baseRawP.getD 1 0), (baseRawP.getD 2 0), (baseRawP.getD 3 0), (baseRawP.getD 4 0), (baseRawP.getD 5 0), 0, (baseRawP.getD 7 0), ((baseRawP.getD 8 0) ||| ((baseRawP.getD 0 0) &&& (baseRawP.getD 6 0))), (baseRawP.getD 9 0)]
  extraWord := 0
  extraGood := by decide +kernel
  count := rfl
  good := by decide +kernel
local instance : Config := cfg
def stages : List (List RectStep) := [decodeRow 155 0x1c80f881f083d209a2134126503c907910f181e283c30b850f09260c3c149680ec825883b047540ea21d423a6094a0e9125184a2474292682cc84988b30965824a839447261a4a34925918b229a43245858a8b1492262c4a588c90e0e191c2a3838b06960723a037206e211c11b6036a06d211a2234236608ca15921b224630ac50d89230a35a08b215622ac255606aa11511a986528aa49946328a550c89a0d321a5864a8c9495262a4a448c88e11191a2a3438a86950b21e0338887090d821a8434886894cc199433246630cc5198642e085a10b2296252b06550ca9214c3294851909c2134326484b0c9521264234839107120d841a8c34986630ca618cc2e0c5a18b2315862a8c53209c51348259047207430e461b0c35186640b8816942b204e4,
decodeRow 118 0x3801e804c807880f082e085c0878092c025403a40944168425043a04b30165024907910d211a413c506890b111a212c304850708920c3c146824b0316053c0647008d011902b105610cc111812ac055408a419443a846504e980d2832487488e90951822285448688910c3a146424e8319052a06438086818c829885308a6094b029505290a5118a131306250c491491391852288449486210a520c838106830c861890309c5828a85148a28984c30947124c231c45308660e081a1032286250b0c151829384c6094e11981c2034406480b101520264038a06980b200e4,
decodeRow 45 0x6005a00b201e20342048211021e0234027600ca01d203a20542108221023a027300e50189039107210e41188140c08140e24204440849105218142840488089210a01830286048a089c0c401470250031c0540066,
decodeRow 10 0x2004200920102028204820702140228024802a]
def previous : List RectStep := runRows [] stages
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma earlier : validRows previous := rowsEmpty (by
    apply rowStage
    · iterate 9 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    apply rowStage
    · iterate 7 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    apply rowStage
    · iterate 2 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    apply rowStage
    · iterate 0 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    rfl)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma checked : Imp [] 0 11 := by
  apply CertificateSchedules.completeSchedule 0 11 Pattern0 earlier (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem literal : cutBound 2 958 33554429 11 := by
  let p : List (ℕ × ℕ) := (List.range 25).map fun i =>
    (if i = 1 then 3 else i,
     ((baseRawP.getD (i/5) 0) &&& (baseRawP.getD (5+i % 5) 0)) &&& mz 0)
  have fit : Lower74Cuts.fits p 33554429 (Table124074.target5 &&& 33554429)
      (mz 0) (tz 0) (Lower74Cuts.stock 2 958) rawP = true := by decide +kernel
  intro q hq run
  apply checked q hq
  have mapped := Lower74Cuts.byMap fit run
  apply mapped.mono le_rfl
  rintro x (⟨v,hv,rfl⟩ | hc)
  · exact Or.inl ⟨v,by simpa [rawL] using List.mem_toFinset.1 hv,rfl⟩
  · exact Or.inr hc
end Lower74Signed.CompactRect109

namespace Lower74Signed
def rect110 : RectangleRun := RectangleRun.read 0x280900007018050127500801 [decodeRow 2 0x34d24da3,
decodeRow 21 0x7284e309a617452e584c9898e130e261a5a70736126624ca497072a8e4e249a591c917122d244e4,
decodeRow 26 0x38426885c9098a130c360c5c14d620ea41d285a309430e851cc849507261e462c8a78d07161a26344a5870b07160d340e5,
decodeRow 7 0x1821e8434887890d0622063c0a8]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle110 : cutBound 5412005 895 16220655 10 := by
  apply rect110.scheduledCut 516 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect111 : RectangleRun := RectangleRun.read 0x280900007018050000300a32 [decodeRow 3 0x133916b21e64,
decodeRow 9 0x4c6589cab1912b29c652cca39946b28ce5,
decodeRow 7 0x11199232946618d019942b304e6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle111 : cutBound 1047552 887 32471040 9 := by
  apply rect111.scheduledCut 35 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect113 : RectangleRun := RectangleRun.read 0x2809000070180501003c1001 [decodeRow 5 0x65c49b8933916e22d64,
decodeRow 25 0x6544c98935126624c648e871b0e2e2c4e55a88b31163227434d8697152b29e4338c859907a18ec31cc837146b28ce5,
decodeRow 25 0x6444a88731163224545898f1195a21ac454c88951d262a4652c8a51907228d47198e31983a206c40cc817182b304e6,
decodeRow 7 0x1111d2238c490c8e15202640467]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle113 : cutBound 1048575 895 32471070 10 := by
  apply rect113.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect114 : RectangleRun := RectangleRun.read 0x902007018050121000801 [decodeRow 1 0x1e64,
decodeRow 24 0xe609ca12d81da43b4475c0eb21d623a706e88db21b3836686cc8cf229e2536866c8cd619a652e865c8cb519665,
decodeRow 28 0xe4096812b025305a50b49129123a036c06cc15942324464487814d829a84348c6898b8296842c8c58989c1934426484b0c9519266,
decodeRow 8 0xa40ec818d039607260e4a189239227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle114 : cutBound 1023 507 913275 10 := by
  apply rect114.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect115 : RectangleRun := RectangleRun.read 0x2809020000180501003c1801 [decodeRow 1 0x7384,
decodeRow 19 0x1cc17942f223ae07590e9c252c3a546da0db21b3846686cc8cf219e2334c85c8cb519664,
decodeRow 28 0xe40d680eb01d305a50b49129123a036c06cc15942b2446448780cd821a8434886894b8216842c8a58949c2134326484b0c9521264,
decodeRow 8 0xa40cc818d039606260e4a1c9231227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle115 : cutBound 31389629 957 913275 10 := by
  apply rect115.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect116 : RectangleRun := RectangleRun.read 0x280002007018000128700801 [decodeRow 4 0xd34997126e24da4,
decodeRow 14 0x38c26985cb0b8e130e2e1a5b307560e9c1cd85938b26922e245a5,
decodeRow 6 0x30c35185930d161a0e2c1a5]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle116 : cutBound 12988812 751 15729135 9 := by
  apply rect116.scheduledCut 524 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect117 : RectangleRun := RectangleRun.read 0x280902000018050000300a20 [decodeRow 41 0x6924d1498692d11d8a3a8c7468e6924ca498cb2a8e4d248e58b491395d11b6236646ca8d8d1ae235a48b29163229a452c896912b21e2539467194d3297232d465994ad18ea31cca36906b20ce5,
decodeRow 68 0xd04984930525824a8474892891d0a4a0c730965124925914d219a29244a588cd0c8e151c1a581cae08da11b2256248c28d612aa24524ca29543226234a4a92912322323454686950b21c26344c648cc5198662c4c5490a52146626484a9093291a41c4c34986530c6616462a8c53289a412c8239439186a30cca16942b204e5,
decodeRow 36 0xc0494096413c42684490496053c066604aa09d212a225424e82950321827284e48a089290a520cc309c5138926114e219c3130527094e11a019202a404ca06980b200e5,
decodeRow 9 0x4028404e40a44148429045004a00540068]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle117 : cutBound 31775 951 33554400 11 := by
  apply rect117.scheduledCut 1 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect118 : RectangleRun := RectangleRun.read 0x280902007000050115200801 [decodeRow 1 0x69a4,
decodeRow 23 0x1a617452d983b14736126624ca497072a8e4e249a491c8e60d6c22cc45948ae0d4e229a4338637106d20ce4,
decodeRow 26 0x3442d88399092a0e4c348c5914ce20d642aa84530ca3114529a8433086310c518d84198c32985c20ac3154627144d208e4,
decodeRow 8 0x910ea21cc428c86150a261c46388a6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle118 : cutBound 1024 991 31359933 9 := by
  apply rect118.scheduledCut 68 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect119 : RectangleRun := RectangleRun.read 0x902007018050000300a20 [decodeRow 2 0x26722da4,
decodeRow 10 0x265245a489cab295351a5a539463a8c6d20ce5,
decodeRow 7 0x1129525314a4194e1a902d284e5]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle119 : cutBound 31775 503 32441280 8 := by
  apply rect119.scheduledCut 37 Pattern3 (by decide +kernel) (by decide +kernel)
  iterate 8 (apply receiptCons (by decide +kernel))
  rfl

def rect120 : RectangleRun := RectangleRun.read 0x2007018050100300287 [decodeRow 5 0x4da499c8b6916b21e64,
decodeRow 14 0x2692cca498cab491652ac653c48728ce328ea31cca36906b20ce5,
decodeRow 7 0x130956129c251c4a34986538c67]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle120 : cutBound 12988812 253 30307200 9 := by
  apply rect120.scheduledCut 97 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect121 : RectangleRun := RectangleRun.read 0x280900007018050000300a87 [decodeRow 4 0x9b4933916d19e64,
decodeRow 16 0x9a4b3292632ae235a48b2916321e25394671947918ea31cc836946b20ce5,
decodeRow 7 0x130956129c261c4c349c6538c67]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle121 : cutBound 12988812 887 30307200 9 := by
  apply rect121.scheduledCut 97 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect122 : RectangleRun := RectangleRun.read 0x280902000018050100384001 [decodeRow 2 0x39c265c4,
decodeRow 15 0x1c6174c26584c70b87170d23583670ac68d6c1a9c453489e0d2e225a4,
decodeRow 7 0x1861d8c329864b0c8e190e2a1a5]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle122 : cutBound 1023 957 24118007 9 := by
  apply rect122.scheduledCut 268 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect123 : RectangleRun := RectangleRun.read 0x902007018050100388001 [decodeRow 39 0x1ca178c2e985d14b96132626385c3898696ac1d3849b09331265249c4934923923c1c5c48b4b1391b41b5836708b611662aca5538aa6913c1a5c44b4a730ce518ec31d4637106d20ce4,
decodeRow 70 0x38436886c9098a1b0c360c4c14d620ea41d285a30b430e851cc849507261a462c8a68d07161a26344a5870b0b0e151c1c5834b0391c41b484650ac615642aa83530ca319452a6844b0c93152532385438a8694e419a843188628cb421583298652909c212c325463a0c6c20cc6194c2b1055189c5134823903c186c30d4817102d284e4,
decodeRow 36 0xc10f421a443c486850d061e063c0a7610ca21d243a286431083190531885290a4a188c290c4214832185428986118e22983428586098c129c1c282c4054807140d280e4,
decodeRow 9 0x40894112421c4440489050e062006380a7]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle123 : cutBound 31775 509 33522687 11 := by
  apply rect123.scheduledCut 4 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect124 : RectangleRun := RectangleRun.read 0x280002007018050122000801 [decodeRow 29 0x7284e309a6134526584c9898e130e261a4a70736126624ca4938b2692472c5c48b4b13956c22cc45948a7114d225c44b4837106d20ce5,
decodeRow 67 0x1c2134426484c509861b06260a4b107520e942d184a187428e6424a83930d231645346838b0d131a252c38485870a8e0e2c1a581cce20da41b2846308b215541a9865188a295341a586498a92911c221c5434a6a10c6198a32d08530ca51938325864a8c8718d84198c32985618aa3138a269047306c30d4617102d284e6,
decodeRow 36 0xc10d421a4434486850d0622063c0a7610aa21d243a285430e83150529885290a4a1c8c210c4214832185428986118e229c3428586098e129c1c202c4054807140d280e7,
decodeRow 9 0x40894110422044404880510062006400a8]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle124 : cutBound 31775 767 33522687 11 := by
  apply rect124.scheduledCut 4 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect125 : RectangleRun := RectangleRun.read 0x280902000000059480300801 [decodeRow 2 0x39c265c4,
decodeRow 27 0x1cc138c2e984d24996172a2e385c38b8691c91b5836a86ce15991b1a35b08b5116922b235388a6914b227834e8697112d22564,
decodeRow 28 0xe20ba413282e305c30d851709239036a06cc158c331436248b411581a986528aa499381a5864a8c94951c32343464687150d2a164,
decodeRow 8 0xc20ec419483a507460c861d0a3a127]
  (by decide +kernel) (by decide +kernel)
def bankIncludedAt (donor receiver : Config) (z : ℕ) : Bool :=
  receiver.inputs.all fun w =>
    let y := w &&& mz z
    (y == 0) || (y == mz z) || donor.inputs.any (fun d => y == (d &&& mz z))

lemma impOfIncluded (donor receiver : Config) {z b a : ℕ}
    (included : bankIncludedAt donor receiver z = true) (weaker : a ≤ b)
    (bound : @Imp donor [] z b) : @Imp receiver [] z a := by
  intro q hq run
  apply bound q (lt_of_lt_of_le hq weaker)
  apply run.mono le_rfl
  rintro x (⟨w,hw,rfl⟩ | constant)
  · have member : w ∈ receiver.inputs := by simpa [rawL,rawP] using hw
    have matchWire := List.all_eq_true.1 included w member
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at matchWire
    rcases matchWire with (zero | full) | ⟨d,hd,same⟩
    · exact Or.inr (by simp [zero])
    · exact Or.inr (by simp [full])
    · exact Or.inl ⟨d,by simpa [rawL,rawP] using hd,same⟩
  · exact Or.inr constant

def RectangleRun.finishWith (r : RectangleRun) (row : List RectStep) {z b : Nat}
    (paid : @Imp r.configuration [] z b)
    (checks : row.all (fun e => e == (z,b) || @okE r.configuration [] (pr r.prior e.1) e) = true) : RectangleRun := by
  letI : Config := r.configuration
  refine ⟨r.configuration,row ++ r.prior,apI ?_ r.verified⟩
  intro e he
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 checks e he) with same | fresh
  · have eq : e = (z,b) := by simpa using same
    subst e
    exact paid
  · exact imp_okE (Or.inl rfl) fresh (fun t ht => r.verified t (List.mem_of_mem_filter ht))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem finalGeometry125 : @Imp rect125.configuration [] 264 10 := by
  apply @CertificateSchedules.completeSchedule rect125.configuration rect125.prior 264 10 Pattern1 rect125.verified (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle125 : cutBound 1113121 927 24141559 10 :=
  rect125.close 264 (by decide +kernel) finalGeometry125

def rect126 : RectangleRun := RectangleRun.read 0x900007018050100300a75 [decodeRow 4 0xd349368d6d22d64,
decodeRow 10 0x3492cd24964726956922b23534ca5946d20d65,
decodeRow 6 0x249329271a4c2c944d30966]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle126 : cutBound 5412005 383 30439328 9 := by
  apply rect126.scheduledCut 73 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect127 : RectangleRun := RectangleRun.read 0x280002007018050100088001 [decodeRow 2 0x26721e64,
decodeRow 15 0x1390e6a24cc498cab50d6622c643c8a750ce328f431cca37106b20ce5,
decodeRow 6 0x26231c461c8c35186630c66]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle127 : cutBound 31775 763 30306332 9 := by
  apply rect127.scheduledCut 98 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect128 : RectangleRun := RectangleRun.read 0x28090200001800c100300801 [decodeRow 6 0x39c269a4cb88b7116d22d64,
decodeRow 28 0xe60bc6174c26924cb0995131c2e1c5c34ae60dc91b5836a86ce159a1b3236346b6116a22d24538aa6914b2a7834e8697112d2a565,
decodeRow 28 0xe20ba4132826306c30f8517092b9036a06cc198c331446248b411581a986528aa499381a5864a8c94951c32344464687150d32165,
decodeRow 8 0xc210c41d4832506460e86210a3a127]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle128 : cutBound 1048575 943 24141559 10 := by
  apply rect128.scheduledCut 264 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect130 : RectangleRun := RectangleRun.read 0x280902000018050100300a10 [decodeRow 1 0x7384,
decodeRow 25 0x7305e50b6c0eb81d683ac874e16991d2c3a546ea0db81b6836c86ce159a1b3236546790cf119a642f065c8cb519664,
decodeRow 28 0xe40d680eb025306a50d49129123a036c08cc1994332446448780cd821a8434886894b8296852c8a58949c3134326484b0c9521264,
decodeRow 8 0xa40ec81cd031607260e4a1c9231227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle130 : cutBound 1023 958 913275 10 := by
  apply rect130.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect131 : RectangleRun := RectangleRun.read 0x280902007018050000384001 [decodeRow 2 0x39c21e64,
decodeRow 22 0x3982f285b507688eb81d643a7094b0e951ba837486e88db41b6436c46ce10f229e2535866994b519665,
decodeRow 28 0xe40b6812b01d305a50d49129123a056c08cc15943324464487814d821a84348c6898b8216842c8c58989c2134326464b0c9519265,
decodeRow 8 0xa40ec820d041607260c4a1c9239227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle131 : cutBound 1023 1013 913275 10 := by
  apply rect131.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect133 : RectangleRun := RectangleRun.read 0x280902000018058c80300801 [decodeRow 2 0x39c21e64,
decodeRow 24 0xe60bca16b81d643a70b4c8e961d2a37486e88db41b6436c46ce159a1b32365467914f129a652f065c8cb519665,
decodeRow 28 0xe40b680eb01d306a50d49129123a046c08cc199433244644a7814d821a84348c6898b8216842c8c58989c3134326484b0c9521265,
decodeRow 8 0xa40ec820d039607260e4a1c9239228]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle133 : cutBound 1047552 951 913275 10 := by
  apply rect133.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect134 : RectangleRun := RectangleRun.read 0x280902000018050100300a32 [decodeRow 1 0x7384,
decodeRow 25 0x7305e50b6c0eb81d683ac874e16991d2c3a546ea0db81b6836c86ce159a1b3236546790cf119a642f065c8cb519664,
decodeRow 28 0xe40b680eb025306a50d49129123a036c08cc1994332446448780cd821a8434886894b8296852c8a58949c3134326484b0c9521264,
decodeRow 8 0xa40ec81cd031607260e4a1c9231227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle134 : cutBound 1047552 958 913275 10 := by
  apply rect134.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect135 : RectangleRun := RectangleRun.read 0x280902000003060100300801 [decodeRow 1 0x7384,
decodeRow 27 0x1cc17942db03b4475c0eb21d385a6874b0e951ba837446da0db21b3856686cc8d9619e433c466e0cda19ac334c85c8cb519664,
decodeRow 28 0xe40b680eb01d306a50d49129123a036c06cc1994332446448780cd821a84348a6894b8216842c8a58949c3134526464b149519264,
decodeRow 8 0xa40ec81cd031606260e4a1c9239226]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle135 : cutBound 31389629 927 913275 10 := by
  apply rect135.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect136 : RectangleRun := RectangleRun.read 0x902000018050130600801 [decodeRow 2 0x39c21e64,
decodeRow 29 0x7305e50b6c0ed21da23ae07590eb11d384a5874a8dd11b6836c86ce119a1b32464c67c0cf229e2536866c8cd619a652e885c90b519666,
decodeRow 28 0xe40b6812b025305a50b49129123a036c06cc15942b244644a7818d829a84348c6898b8296842c8e589c9c21345264a4b0c9519267,
decodeRow 8 0xa40ec818d03960826104a189241228]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle136 : cutBound 31389629 443 913275 10 := by
  apply rect136.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect137 : RectangleRun := RectangleRun.read 0x20070180501003c2401 [decodeRow 5 0x4dc499c8b7116b21e64,
decodeRow 23 0x195132624d45998931962e244e55a88b315632a5c44ac87910e619c652d865994a718ec31cca37106b20ce5,
decodeRow 26 0x32225443988b190e2a2c4c688ccd10d622a6434a8c93152329c452c8a5310a330e451a8c331863386c40ccc17102b204e6,
decodeRow 8 0x888e911ca230c480c8c15182640468]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle137 : cutBound 16236015 255 32471070 10 := by
  apply rect137.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect139 : RectangleRun := RectangleRun.read 0x90200701805c240300801 [decodeRow 34 0x39827284e309a61349268a4cb0995132626384c3898691d423a437448da11b2236236706ba0d721ae235b08b5116922cc5594ab1954e229a452c897112d22564,
decodeRow 66 0x39027104e109a4134426824ca0992132226304c509861b0a26124c1898291d02b9037108e10dc1236056a06d211a223423660aca15922b2256308c50d891ae045a08b2196232c265606aa15521aa25530ca51149328c5514aa195381a6854c8a988d2c325464a489315252a46547088d0d191a2c3454687150d2a164,
decodeRow 35 0x1c0134026404c20d821b0226024700ad0159043106610ac115812ac07540ca419443a846504e98192832487488e9099182a286448c88990c3a146424c83190532065,
decodeRow 8 0x6010a0212042209421082250242028]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle139 : cutBound 16236015 503 24895223 11 := by
  apply rect139.scheduledCut 256 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect140 : RectangleRun := RectangleRun.read 0x2809000000180501003a1c01 [decodeRow 4 0xcb8937126722dc3,
decodeRow 29 0x6545c98b590ea61cd45998931963a1c6c38b8d158e272b6436a86b5116622c644e8697112b21e4338c859907a18ec31cc837146b20ce5,
decodeRow 26 0x3222cc458c89151e263c4666886b1153222546498a9190e221645298651907220d47198e31983a286c30cc817182b284e5,
decodeRow 7 0x111212238c480c8c15202638468]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle140 : cutBound 12988812 831 32471070 10 := by
  apply rect140.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect141 : RectangleRun := RectangleRun.read 0x200701800a1c0300801 [decodeRow 6 0x32e24dc49b48b7116d22d64,
decodeRow 23 0x196172a2d5839b0b3516692c5c48b4ad611aa235235b0ab515692a5c44b4a9594ea21d242ac637106d20d64,
decodeRow 23 0x1941aa81cd068e07161a2a2c5266a0ab4192c3a5474a4c7414b8215842a8a54946c28d471a4e17102d28565,
decodeRow 7 0x1141d28415071a10161c2a40528]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle141 : cutBound 12988812 239 31488990 10 := by
  apply rect141.scheduledCut 40 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect142 : RectangleRun := RectangleRun.read 0x280902007000000100300a75 [decodeRow 5 0x69a49b4933916d22d64,
decodeRow 24 0xd24ba297431d8a39a4b3296632c9a491c8e48d692aca558caa6914b21e233a46728ce321a641cc836906b28ce5,
decodeRow 26 0x34134c2694472496453c865584ca88d493a8a550ca7094d129923314661907120d27194e31985918aa314c826904b288e5,
decodeRow 7 0x120a14140c29144c249c4538868]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle142 : cutBound 5412005 975 31389600 10 := by
  apply rect142.scheduledCut 65 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect143 : RectangleRun := RectangleRun.read 0x280902000000059d40300801 [decodeRow 3 0x1ce134d265c4,
decodeRow 27 0x1cc178c2e985d24b96172a2e385c64787130d2b5836a86ce159a1b3236346b6116a22d245388a6914b227834e8697112d22564,
decodeRow 28 0xe20ba417282e306c30f851709339036a06cc198c331446248b411581a9865288a499381a5864a8c94951c32343464887110d32164,
decodeRow 8 0xc210c41d483a507460e86250a3a128]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle143 : cutBound 5412005 927 24141559 10 := by
  apply rect143.scheduledCut 264 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect149 : RectangleRun := RectangleRun.read 0x28090000701805000039c001 [decodeRow 2 0x26721e64,
decodeRow 29 0x6543c987590ea61cd4399893196361c5c489cad90d721ad445986b1913a1a6c34b889590f229cc338ca59947a18ec31cca37106b20ce5,
decodeRow 28 0xc8875112622c6448a89131a2333443588899152a324c448c87118b231543298651987230d46198c31983a206c40cca17142b204e5,
decodeRow 8 0x888e9118a238c480c90151c2638467]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle149 : cutBound 4329631 887 32471070 10 := by
  apply rect149.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect150 : RectangleRun := RectangleRun.read 0x902007018050125000801 [decodeRow 1 0x1e64,
decodeRow 24 0xe6076c0ed21da23ae07590eb11d3837446d90d9c1b34366467c0cf229e2536866c8cd619a652e865c8cb519665,
decodeRow 28 0xe4076812b025305a50949129123a036c06cc15942324464487818d829a84348c6898b8296842c8c58989c1934426484b0c9519266,
decodeRow 8 0xa40ec818d039607260e4a189239227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle150 : cutBound 1082431 507 913275 10 := by
  apply rect150.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect151 : RectangleRun := RectangleRun.read 0x280900007000050100000a52 [decodeRow 5 0x69a49b4933916d22d64,
decodeRow 27 0x1a493452cd2599493196591caa3934b2395d11b9235a48b295632ab235546a6954b21e2338c869907918ea31cc836946b28ce5,
decodeRow 23 0x1a096612ca25924b229e432ac255448a49d4532865344a61907128d27194e31985920aa414c826984b288e6,
decodeRow 7 0x120a14140c29144e24a04540868]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle151 : cutBound 1113121 859 31389600 10 := by
  apply rect151.scheduledCut 65 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect152 : RectangleRun := RectangleRun.read 0x280002007018050100000a52 [decodeRow 3 0x136926721e64,
decodeRow 24 0xd249a292692cca498cb2692472ba237246b4916522c645646a6914b21e243a467194d320f231cca36906b20ce5,
decodeRow 28 0xd049608e612ca23924b229a432b823584aa89149328a550c87094d129923314661947128d26194c31985918aa314ca26904b208e6,
decodeRow 8 0x904ea09cc130c27144c249c4538867]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle152 : cutBound 1113121 763 31389600 10 := by
  apply rect152.scheduledCut 65 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect153 : RectangleRun := RectangleRun.read 0x28090000001805010009c801 [decodeRow 4 0xe709a6932e22da4,
decodeRow 26 0x3982f185e247a6174926585ca898e170e2e1a56b06d50d9c2b3436648c68d6c22d445a48a7114d229634f0697112d2a563,
decodeRow 28 0xe20da417282e305c311851709339036a06cc198c33144624ab411581a9865288a49538225874a8a94951c32343464887150d32163,
decodeRow 8 0xc210c41d4832507460e86250a32127]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle153 : cutBound 4357252 825 24141559 10 := by
  apply rect153.scheduledCut 264 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect154 : RectangleRun := RectangleRun.read 0x280002000018000128000801 [decodeRow 5 0x7384d34997126e1cda4,
decodeRow 15 0x1c6174c2e585c70b87170d2d984ab074e128d1cd85938926922e245a5,
decodeRow 7 0x186228c349878b0d0e160e2c1a6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle154 : cutBound 8659231 687 15729135 9 := by
  apply rect154.scheduledCut 524 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect156 : RectangleRun := RectangleRun.read 0x902007018050000300a20 [decodeRow 4 0x99c8b7116b21e64,
decodeRow 14 0x26a24cc498cab511662ac653c88730ce328ec31cca37106b28ce5,
decodeRow 7 0x131156229c451c8a35186638c68]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle156 : cutBound 31775 502 30306332 9 := by
  apply rect156.scheduledCut 98 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect157 : RectangleRun := RectangleRun.read 0x280902007000000100300a50 [decodeRow 4 0x9b8933916e22d64,
decodeRow 24 0xb1873516662cc6593892395ca1ad45598ab1954e229653c86750ce619c6436866b0cd3219c31cc837106b28ce5,
decodeRow 22 0x2c21cc46928b23164333843588ca515462a866388a6914ca298c530c8351c6638c6614c827144b288e5,
decodeRow 7 0x121194231846189225204640867]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle157 : cutBound 1082431 974 31388701 10 := by
  apply rect157.scheduledCut 66 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect159 : RectangleRun := RectangleRun.read 0x280900007000050100300a50 [decodeRow 4 0x9b8933916e22d64,
decodeRow 22 0x26a2ccc498cb2712472ad44598ab1954e229653c867190da19ac334c8670c7a18ec31cc837146b28ce5,
decodeRow 23 0x1610e622c945918b2199c21ac45528aa3154331c44348a6510c6218641c8a351c6638c6614c827144b308e6,
decodeRow 7 0x121194231846189225204640867]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle159 : cutBound 1082431 862 31388701 10 := by
  apply rect159.scheduledCut 66 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect160 : RectangleRun := RectangleRun.read 0x902007018050128000801 [decodeRow 1 0x1e64,
decodeRow 24 0xe609ca12d81da43b4475c0eb21d623a706e88db21b3836686cc8cf819e453c4a6d0cd919a652e865c8cb519665,
decodeRow 27 0x1c812d025604a60b4a1692252247406d80d982b2846488c890f031b0535086918d1317052d065918b13138326884c909519266,
decodeRow 7 0x1481d9031a072c0e4c1c9239227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle160 : cutBound 8659231 507 913275 10 := by
  apply rect160.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect161 : RectangleRun := RectangleRun.read 0x902007018050100300a80 [decodeRow 29 0x7304e309a6134926584ca898e130e261a49b07350e69249c39349170e2d233835b08b51169229c55348a5952e225a54aca37106d20d65,
decodeRow 67 0x1c4134826504c609861b0a26124b207540e98251849a092c0e4c34944924b1c0e2c345448a490e120e241a57206d40d982b1846286c48d6822b03530ca51549327034b0c9519292a38446868c8d0e2a1a542cc6c10ca199232e08550ca91938326864c8c8b18d841a8c34985a18b23138a26904b307430e4617102d28566,
decodeRow 36 0xc20d4416483c507860b061e0a2c125620ca41928323064310851d09399052a0a4c1c8c21144224834185828986128e249c38285860a8e149c1c20344064807140d28167,
decodeRow 9 0x4108421244204840508061006200a40128]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle161 : cutBound 8659231 510 32538623 11 := by
  apply rect161.scheduledCut 8 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by
    iterate 3 (apply receiptCons (by decide +kernel))
    rfl))
  rfl

def rect162 : RectangleRun := RectangleRun.read 0x280902000018000122000801 [decodeRow 6 0x39c269a4cb88b7116d22d64,
decodeRow 31 0x1cc138c2e985d24b96172a26523c70b8d0f0e2e1a57306e48dac1b5436a46ce159a1b3236346b6156a22d25538aa6914b2a7834e8697112d2a565,
decodeRow 27 0x1c417482e505c60b86230a2e1267206d411982b1866288c495682a987528aa49d381a5874a8c94991c32344464687150d32165,
decodeRow 8 0xc212c41d483a507460c86250a3a128]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle162 : cutBound 31775 939 24141559 10 := by
  apply rect162.scheduledCut 264 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect163 : RectangleRun := RectangleRun.read 0x280002007018050100088001 [decodeRow 4 0x9b4933916d21e64,
decodeRow 27 0x13c0e721cd849a8934966624ca498cab6116a1ad245988b2956321f033c8a7890ea19d2338ca3d0c7918e651b8836906b20ce5,
decodeRow 21 0x4e039a0f32126234c255a08b2156129e053a087118e128f041c8c38946c20d461a4c33186530c66,
decodeRow 7 0x1301ce030e061a1032186248c28]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle163 : cutBound 31775 761 30307228 10 := by
  apply rect163.scheduledCut 96 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect164 : RectangleRun := RectangleRun.read 0x902007000050125100801 [decodeRow 1 0x1e64,
decodeRow 23 0x1cc17941db03b487688eb81d643ac46e88db21b34366467c0cf229e2536866c8cd619a652e865c8cb519665,
decodeRow 27 0x1c816d025604a60b4a1692252247406d80d982b2836488c890f031b0535086918d1317052d085918b13134426484b0c9519266,
decodeRow 7 0x1481d9031a072c0e4c1c9239227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle164 : cutBound 1083361 475 913275 10 := by
  apply rect164.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect165 : RectangleRun := RectangleRun.read 0x902007000050100300a51 [decodeRow 4 0xcb88b7116d22d64,
decodeRow 21 0x7304e309a617491e585ca8b8e130e2e1a37306ce0d6c22d445a48ae0d4e2a9a452ca97112d2a565,
decodeRow 28 0xe20ba4172836305c311851b09239036a06cc158c231436246b411581a987528aa499381a5864a8c94951c22343464687150d2a166,
decodeRow 8 0xc212c419483a507460c86210a3a127]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle165 : cutBound 1083361 478 24141559 10 := by
  apply rect165.scheduledCut 264 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect166 : RectangleRun := RectangleRun.read 0x280902000018050100394401 [decodeRow 1 0x65c4,
decodeRow 15 0x1c6134c1e585c70987170d2b5836708c68d6c229c453469e0d2e225a4,
decodeRow 7 0x186218c2a9864b0c8e150e2a1a6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle166 : cutBound 1083361 957 24118007 9 := by
  apply rect166.scheduledCut 268 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect167 : RectangleRun := RectangleRun.read 0x280902007000050100300a51 [decodeRow 1 0x65c4,
decodeRow 8 0xe509c6134c2e8a3cb0b93171c261c5,
decodeRow 6 0x3842e885c90d8a170c460c6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle167 : cutBound 1083361 990 7569639 9 := by
  apply rect167.scheduledCut 772 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect168 : RectangleRun := RectangleRun.read 0x280902000018000127000801 [decodeRow 4 0xe709a6916e1ada4,
decodeRow 16 0xe30ba6172c26385c3898695cc1b583670ac68d6c2a9c453489e0d2e1a5a5,
decodeRow 6 0x30c3b186530e96191c321a6]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle168 : cutBound 4329631 943 24118007 9 := by
  apply rect168.scheduledCut 268 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect169 : RectangleRun := RectangleRun.read 0x280902007000050100394001 [decodeRow 1 0x7384,
decodeRow 21 0x7305e50b6c0ed41d703a70b4d0e961bb037506da0d9c2b3436586790cf119b8336866b0cd321664,
decodeRow 28 0xe40d6812b01d306a50d4912911ba046c06cc1994332446446780cd829a85348a6894b8216842c8a58909c3134426464b109519264,
decodeRow 8 0xa40ec81cd039606260e4a1c9239226]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle169 : cutBound 1082431 989 913275 10 := by
  apply rect169.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect170 : RectangleRun := RectangleRun.read 0x280902007000059400300801 [decodeRow 1 0x1e64,
decodeRow 25 0x7303e5076c0ed11d643a7094d0dd41ba437446da0db21b6236708cd0d9619e833c8a7894dc19b4335866994b519665,
decodeRow 28 0xe407680eb01d305a50949129123a046c08cc11943324564487818d821a84348c6898b8216842c8c58989c2934426464b109519265,
decodeRow 7 0xc81cd039607260e4a1c9241227]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle170 : cutBound 1082431 983 913275 10 := by
  apply rect170.scheduledCut 144 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect171 : RectangleRun := RectangleRun.read 0x280902007018050000088001 [decodeRow 2 0x26721e64,
decodeRow 30 0x32a264c4ac87530e721cd4499893196361c5c489cad90daa1ad435988b1913a1a5c44ac87914ea19cc338ca59947a18ec31cca37106b20ce5,
decodeRow 28 0xc8895112623c6448a89131a2333443588899112a324c548c87118b231543298651987230d46198c31983a186c30cca17102b204e5,
decodeRow 8 0x88909118a238c480c8e15182638467]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle171 : cutBound 31775 1011 32471070 10 := by
  apply rect171.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def partial172 : RectangleRun := RectangleRun.read 0x280902000000059480300801 [decodeRow 44 0xe609ca178c2e984d249a2932c2e545c98b8e17161e1c5c348ea0dd21ba237246da0db21b6236b06d50d9c2b3236546c68d741ae435c46b6116a22d245988b2916322b235388a6914b227834e8697112d22564,
decodeRow 68 0xe40bc417842e904d109a093282e485c88b8c171436243c30d851709260c6c148e811c81b8837086e08db0235036906d10da11b305650cc915912b1866286c491851ae045a08b215622ac255606aa11521aa24530ca51549328c4514aa191381a6844c88988d2c325464a4a93152522464470c8d0d191a2c3454687150d2a164,
decodeRow 36 0xe00ba013202e206c20f822302360247008d0119043106610cc115812ac06540aa41d443a845504e9815283a487488e90951832287448c88950c3a147424e8319052a064]
  (by decide +kernel) (by
    letI : Config := decodedConfig 0x280902000000059480300801 (by decide +kernel)
    apply rowStage
    · iterate 2 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    apply rowStage
    · iterate 4 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    apply rowStage
    · iterate 2 (apply rowSlice 16 (by decide +kernel))
      decide +kernel
    rfl)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def rect172 : RectangleRun := partial172.finishWith (decodeRow 9 0x60086010a0212042209421482250242027)
  (impOfIncluded rect125.configuration partial172.configuration (by decide +kernel) (le_refl 10) finalGeometry125) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle172 : cutBound 1113121 919 24895223 11 := by
  apply rect172.scheduledCut 256 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect173 : RectangleRun := RectangleRun.read 0x280002000018050100300a80 [decodeRow 40 0xe60bc6174c26924cb0b95171c2e1c5c3494e12991d1a39b07350e69249c3934917122d235836a86ce159a1b3236346b6116a22d245388a6914b227834e8697112d225642b46370c6d20d64,
decodeRow 71 0x1c4174826505c60d861b0a36124b207540e982d185a2473412581c98692892496381c5868a8b14921c2c323838b0695c81b503660cc6198a231245a08ac0d4c32945524c9c0d2c325464a4a8e191a22323438a86950b21b043286648cb8215832a8654909c29343264846906c20d461a4c2d0c59189c4134825903c187430e4617102d28564,
decodeRow 36 0xc20f441a483c507860d06220a34125620ea419283a307430e851d09399052a0a4c1c8c31144224a34185828986128e249838285870a8c149c1c30344064807140d30164,
decodeRow 9 0x4109421244204840508061006240a38128]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle173 : cutBound 8659231 702 32538623 11 := by
  apply rect173.scheduledCut 8 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect174 : RectangleRun := RectangleRun.read 0x902007018050100394401 [decodeRow 28 0xe607c60f4c1e923cb0995131c1e1c4c34736126a24d249389268e2e245a45b08b51169229c55348a5952e225a54aca37106d20d65,
decodeRow 66 0x38826904ca098c130c36144c249640ea81d303a3073416581c98692892492381c5868a8b14921c1c1c58348e40da81b3056306c50d891ad045606a6194a2a9264e0696192a3252547068d0d191a1c5434a8598d82194332465c10aa1952326864c8c8b18d841a8c34985a18b23138a26904b307430e4617102d28566,
decodeRow 36 0xc20f4412483c5078609061e0a2c125620ca41d2832306430e851d09399052a0a4c188c19144224834185828986128e249c38285860a8e149c1c18344064807140d28167,
decodeRow 9 0x41084212441c4848508060e061c0a40128]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle174 : cutBound 1083361 509 32538623 11 := by
  apply rect174.scheduledCut 8 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by
    iterate 3 (apply receiptCons (by decide +kernel))
    rfl))
  rfl

def rect175 : RectangleRun := RectangleRun.read 0x90200701805010039c001 [decodeRow 35 0x1a613492e8a59b09350e692ccc4994931924e1c9a491c8b6116a22d245988b295632a9c45348a594f221e243986728ce329ac334ca3b0c7518e651b8636906b28ce4,
decodeRow 68 0xd20ba2174135a03b207620ec11cd0599093112612cb039507288e4c2c943924b231245348647406e40dc41b8235a08b215622ac255606aa0d511a986528aa499462a8a550cc7810e419c45384a6c10d421a45344a650cc9198c4314661987418e451c4a36106a28d26198c32986330b4316462b105518a66138826904b308e4,
decodeRow 36 0xd00d6012602ca04920d221a42248277008b0155022907510ea1194139c05340e6414c429846304c38146830c86188e30a05828a85148c28984c30946124e231c4530867,
decodeRow 9 0x4807501060206040a08121222204240829]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle175 : cutBound 4329631 509 31389629 11 := by
  apply rect175.scheduledCut 64 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect176 : RectangleRun := RectangleRun.read 0x280000007018050027200801 [decodeRow 30 0x39827284b447590e9c1d2c3a546ea0dd21ba236d06d90db11b3835c86b88cf419e453c4a6d0cd619aa334ca5c8cb6196a32cca3b0c7518e64,
decodeRow 62 0x39026304c509680eb01d304a50b49129124a8394471a0e321c38485890a91d023604660aca1592232245c08ac0d5422a43544a9c0d34226454c468e111a1a32345868a8cf031b04350a6918d1317042d0a5918b13138326864c8c96212a424cc3a107228e2516862b105520a650e461b103520665,
decodeRow 31 0x18812903428684890891903aa064c0c8c151432245444a681cb039306250e491c9138e0616082a185230a270e081a18323862607080b141528266,
decodeRow 7 0x88209050a080c100a201240228]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle176 : cutBound 4357252 627 1048575 11 := by
  apply rect176.scheduledCut 16 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect177 : RectangleRun := RectangleRun.read 0x280900007000050000300a70 [decodeRow 52 0xd309a497452da23b307628ec31cd849a8734926624ca498cb2a8e4e1c9a491caea0dd21ba237306e48d741ae435c46b6116a22d245986b2916322b235386a6914b21e833c8a7894e619ca338ca6d0cd619a651e863b0c7518e651b8836906b20ce5,
decodeRow 75 0x1a417442e825b407640ec41d843b04934126424c45984b2c0e5424a24930b250e492c8c5914f2199d0239037106e10dc11ae045a08b2116222c255606aa15521aa24530aa51149328c3514aa190f031c84388c7098d821a84348c6898cc2194432466310c5198661e083a107230e261b0a35186930cc6194c31985c18b4316462b0c5518a65138826904b208e5,
decodeRow 36 0xd00b6012602ca05920d221e42348287008b0155032906510ca1114139c07340e6414c429847304e381c6838c871890309c5828a86148c289c4c30946124c23184538868,
decodeRow 9 0x4808500e60206048a09121022244240829]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle177 : cutBound 4329631 854 31389629 11 := by
  apply rect177.scheduledCut 64 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect178 : RectangleRun := RectangleRun.read 0x90200701805010009c801 [decodeRow 35 0x1a61749268a59b0935126924cc4994931924e249a491c8b6116a22d24598ab29563229c55348a594f221e243986728ce329ac334ca3b0c7518e651b8836906b28ce4,
decodeRow 66 0x3482e886d04b680ec81d883b04734126424c4498492a0e4c349449249231645348647406e40dc41b8235a08b215622ac255606aa0d511a986528aa49946328a550ca7810e419c45384a6c10d421a45344a650cc9198c4314661987418e451c4a36106a30d26198c32986330b4316462b105518a66138a26904b308e4,
decodeRow 36 0xd00d60126024a03920d221e422c8267008b0155022907510ea1194139c05340e6414c429846304c38146830c86188e30a05828a85148c28984c30947124e231c4530867,
decodeRow 9 0x4807501060206040a08121222204240829]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle178 : cutBound 4357252 505 31389629 11 := by
  apply rect178.scheduledCut 64 Pattern0 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl
end Lower74Signed

namespace Lower74Cuts
def gridMap (code : Nat) : Nat :=
  if code < 2147483648 then
    (List.range 25).foldl (fun word i =>
      let row := (code >>> (3*(i/5))) % 8
      let col := (code >>> (15+3*(i % 5))) % 8
      let cell := if Nat.ble row 4 && Nat.ble col 4 then
        (if code.testBit 30 then 5*col+row else 5*row+col) else 31
      word ||| (cell <<< (5*i))) 0
  else code
end Lower74Cuts
namespace PaidRows74.FamilyData
open Lower74Cuts
private def gates : Array Nat := #[1, 2, 4, 8, 1023, 1024, 4096, 31775, 1047552, 1048575, 1082431, 1083361, 1113121, 4194304, 4329631, 4357252, 5412005, 8659231, 12988812, 16236015, 31389629, 32641156]
private def stocks : Array Nat := #[239, 253, 255, 379, 383, 443, 475, 478, 495, 502, 503, 505, 507, 509, 510, 511, 627, 687, 702, 751, 758, 759, 761, 763, 765, 766, 767, 825, 831, 854, 859, 862, 887, 891, 894, 895, 919, 927, 939, 943, 951, 955, 957, 958, 959, 974, 975, 983, 987, 989, 990, 1007, 1011, 1013, 1021, 1022, 1023]
private def domains : Array Nat := #[913275, 1013790, 1048575, 7569639, 15729135, 16220640, 16220655, 16236015, 24118007, 24141536, 24141559, 24895223, 30306304, 30306332, 30307200, 30307228, 30439328, 31388672, 31388701, 31389600, 31389629, 31488990, 32441310, 32471040, 32471070, 32472030, 32538623, 33522687, 33554400, 33554429]
private def strengths : Array Nat := #[8, 9, 10, 11]
private def maps : Array Nat := #[gridMap 0x1387a73f, gridMap 0x139ca73f, gridMap 0x1c4444cf, gridMap 0x1c4445c8, gridMap 0x1c444ec8, gridMap 0x1c47c4f8, gridMap 0x1ce0f4c1, gridMap 0x1ce474c8, gridMap 0x1f444ec8, gridMap 0x1f444fc8, gridMap 0x1f464ecf, gridMap 0x205dce8f, gridMap 0x2323f6b9, gridMap 0x2340c7c1, gridMap 0x2343c7c1, gridMap 0x23444688, gridMap 0x2344468f, gridMap 0x234447c8, gridMap 0x23444e88, gridMap 0x23447688, gridMap 0x2347c6b8, gridMap 0x2347ce88, gridMap 0x235c4688, gridMap 0x235c468f, gridMap 0x235c46b8, gridMap 0x235cc687, gridMap 0x235fc688, gridMap 0x235fc68f, gridMap 0x235fc6b8, gridMap 0x23e0f681, gridMap 0x23e47688, gridMap 0x27444688, gridMap 0x27444e88, gridMap 0x27444fc8, gridMap 0x3b40c7c1, gridMap 0x3b4447c8, gridMap 0x3b444fc8, gridMap 0x3b4647cf, gridMap 0x3c4445c8, gridMap 0x3f4447c8, gridMap 0x418fa063, gridMap 0x418fa07b, gridMap 0x419da05c, gridMap 0x419da05f, gridMap 0x4789ae5c, gridMap 0x478d2e63, gridMap 0x488ba21c, gridMap 0x488d2227, gridMap 0x488fa223, gridMap 0x489d2223, gridMap 0x489d2227, gridMap 0x489da21c, gridMap 0x48e9f21c, gridMap 0x48ed7223, gridMap 0x4f8d2223, gridMap 0x627fb8bf, gridMap 0x635fc6bf, gridMap 0x7889a3dc, gridMap 0x788d23e3, gridMap 0x798d2063, gridMap 0x7f4e43d3, gridMap 0x7f51c3da, gridMap 0x7f7133e2]
private def supports : Array Nat := #[887, 503, 879, 951, 495, 895, 507, 509, 943, 957, 1007, 511, 893, 510, 958, 959, 1023, 751, 763, 955, 975, 1021, 759, 891, 894, 983, 990, 1015, 767, 1022, 989, 991, 766, 491, 502, 505, 765, 815, 829, 942, 950, 987, 239, 247, 251, 253, 367, 375, 379, 381, 383, 499, 506, 755, 823, 830, 831, 847, 863, 886, 919, 927, 1014, 1019, 255, 431, 439, 443, 445, 463, 471, 475, 487, 494, 501, 508, 687, 695, 699, 702, 747, 761, 854, 855, 871, 877, 878, 883, 885, 911, 925, 926, 935, 941, 947, 949, 953, 956, 974, 982, 1006, 1011, 246, 252, 254, 382, 446, 477, 478, 479, 493, 623, 627, 631, 633, 635, 637, 639, 694, 701, 703, 715, 719, 723, 727, 730, 731, 734, 735, 750, 758, 764, 819, 825, 826, 827, 843, 846, 851, 859, 860, 861, 862, 875, 889, 892, 915, 923, 939, 954, 971, 985, 988, 999, 1003, 1005, 1013, 1017, 1020]
private def supportList : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, digits => supports.getD (digits % 256) 0 :: supportList k (digits >>> 8)

def familyOf (word : Nat) : Family :=
  let gatesValue := gates.getD ((word >>> 0) % 32) 0
  let stocksValue := stocks.getD ((word >>> 5) % 64) 0
  let domainsValue := domains.getD ((word >>> 11) % 32) 0
  let strengthsValue := strengths.getD ((word >>> 16) % 4) 0
  let mapsValue := maps.getD ((word >>> 18) % 64) 0
  let length := (word >>> 24) % 32
  ⟨⟨gatesValue,stocksValue,domainsValue,strengthsValue⟩,mapsValue,supportList length (word >>> 29)⟩
end PaidRows74.FamilyData
namespace PaidRows74.PackedCheckpoint
open Lower74Assembly Lower74Cuts
structure Batch where
  pairs : List (Nat × Nat)
  checked : Bans pairs

def batchOf {g s n b : Nat} (lower : cutBound g s n b) (data : List Nat)
    (ok : (data.map FamilyData.familyOf).all (confirms ⟨g,s,n,b⟩) = true) : Batch :=
  ⟨_, fromFamilies (src := ⟨g,s,n,b⟩) lower ok⟩

lemma checkBatches (groups : List Batch) : Bans (groups.flatMap Batch.pairs) := by
  intro p hp
  obtain ⟨group,_,mem⟩ := List.mem_flatMap.1 hp
  exact group.checked p mem
open Lower74Cuts
set_option maxRecDepth 200000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def groups : List Batch := [
  batchOf Lower74Signed.closedRectangle3 [0x1c12060e0c022a361e1620b790709, 0x60e0c021e16207790715, 0x60e0c021e1620779070d, 0x341c1a3a4790702, 0x26240c7e4790706] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle13 [0x1c06103000041a0c02083a36141e0a1621115c70b, 0x1a1b15703, 0x3e1e53705] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle29 [0x3c32281206101800040e0c02082a36143e1e0a1621542e700, 0x3c32281206101800040e0c02082a36143e1e0a1621542e701, 0x3c32281206101800040e0c02082a36143e1e0a1621542e702, 0x1c12260610182e000448242c222a7e36141e0a38215ee3f13, 0x5226062e0004242c220e0c02083e1e0a381621342e703] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle30 [0x1c120610180004482c220e02082a36141e0a381621536df06, 0x343c3228301800041a0e0c02083a2a36143e0a16215aaa714, 0x26062e000440242c221a0e0c02081e0a3816213a2cf05, 0x34301a3a4aaa701] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle102 [0x681a2a3c9cc, 0x40147db23] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle103 [0xc63221e05ee, 0x500621a050e, 0xbc0621a050f, 0x780621a0510, 0x9c262760532, 0x9a0621a0512, 0x5217a0605] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle104 [0x4eac92c8100408148bbce6a, 0x12276ac3018000a70fdc67, 0xb0a81800040a60fdc68, 0xa6720004740a60fdc6c, 0xb24a82104c7a674, 0xa042083bbce6c, 0x1008143bbce70, 0x40a30fdc75, 0x81bbce75, 0x2e10fdc66] (by decide +kernel),
  batchOf Lower74Signed.CompactRect109.literal [0x1c13fed61] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle110 [0x6e4c4ad262605c30180470640ad225470, 0x12d1ea043342804220814aae9e67, 0xaadd360408146ae9e64, 0x72280408145ae9e6e, 0x540422084ae9e71, 0x625e5c6448a3473, 0x4e102a6c664, 0x8a282a6c66b, 0x6c0028e3470, 0x281ae9e6a] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle111 [0x6602201b947, 0xc2122f11d47, 0x4402201b94a, 0x4c122f11d4f, 0x5e02201b950, 0xb6342f51e50, 0x5602201b951, 0x4c122f11d52, 0x2101b944, 0x121f11d48, 0x8c101b94b, 0x2101b94c, 0x881f11d53, 0x841058954, 0x6e1f91c54, 0xb61f51e54] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle113 [0x11aa6721800740a7669c6a, 0x4a5c100408146b65672, 0xaaa81800040a6669c69, 0xb018000a4669c64, 0xc44ec8104ea3667, 0xb93210144ea3668, 0x4a1004144ea366f, 0x120ae2e3669c67, 0x2e000a3669c71, 0x8254083ea3673, 0x7630252c46a, 0x6c702669c74, 0x18152c46b, 0x2e152c46c, 0x301669c62] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle114 [0x460c27a0184, 0x680c27a018e, 0x1303c2d6062e, 0x12a1c2d2056f, 0x8e0c27a0190, 0x580c27a0192, 0x9e1c2d20572, 0x6a11e02af, 0x4217a0189] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle115 [0xc21227a054e, 0x44022d6014e, 0x66022d6014f, 0xb41227a0550, 0x56022d60152, 0xc017a054f, 0x8c1d60150, 0xee17a0552, 0x901d60149] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle116 [0x98222912272, 0x921254107, 0x901254108, 0x8125410f] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle117 [0xbc06243e507, 0x9a06243e511, 0x9c2620be531, 0x6143e504, 0x6143e50a, 0x6c1db5d12, 0x861ef3d33] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle118 [0x61e239b58c] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle119 [0x321942de7, 0x521284e11] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle120 [0x5a16d7032, 0x5a16d7033] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle121 [0x5e0026d7412] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle122 [0xba122854544] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle123 [0x960e247d9a7, 0x94147d9a8, 0xe1c3c9aa, 0xe147d9ac, 0xe147d9af, 0xe1c3c9b0, 0xd41cfa1d4] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle124 [0xfef8f4402c230038847db4c, 0xe8e2de482c22ea38847db4f, 0x107050240482c38747db47, 0x46420e0c0816613d1e8, 0x341c301a3a5c3cee0, 0xb44c88124cfa6d4, 0x1c1a3a3c3cef0] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle125 [0x114f6ae6a665ca9e8c, 0x1267a28254ac] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle126 [0x62606432d8092] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle127 [0x6a242716ae7] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle128 [0x4ebab81049a34e9] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle130 [0x501c27a0564] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle131 [0xbe953837a06a4] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle133 [0x50be0637a0508] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle134 [0x1c17a0568] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle135 [0x787a27a04b4] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle136 [0x8617a00b4] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle137 [0x585680352c053] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle139 [0x840227f5953, 0xc01bfe547, 0x121bfe54a, 0x4417f5951] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle140 [0x6f0e70352c392] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle141 [0x54156a812] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle142 [0x8a2825e9dd0] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle143 [0xb27a28254b0] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle149 [0x7600252c40e] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle150 [0x680c27a018a] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle151 [0x1111625e9bcc] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle152 [0xf2fc2435e9aec] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle153 [0x10a182536f] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle154 [0x981912231] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle156 [0x441716927] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle157 [0xc416295aa] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle159 [0xa5131c36293ea] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle160 [0x580c27a0191] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle161 [0xced01a34bd1d1, 0x5a1c7a311] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle162 [0x12818254c7] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle163 [0xa216a7ac7] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle164 [0x8e17a00cb] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle165 [0xd818250eb] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle166 [0x12185454b] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle167 [0x3419d1e4b] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle168 [0x1018544ee] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle169 [0x3c17a062a] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle170 [0xc63227a05ea] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle171 [0xca152c687] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle172 [0x1247827f5c8c] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle173 [0x9e14bd251, 0xcc1c7a291] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle174 [0xd60e24bd1ab] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle175 [0x960e25ba1ae] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle176 [0xe014f120f] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle177 [0xa415ba3ae] (by decide +kernel),
  batchOf Lower74Signed.closedRectangle178 [0x4615ba16f] (by decide +kernel)]
def coveredPairs := groups.flatMap Batch.pairs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certified : Bans coveredPairs := checkBatches groups
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem count : coveredPairs.length = 595 := by decide +kernel
end PaidRows74.PackedCheckpoint

namespace Lower74Signed
def rect2 : RectangleRun := RectangleRun.read 0x280902007018050100354001 [decodeRow 19 0x195132624d44998931922e244e45a88b31163225c44ac8790ce3216641cc837106b20ce4,
decodeRow 28 0xc889510e622c6438a8b131a2323443588a990d2a324c548c87110b229543298651907220d46198c31983a186c30cc817102b204e4,
decodeRow 8 0x888e911ca228c470c8c15182630466,
decodeRow 1 0x449]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle2 : cutBound 1 1023 32471070 9 := by
  apply rect2.close 34 (by decide +kernel)
  exact rect2.verified (34,9) (by decide +kernel)

def rect15 : RectangleRun := RectangleRun.read 0x280002000018050000300a80 [decodeRow 2 0x39c21e64,
decodeRow 22 0x3982f285b4474e12991d2a37506e90dd11b6836c86d88d9c2b3436646ca8cf221e2534ca5c8cb519665,
decodeRow 26 0x3902da03a60b4a16921d2247408d81198332866488c894f029b0435086914d1317042d065914b13138526864c909521265,
decodeRow 8 0xa40cc820d039606260e4a189231228,
decodeRow 1 0x1209]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle15 : cutBound 8659231 694 913275 9 := by
  apply rect15.close 144 (by decide +kernel)
  exact rect15.verified (144,9) (by decide +kernel)

def rect47 : RectangleRun := RectangleRun.read 0x280902000018000100300264 [decodeRow 22 0x3492e8a5c34934966524c64934923922d22d24594ab1914d229644b48788ce321a641cc836906b20ce4,
decodeRow 56 0xd04d888f092e0a5b047488e612ca23924b229a432452589491192151c1a481c8e08d911ac255446a499452a8644a489295232232343488590e121a253246628cc32162428c84c8c95192641c4834986530c6616462a8c53209a412c8239039186a30cc816902b204e4,
decodeRow 36 0xc04d408e413c4258449049605340646046a09d212a224424c829503218262848489889190a320c830a05130926114c21983128526094c119819202a404c806900b200e4,
decodeRow 9 0x4027404e40984148428044e049c0538066]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle47 : cutBound 32573506 941 33554400 10 := by
  apply rect47.scheduledCut 1 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect100 : RectangleRun := RectangleRun.read 0x280900007018050100000972 [decodeRow 4 0x9b4933916d21e64,
decodeRow 16 0x9c4734966524c655a48b2956319e253a4671947918ea31cca36946b18ce5,
decodeRow 7 0x130996129c261c4c349c6538c67]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle100 : cutBound 4096 891 30307200 9 := by
  apply rect100.scheduledCut 97 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect101 : RectangleRun := RectangleRun.read 0x280900007018050100300970 [decodeRow 2 0x26722d64,
decodeRow 23 0x1950f261cd4399893196361c5c389cab511661ac654e86970d2b29e4338c859907a18ec31cc8370c6b28ce5,
decodeRow 28 0xc889510e622c6448a89131a2333443588a99112a324c448cc7110b229543298651907228d46198c31983a186c30cc817102b304e6,
decodeRow 8 0x888e911ca230c490c8c151c2638467]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle101 : cutBound 4 894 32471070 10 := by
  apply rect101.scheduledCut 34 Pattern1 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl

def rect129 : RectangleRun := RectangleRun.read 0x280902000018050000300a10 [decodeRow 1 0x1e64,
decodeRow 13 0x5703ad09590db81b6846c86d88cf229e252f065c8cb519665,
decodeRow 7 0x15815b031e052e0a5a14b231626]
  (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem closedRectangle129 : cutBound 1023 950 879450 9 := by
  apply rect129.scheduledCut 176 Pattern2 (by decide +kernel) (by decide +kernel)
  iterate 9 (apply receiptCons (by decide +kernel))
  rfl
end Lower74Signed

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly Lower74Cuts Table124074

structure CertifiedCut where
  receipt : CutReceipt
  valid : cutBound receipt.g receipt.s receipt.n receipt.b

def emptyCut : CertifiedCut := ⟨⟨0,0,0,0⟩,by intro q h; exact (Nat.not_lt_zero q h).elim⟩

structure Projection where
  deletion : Nat
  bound : Nat
  donor : Nat
  coordinateMap : Nat

def cells (z : Nat) := (List.range 25).foldl (fun word i =>
  if z.testBit (i/5) || z.testBit (5+i % 5) then word else word ||| (2^i)) 0

def backOn (z : Nat) := ((bitsToPairs z).filter (fun e => e.2 != 0)).map (fun e => (e.2.log2,2^e.1))

def transferOK (bank : List CertifiedCut) (g s : Nat) (r : Projection) : Bool :=
  let referenceCut := bank.getD r.donor emptyCut
  let n := cells r.deletion
  goes ⟨g,s,n,r.bound⟩ referenceCut.receipt r.coordinateMap &&
    fits (backOn r.deletion) (mz r.deletion) (tz 0 &&& mz r.deletion) n (target5 &&& n) (wires g s) (stock g s)

def bounds (rows : List Projection) := rows.map fun r => (r.deletion,r.bound)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma useBank {bank : List CertifiedCut} {g s : Nat} {rows : List Projection}
    (ok : rows.all (transferOK bank g s) = true) : referencesValid g s (bounds rows) := by
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hd
  have h := List.all_eq_true.1 ok r hr
  change (_ && _) = true at h
  rw [Bool.and_eq_true] at h
  apply projectedNoSol (backOn r.deletion) (g := g) (s := s) (n := cells r.deletion) h.2
  exact recover (a := ⟨g,s,cells r.deletion,r.bound⟩)
    (b := (bank.getD r.donor emptyCut).receipt) h.1 (bank.getD r.donor emptyCut).valid

noncomputable def passWith (g s : Nat) (Q : List (Nat × Nat)) : Bool :=
  (List.range (13 - (wires g s).toFinset.card)).all fun t => !(constrainedPart g s Q t FF 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma caseWith (g s : Nat) (bank : List CertifiedCut) (rows : List Projection)
    (setup : ready g s && pOk 0 (bounds rows) && rows.all (transferOK bank g s) = true)
    (checked : passWith g s (bounds rows) = true) : liveBan 11 g s := by
  letI := machine g s
  simp only [Bool.and_eq_true] at setup
  apply caseFromReferences g s (bounds rows) setup.1.1 setup.1.2 (useBank setup.2)
  intro t ht
  have pass := List.all_eq_true.1 checked t (List.mem_range.2 ht)
  refine ⟨[(FF,1)],ffull,?_⟩
  simpa only [List.mem_singleton, forall_eq, Bool.not_eq_true'] using pass

end Lower74Signed.GridCertificate.Packed

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

abbrev ModeJob := Nat × Nat × Nat

def notCounts (g s : Nat) := List.range (13 - (wires g s).toFinset.card)

def stripedModes (counts : List Nat) (t : Nat) : List (Nat × Nat) :=
  let n := counts.getD t 0
  if n = 0 then [(FF,1)] else (0,1) :: (List.range n).map (fun j => (gateStripe n j,0))

def modeJobs (g s : Nat) (plan : Nat → List (Nat × Nat)) : List ModeJob :=
  (notCounts g s).flatMap fun t => (plan t).map fun p => (t,p)

def completePlan (g s : Nat) (plan : Nat → List (Nat × Nat)) : Bool :=
  (notCounts g s).all (fun t => mFull (plan t))

noncomputable def modePass (g s : Nat) (Q : List (Nat × Nat)) (job : ModeJob) : Bool :=
  !(constrainedPart g s Q job.1 job.2.1 job.2.2)

lemma addMode {α : Type} {p : α → Bool} {a : α} {tail : List α}
    (first : p a = true) (rest : tail.all p = true) : (a :: tail).all p = true := by simp [first,rest]

theorem caseWithModes (g s : Nat) (bank : List CertifiedCut) (rows : List Projection)
    (plan : Nat → List (Nat × Nat))
    (setup : ready g s && pOk 0 (bounds rows) && rows.all (transferOK bank g s) = true)
    (complete : completePlan g s plan = true)
    (tests : (modeJobs g s plan).all (modePass g s (bounds rows)) = true) : liveBan 11 g s := by
  simp only [Bool.and_eq_true] at setup
  apply caseFromReferences g s (bounds rows) setup.1.1 setup.1.2 (useBank setup.2)
  intro t ht
  have within : t ∈ notCounts g s := List.mem_range.2 ht
  refine ⟨plan t,List.all_eq_true.1 complete t within,?_⟩
  intro p hp
  have hj : (t,p) ∈ modeJobs g s plan :=
    List.mem_flatMap.2 ⟨t,within,List.mem_map.2 ⟨p,hp,rfl⟩⟩
  simpa only [modePass,Bool.not_eq_true'] using (List.all_eq_true.1 tests (t,p) hj)

end Lower74Signed.GridCertificate.Packed

namespace Lower74Signed.GridCertificate.PackedSnapshot
open Packed Lower74Cuts PaidRows74
open Lower74Assembly Table124074
def stageCut (configuration : Config) {prior : List RectStep}
    (verified : @validRows configuration prior) (g s z b : Nat)
    (check : (prior.contains (z,b) &&
      fits (bitsToPairs z) (cells z) (target5 &&& cells z) (mz z) (tz z)
        (stock g s) (@rawP configuration)) = true) : CertifiedCut := by
  letI : Config := configuration
  rw [Bool.and_eq_true] at check
  exact ⟨⟨g,s,cells z,b⟩, fromChecker (z := z) check.2 (verified _ (List.contains_iff_mem.1 check.1))⟩
abbrev stage2 := stageCut rect2.configuration rect2.verified 1 1023
abbrev stage3 := stageCut rect3.configuration rect3.verified 4194304 1023
abbrev stage13 := stageCut rect13.configuration rect13.verified 33522687 1023
abbrev stage15 := stageCut rect15.configuration rect15.verified 8659231 694
abbrev stage29 := stageCut rect29.configuration rect29.verified 33554400 1023
abbrev stage30 := stageCut rect30.configuration rect30.verified 17318431 1023
abbrev stage47 := stageCut rect47.configuration rect47.verified 32573506 941
abbrev stage100 := stageCut rect100.configuration rect100.verified 4096 891
abbrev stage101 := stageCut rect101.configuration rect101.verified 4 894
abbrev stage102 := stageCut rect102.configuration rect102.verified 8 766
abbrev stage103 := stageCut rect103.configuration rect103.verified 1024 987
abbrev stage104 := stageCut rect104.configuration rect104.verified 32641156 895
abbrev stage110 := stageCut rect110.configuration rect110.verified 5412005 895
abbrev stage111 := stageCut rect111.configuration rect111.verified 1047552 887
abbrev stage113 := stageCut rect113.configuration rect113.verified 1048575 895
abbrev stage114 := stageCut rect114.configuration rect114.verified 1023 507
abbrev stage115 := stageCut rect115.configuration rect115.verified 31389629 957
abbrev stage117 := stageCut rect117.configuration rect117.verified 31775 951
abbrev stage118 := stageCut rect118.configuration rect118.verified 1024 991
abbrev stage119 := stageCut rect119.configuration rect119.verified 31775 503
abbrev stage120 := stageCut rect120.configuration rect120.verified 12988812 253
abbrev stage121 := stageCut rect121.configuration rect121.verified 12988812 887
abbrev stage122 := stageCut rect122.configuration rect122.verified 1023 957
abbrev stage123 := stageCut rect123.configuration rect123.verified 31775 509
abbrev stage124 := stageCut rect124.configuration rect124.verified 31775 767
abbrev stage125 := stageCut rect125.configuration rect125.verified 1113121 927
abbrev stage126 := stageCut rect126.configuration rect126.verified 5412005 383
abbrev stage128 := stageCut rect128.configuration rect128.verified 1048575 943
abbrev stage129 := stageCut rect129.configuration rect129.verified 1023 950
abbrev stage130 := stageCut rect130.configuration rect130.verified 1023 958
abbrev stage131 := stageCut rect131.configuration rect131.verified 1023 1013
abbrev stage133 := stageCut rect133.configuration rect133.verified 1047552 951
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def bank : List CertifiedCut := [⟨⟨1,1023,32471070,9⟩,Lower74Signed.closedRectangle2⟩, ⟨⟨4194304,1023,913275,9⟩,Lower74Signed.closedRectangle3⟩, ⟨⟨33522687,1023,32471070,9⟩,Lower74Signed.closedRectangle13⟩, ⟨⟨33554400,1023,33554400,10⟩,Lower74Signed.closedRectangle29⟩, ⟨⟨17318431,1023,33522687,10⟩,Lower74Signed.closedRectangle30⟩, ⟨⟨8,766,33522687,11⟩,Lower74Signed.closedRectangle102⟩, ⟨⟨1024,987,913275,10⟩,Lower74Signed.closedRectangle103⟩, ⟨⟨1047552,887,32471040,9⟩,Lower74Signed.closedRectangle111⟩, ⟨⟨1023,507,913275,10⟩,Lower74Signed.closedRectangle114⟩, ⟨⟨31775,951,33554400,11⟩,Lower74Signed.closedRectangle117⟩, ⟨⟨1024,991,31359933,9⟩,Lower74Signed.closedRectangle118⟩, ⟨⟨31775,503,32441280,8⟩,Lower74Signed.closedRectangle119⟩, ⟨⟨31775,509,33522687,11⟩,Lower74Signed.closedRectangle123⟩, ⟨⟨31775,767,33522687,11⟩,Lower74Signed.closedRectangle124⟩, stage2 50 6 (by decide +kernel), stage2 98 7 (by decide +kernel), stage2 99 6 (by decide +kernel), stage2 102 6 (by decide +kernel), stage2 290 7 (by decide +kernel), stage3 145 6 (by decide +kernel), stage3 148 6 (by decide +kernel), stage3 178 5 (by decide +kernel), stage3 179 4 (by decide +kernel), stage13 98 7 (by decide +kernel), stage13 99 6 (by decide +kernel), stage13 102 6 (by decide +kernel), stage13 106 6 (by decide +kernel), stage13 110 4 (by decide +kernel), stage13 227 4 (by decide +kernel), stage13 290 7 (by decide +kernel), stage13 354 5 (by decide +kernel), stage13 546 7 (by decide +kernel), stage15 145 8 (by decide +kernel), stage29 17 7 (by decide +kernel), stage29 33 8 (by decide +kernel), stage30 12 8 (by decide +kernel), stage30 20 7 (by decide +kernel), stage30 36 8 (by decide +kernel), stage30 70 7 (by decide +kernel), stage30 102 6 (by decide +kernel), stage30 132 7 (by decide +kernel), stage30 148 6 (by decide +kernel), stage30 260 8 (by decide +kernel), stage30 268 7 (by decide +kernel), stage30 292 7 (by decide +kernel), stage30 300 6 (by decide +kernel), stage47 97 8 (by decide +kernel), stage100 103 5 (by decide +kernel), stage100 243 4 (by decide +kernel), stage100 357 5 (by decide +kernel), stage101 35 7 (by decide +kernel), stage101 39 6 (by decide +kernel), stage101 291 6 (by decide +kernel), stage102 5 8 (by decide +kernel), stage102 7 7 (by decide +kernel), stage102 20 8 (by decide +kernel), stage102 36 9 (by decide +kernel), stage102 38 7 (by decide +kernel), stage102 39 6 (by decide +kernel), stage102 69 7 (by decide +kernel), stage102 103 5 (by decide +kernel), stage102 132 8 (by decide +kernel), stage102 148 7 (by decide +kernel), stage102 276 6 (by decide +kernel), stage102 284 5 (by decide +kernel), stage102 326 6 (by decide +kernel), stage102 334 5 (by decide +kernel), stage102 412 4 (by decide +kernel), stage102 460 3 (by decide +kernel), stage102 524 8 (by decide +kernel), stage102 772 7 (by decide +kernel), stage103 145 7 (by decide +kernel), stage103 146 8 (by decide +kernel), stage103 147 5 (by decide +kernel), stage103 148 7 (by decide +kernel), stage103 156 6 (by decide +kernel), stage103 177 6 (by decide +kernel), stage103 178 6 (by decide +kernel), stage103 214 3 (by decide +kernel), stage103 241 5 (by decide +kernel), stage103 243 4 (by decide +kernel), stage104 776 7 (by decide +kernel), stage104 780 6 (by decide +kernel), stage110 517 8 (by decide +kernel), stage110 540 5 (by decide +kernel), stage110 581 7 (by decide +kernel), stage110 621 3 (by decide +kernel), stage110 772 7 (by decide +kernel), stage110 773 6 (by decide +kernel), stage110 781 5 (by decide +kernel), stage110 836 5 (by decide +kernel), stage111 99 8 (by decide +kernel), stage111 547 6 (by decide +kernel), stage111 611 5 (by decide +kernel), stage113 50 7 (by decide +kernel), stage113 114 5 (by decide +kernel), stage114 145 7 (by decide +kernel), stage114 152 7 (by decide +kernel), stage115 145 7 (by decide +kernel), stage115 208 7 (by decide +kernel), stage117 3 8 (by decide +kernel), stage117 5 8 (by decide +kernel), stage117 9 8 (by decide +kernel), stage117 33 9 (by decide +kernel), stage117 35 8 (by decide +kernel), stage117 69 7 (by decide +kernel), stage117 81 7 (by decide +kernel), stage117 129 9 (by decide +kernel), stage117 161 7 (by decide +kernel), stage117 193 7 (by decide +kernel), stage117 225 6 (by decide +kernel), stage117 513 8 (by decide +kernel), stage118 76 7 (by decide +kernel), stage119 101 7 (by decide +kernel), stage120 99 7 (by decide +kernel), stage120 105 6 (by decide +kernel), stage120 115 5 (by decide +kernel), stage121 99 7 (by decide +kernel), stage121 101 7 (by decide +kernel), stage121 113 6 (by decide +kernel), stage122 300 6 (by decide +kernel), stage122 332 6 (by decide +kernel), stage123 36 9 (by decide +kernel), stage123 260 9 (by decide +kernel), stage124 20 8 (by decide +kernel), stage124 132 8 (by decide +kernel), stage124 524 8 (by decide +kernel), stage125 265 7 (by decide +kernel), stage125 266 7 (by decide +kernel), stage125 267 4 (by decide +kernel), stage125 328 7 (by decide +kernel), stage125 329 6 (by decide +kernel), stage125 330 5 (by decide +kernel), stage125 331 4 (by decide +kernel), stage125 776 7 (by decide +kernel), stage125 778 5 (by decide +kernel), stage125 792 5 (by decide +kernel), stage125 841 4 (by decide +kernel), stage125 904 5 (by decide +kernel), stage126 75 6 (by decide +kernel), stage128 266 7 (by decide +kernel), stage128 298 6 (by decide +kernel), stage128 329 6 (by decide +kernel), stage128 392 7 (by decide +kernel), stage128 396 6 (by decide +kernel), stage128 780 7 (by decide +kernel), stage129 432 6 (by decide +kernel), stage130 912 6 (by decide +kernel), stage131 148 7 (by decide +kernel), stage131 404 6 (by decide +kernel), stage131 660 6 (by decide +kernel), stage133 208 7 (by decide +kernel), stage133 209 6 (by decide +kernel), stage133 210 6 (by decide +kernel), stage133 656 7 (by decide +kernel)]
set_option maxRecDepth 200000 in
private def coordinateBlocks : Array Nat := #[0x418fae63418fa1e3418fa07f418fa06347ed0fe344ff853f44fd853f44ef853f, 0x41efa063419fa07b419fa05f419fa05c419dae5c419da1dc419da07f419da05c, 0x17838f3f438bae5f429daffc429dae7c428fafe7428fae6741ffa07c41fda05c, 0x478d2fe7478d2fe3478d2e674789affc4789afdc4789ae7c4789ae5f4789ae5c, 0x47ed2fe347ed2e63479fa1fc479fa1e7479fa13f479da13f478fa1e7478fa13f, 0x4fed1fe34fed1e234fe99fdc4cef943f4c1d943f4c1d143f4c0f943f4c0b943f, 0x489fa21c489da3dc489da23c489da21c489d2e27488fa3e3488fa227488fa223, 0x4f89a21f48ffa23c48ffa22748fda21c48efa227489fa23c489fa23b489fa21f, 0x4f9d23e04f9d22e04f8faf034f8fa3034f8d23e34f8d22234f8ba2c44f89a3dc, 0x509da3fc508fa3e74fed2e234fed22234fe9ae1c4f9da3184f9d2fe04f9d2e27, 0x577fbfe7577fbf3f547fb53f1a9fa8ff1787a7e71787a73f509fa7fc509fa7e7, 0x14e3b13f147cb53f1467bf3f1467b53f588ba3df0c7fb5ff5aff98ff577fbffc, 0x22fc383f22e7b8bf5f9fa9df5f9fa8ff14ffb33f14fcb53f14fc313f14e7b53f, 0x2767bfd72767bebf5f5fc5df5f5fc3df5f5fc2ff5cffc4ff5c5fc4ff22fcb8bf, 0x60ff88bf60fd88bf60ef88bf27e43fc8277fbffa277fbfd7277fbebf277cbebf, 0xc5fc3f80c5c45f80c43c5c7085fc23f045fc5f9045fc5cf045fc1ff045fc1cf, 0x1c40cef91c40cec1185fcef9185fcecf185ccef91847cecf0c5fc5f80c5fc5c7, 0x1c444fc81c444eff1c444ecf1c444ec81c4445cf1c43cef91c43cec11c40cfc1, 0x1c5fc4c71c5cceff1c5ccec71c5cc4c71c5c4ecf1c47ceff1c47cec81c47c4f8, 0x1cffc4f91cffc4cf1ce44ec81ce0cec11c5fceff1c5fcef81c5fcec71c5fc4f8, 0x1f53cfdf1f53cfd81f53ceff1f53cef81f50ceff1f444fc81f424ec71f40cfc1, 0x63ffc6bf635fc6bf1f5fcff91f5fcfcf1f5fce7f1f5e4fc31f5e4eff1f5e4ec7, 0x2340c6b9215c4ebf215c4eb8205fceb9205fce8f205fce3f205fce39205fce0f, 0x234447c82344468f2343cfc12343c7f92343c7c12340c7f92340c7c12340c6bf, 0x235c47cf235c47c82347c7c82347c6bf2347c6b82347c68f23444e8f234447cf, 0x235fc6bf235fc6b8235fc687235cc7c1235cc6bf235cc6b9235cc687235c4fc8, 0x23e447c823e4468f23e3c6b923e0c7c123e0c6b9235fcff8235fc7f8235fc7c7, 0x2743ceb92743ce3f2743ce392743c7c72743c63f23ffc6b923ffc68f23fc468f, 0x274fcfd1274fceb92747ce782747c7d02747c6b8274447c82743cfd12743cfc7, 0x275c4fc8275c4ebf275c4e8f275c4e88275c4e3f275c4e0f275c4e0a275c463f, 0x7885a3fc782d03ff275fc7c2275dcfca275dce8f275cc7c2275cc687275c4fca, 0x788d23e7788d23e3788bafdc788ba7fc7889afdc7889a3fc7889a3df7889a3dc, 0x789dafdc789da9d9789d2fe3789d2e39789d2e27789d2e21789d27e7788d2fe7, 0x79e99fdc79e991dc391d1eb8390b9e8778ed23e3789fae3c789fae27789fa83f, 0x798d2063798ba6443a1f98bf3a1c98ff3a079ee73a0798ff79ed1fe379ed11e3, 0x799da85f799da858799d2fe0799d2660798fa9c3798fa87b798fa843798d2e63, 0x7b9fa73f7a7fbffc7a7fbfe77a7fb9ff79ed21e379ed206379e9a1dc799da9d8, 0x3c7cb5ff3c67bfd73c67b5ff7b5fcffb7b5fcfdf7b5fc7ff7b9faf3b7b9faf1f, 0x3b4647cf3b444fc83b4247c73b40cfc13ce43fc83c7fbffa3c7fbfd73c7fb5ff, 0x3b5e47cf3b5e47c73b53cfdf3b53cfd93b53cfd83b53c7f93b53c7f83b50c7f9, 0x7c1fce3a7c1fce177c1fc43f3b5fcff93b5fcfcf3b5fc3ff3b5e4ffb3b5e4fc3, 0x3c43cfc73c43cec73c43c5f93c43c1ff3c43c0ff7c5fce3a7c5fce177c5fc43f, 0x3c47ced03c47cec83c47c4f83c47c3f83c47c2f83c444fc83c444ec83c43cfd1, 0x3c5c4fca3c5c45cf3c5c41ff3c5c41cf3c5c41ca3c5c40ff3c4fcff83c47cfc8, 0x7f061fd03f280e8c3f210ea13f2105e13c5fc0d73c5dcfc73c5ccec23c5cc4c7, 0x3f0798b83f051fe73f051ee73f051ee03f051eb83f051ea03f0517e73f0517e0, 0x3f1d1ee03f1d1ea73f1d17e03f1d16273f1c9f023f1c99c23f0b9ebc3f079ea0, 0x7f53ce3a7f53ce0a7f53c23a7f51cfda7f51ce5a7f51c3da3f8faf3b3f8d2fe3, 0x7f6bbffc7f6bbfcc7f6bb3fc7f6a3fd47f5e4fd07f5e4e177f5e43d07f5e4217, 0x3f7e3fd77f7d3fe77f7d3e677f7d33e77f7d31e13f73bffa3f70bffa3f663fd7, 0x7f8c2e277f8c21e77f89a3dc7f83afc47f83ae3c7f83a1fc7f81ae3c7f81a1fc, 0x3f424ec73f4247c73f40cec13f40c7c17f8fafe37f8fa9fb7f8fa8437f8d23e3, 0x7f9c2fe07f9c2e277f9c21e73f51cfdf3f4fcff93f4e4ffb3f444ec83f424fc7, 0x7f9daf1f7f9daf197f9da9df7f9da9d97f9da85f7f9da8587f9d2fe07f9d2e27, 0x7ff1c21a7ff13e227ff00fe27fee4fd37fee42137fe20fd43f5dcfcf7f9dafdc, 0x41fdf05c41eff06341ed71e3419df05c418ff0637ff1cfda7ff1ce5a7ff1c3da, 0x14fc713f14e3f13f141ff13f47ed71e347ed706347e9f05c41fff07c41fff063, 0x48eff22348ed722348ebf21c48e9f21c489df21c485df21f4853f23f47ed7463, 0x48fff22748fff22348fdf21c48fd722348f3f22748f1722748eff23b48eff227, 0x4c5ff43f4fed73e34fed72234fe9f3dc4f8d73e34f8d72234f89f3dc48fff23c, 0x1ce474c81ce0f4c71ce0f4c11c3ff4cf1c3c74cf1c23f4f94fed74234fe9f41c, 0x1cfff4f91cfff4cf1cfcf4f91cfcf4c71ce7f4f81ce7f4cf1ce474f81ce474cf, 0x231ff6875afff8ff13fe773f13f3f73f13f0f73f1387f73f53fff73f1cfff4ff, 0x2347f6b8234477c82344768f2343f6b92340f7c12340f6b9233ff6bf233ff68f, 0x23e3f68723e3f68123e176b923e0f7c1235ff6b8235ff687235cf687235c768f, 0x23fc768823e8f68723e8768f23e7f6bf23e576b823e477c823e4768f23e47688, 0x1a87f8ff1a8478ff27e7f65023fff6bf23fff68f23fcf6bf23fcf68723fc768f, 0x221df8bf220ff8bf1afff87f1afe78ff1af3f8ff1af0f8ff1a9ff8ff1a9cf8ff, 0x78ed73e378ed72a378e9f3dc22fc78bf22fc783f22e3f83f221ff8bf221ff83f, 0x3f0a77c47f6271d47f4475c879ed70a379e9f09c79e9f05c798d71e37989f1dc, 0x7ff1f9da7ff1f85a7ff176227ff071e27fee79d37fed73e37fe271d47f7071e2, 0x1ce0fec11c447ec81c40fec14ff07e274fed7e2348ed7e2347ed7e6347e9fe5c, 0x3f2d7ea37f507e0a7f427e1179ed7ea379ed7e6379e9fe5c1ff07ef81ce47ec8, 0x7ff07e227fee7f137fed7ea33fed7ea37fe27e147f667e503f0a7ec47f447e88, 0x4fe9ffdc27e0ffc12740ffc123e0ffc11f40ffc17ff1ff1a3fee7f137ff17e22, 0x3ce47fc879e9ffdc3ce0ffc13c40ffc13b40ffc14fed7fe34f8d7fe323e47fc8, 0x7fe9ffdc3fee7fd33f8d7fe33f117fe23f89ffdc3f31ffda3f0a7fc479ed7fe3, 0x3fed7fe13ff1ffda7fed7fe3]
def coordinateAt (i : Nat) : Nat :=
  if i < 619 then gridMap ((coordinateBlocks.getD (i/8) 0 >>> ((i%8)*32)) % 4294967296) else 0
def projectionWords : Array Nat := #[0xe4075240fa0760608808c0c0f107541090008220040102001800908043089040c2088210ff0760504e074250b9010040f800a04094008410be00c0120800490, 0x2661439c00c08c600e30752218e1434d00a028440bb0282404e0482501b05d0c04200d00036094440a806549006028241600764113e066450320942401d07509, 0x2360eb9023a18c981ba0f38c130142670d0064650381f8611a40f30d20412894012074290b700c021f0140f31ad0f345196107050a21f90c0fe002040c900041, 0x1c8179901780630c0a60652c0fb05e0c04f0744620d1a89121a0e8930540606314c10a271c6108b321d158f31550762220e178912671439c09d1f4880ca08842, 0x1390662612f05a470721416d0ff04a050500686508c010081a510b450d51b4a22520f3982370f3941b70db8004c08580002108e3000104a320f18cd02051a892, 0x1b80eb841971070909805c621bf128d013b0662c1400664c21b0f0b31231aa840791086705f104a309705c6126110b1c2160d813182217491871432e0c300022, 0x20a128940d81b4c12291b6141c7108d315d10a47149216690d10646626a15b9c1311426d0120482901d04909157076281251426d034010401e11a9901b90eb88, 0x22c1aa9004d1a9881f1140f31a610b4923110b9425713d9c1dc13194010090c0001104c3007094281e6120910d61ac811be128b00e01092d0aa0654c21c0f0d3, 0x18f1434d2642171c1832174c19210b2612d05a2725a13d9c1b510b8c2681439c26013e9c212058d30e40492411808a0811700e001261426e124142671280f269, 0x1641470413509a050a1099090890282813a1c6260e12392c14f10a2d2190f0732170e833099064690f20754408b198050dd1e52a221214731ea130b10af0f0e3, 0xa70f12d1b00f34c23f128981a710b4c1b210b8c2251369425412c9c02d1318c16a21b081981a3041af0f3491ab0eb4100f090a00a809d4913e09e4501a0750a, 0x700594b14215a671a315b2e04f048460d0044650f10494100801040023109630fc06a2605506063051068661530b2220f70b2060a50f12b024109650650f165, 0xbd1c02c061104c300911843005118230ef1e54c08d0d4091540b62617f2172a1ee13cf123205b941a010b0d1f6140f30e3049221b115b4d059058e30cd03c61, 0x11b1a6240c41a0230c219c210be024011fc1a83223f0f8981bf0f8d019c11b04086010082180e8530c71a4450c60284413f1c64511f02e410cb1a04313702e05, 0xd114610311ec211aa0db4025e13e9c10f1328c1c21219013802e0604319d0403c1f0c01e01a99020b1789226205b1c1220868009c0a0880d40a08403320849, 0x18505b2606c0596518c05b4523410b940a80454900b0944805b07c251610764824b10b98238135980fd06a2c021105250a01150c0e21ed0416815f041ac0eb44, 0x2391359802f1318c17222b440f5079640fa04a061f30cc930aa09d4c15504a2219410b2c06f0592d06e0592b0600d0a30a40652a04920d4c0571416d0561416b, 0x23522f90247173181951a30403f1bd010b8190031e811c9104019d0414b1062302a1444325610d9c1580b62c09a09c6a07f0b46620c058b30130782d16f22b22, 0x23e1f0180b01e4690742558c0ea1e5490781e46517c1cb0c07c2446302e1898807d2302502b15c431c51087320625cb00b11e46a14e1062919f107091b622f88, 0x1ff1783210b17a84026179880ec2094808a0ec2a04820d491651470822f1071415023a2c07b2386607a2386515e23a4514d23a260ed239490df2392a0f02394c, 0xbc1a4260c0194051e50189022b1aa90240128981211aa8404b1a98819e107051ce020901bc0a05023d090181fb090141bb0a0301fa084121fd0841120117851, 0x10810a631131622904a0d54010a10a6a10910a691510aa080201052316c15f08169163051840630c1ae0eb480100dcc00c51e82409c0f48810e182841cc02090, 0x18905b0e1cd184b00f907e0501907d0921313cf10640f1631b30db8023b261981c42659408314c4a12b1426d0841546908214c2910506a4c10106a451270f263, 0x14009e4c1ed130d211d20e4c15b20a440e92094819310b2a0990446905c0c8230920e82b09a0646a09b0f06b1a92174c05a058670581416e01e03d0c22713694, 0x24f10b981111328c25812c9c22d2231417322b480a90f14b01c0790e0ac1596d1a82174912e05a2d0ab1596b13d0f22d1d810cf2224214d3250217981410f24e, 0x17e207281d50f8d00b9014041341160c2040f8940620d0c320b038920d91b8e11ec134d11c012cf01eb134b21ef13cf213e046450cf0406316004a411de13194, 0x10709e4c03a0ac622421329815906e2e24621f18190107061482166322e107141df2247325d10e9c1f50f0d31f40f0b31d710cf10d71f4841361fa0c10c22229, 0x20f25cd00691d46308c034080dc105252281b6140c81c04c11011e841d91b1140ba194061e311c510930ec4924a1631825c1021c15a10643028144232551011c, 0x15c1e6451cb1f45002c160a302915c232001a8510ae1c863081234660802346508e0d80b07e2304606d1d1651bc0f45023d0dc18210260d1207264b11f726471, 0x20317c7220217c7125b1521c2531511c02717d8c0ed20d490140744a1e211c320441952011a02e220171092b0b32386915f23a4c0b42386a249107181332568c, 0x9d0f48800e1146217c16f0c17b01f0817a01f04004014200f31cd490f41cd4c0300302011b0ee241db1b1141e9120921c3121900d31ac821e7018901f905873, 0x350a842091094280a30e90b0221054316e1670d17716b4817516b4417416b4116d1630918b127441ca268511bb0f4301be0f8b02400f8980910e02800f0dca0, 0xe61cd2a12c1426e14710a6a14610a6912a142670851546a14510a6313c1da2c114162430f624e071121622321f22c5321e22c330cf1c86303708c6008f08c0c, 0x1cf250b019d11b0811e0d64009e1b8e109f1b8e222617a9011c19a4011619a201d612cf01911070a0032658c166147081a111b080e71cd2c1190d62022a18290, 0x251073982441de980c1198090e51e12a215249b00f2049440950e4490bf0300401607c291990db200391f862046199401d3240b11d223c911d1258b21d0254b1, 0x471fd440451a52805d0cc2b0520d1231f20cc330530d125025109661200ee4424d1d3980ad1596e230107142630f31c24c1779814315a6d1790732a16206e4d, 0xbf014040b62044b0c50e0240731416e18a1432e030014202691439c102202480b52004a20a0f8940ce03c6216714b0c01a0490a05e0c8430870d40a04119920, 0x23c111992411399a248223181d4184d0011100e2239055981dd04d901c110cf2103212490ee2154b25f10e9c1cf0f8b01361160c10421e4a039114621290f26a, 0x21a0cc931fe1f01410d2224a0c00d4050660d0a30bf034041060e6440cc0e0441f10c0f31f50bcd31f40bcb30630c4e30da1b8e2181207442431329816307a61, 0x19b0f32c17022b281321426e10e11e841c92283303b0fca103e100e203d100e1075104a31f30e893076104c31bd18c94077108e303c0dcc00680d0c30ba0d406, 0x1f0790d14a2166a14415a6e20904c9118605b2c1712272a0150784e2591b91c16b2230a1a20f30e19a0f3261b40f38c2330f39424521f1824e0f3982650f31c, 0x18d05b49214140f30711416b1e4130711520ae0c1560b22806b0596318805b0d1da1ad100960e84b1802074120a0509417d2072217622749115226630d206c6e, 0x15f20e4c0f020d4c10007a0d1d50a4d0211134d11f8130710db10523067104c30e8105430eb1094b0de1092b222108b306a0f0e30b21086b223108d322010873]
def projectionRow : Nat → Nat → List Projection
  | 0, _ => []
  | n+1, bits =>
    let i := bits % 1024
    let key := (projectionWords[i/16]?.getD 0 >>> ((i%16)*32)) % 4294967296
    let donor := key / 1024 % 1024
    ⟨key % 1024,(bank.getD donor emptyCut).receipt.b,donor,coordinateAt (key/1048576)⟩ ::
      projectionRow n (bits >>> 10)
def maps34 := projectionRow 16 0x156af0302704c05ab81001d7c0197b02c0a00801
end Lower74Signed.GridCertificate.PackedSnapshot
namespace Lower74Signed.GridCertificate.Packed.ModesG1082431S991
open Lower74Assembly
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem banned : liveBan 11 1082431 991 := by
  apply caseWithModes 1082431 991 Lower74Signed.GridCertificate.PackedSnapshot.bank Lower74Signed.GridCertificate.PackedSnapshot.maps34 (stripedModes [0, 8, 0]) (by decide +kernel) (by decide +kernel)
  iterate 11 (apply addMode (by decide +kernel))
  rfl
end Lower74Signed.GridCertificate.Packed.ModesG1082431S991
namespace Lower74Signed.GridCertificate.PackedSnapshot
open Packed Lower74Cuts PaidRows74
def maps36 := projectionRow 16 0x174051900f0741e5f4070d076044024080102c0a
end Lower74Signed.GridCertificate.PackedSnapshot
namespace Lower74Signed.GridCertificate.Packed.ModesG1082431S1022
open Lower74Assembly
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem banned : liveBan 11 1082431 1022 := by
  apply caseWithModes 1082431 1022 Lower74Signed.GridCertificate.PackedSnapshot.bank Lower74Signed.GridCertificate.PackedSnapshot.maps36 (stripedModes [0, 4, 0]) (by decide +kernel) (by decide +kernel)
  iterate 7 (apply addMode (by decide +kernel))
  rfl
end Lower74Signed.GridCertificate.Packed.ModesG1082431S1022
namespace Lower74Signed.GridCertificate.PackedSnapshot
open Packed Lower74Cuts PaidRows74
def maps50 := projectionRow 16 0x2a4aa3d9ad1e4a81fceb184ad0a0331607e00400
end Lower74Signed.GridCertificate.PackedSnapshot
namespace Lower74Signed.GridCertificate.Packed.ModesG4329631S958
open Lower74Assembly
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem banned : liveBan 11 4329631 958 := by
  apply caseWithModes 4329631 958 Lower74Signed.GridCertificate.PackedSnapshot.bank Lower74Signed.GridCertificate.PackedSnapshot.maps50 (stripedModes [0, 16, 0, 0]) (by decide +kernel) (by decide +kernel)
  iterate 20 (apply addMode (by decide +kernel))
  rfl
end Lower74Signed.GridCertificate.Packed.ModesG4329631S958
namespace Lower74Signed.GridCertificate.PackedSnapshot
open Packed Lower74Cuts PaidRows74
def maps59 := projectionRow 16 0x1b40f0181833c0e0a0050200d250a70000306804
end Lower74Signed.GridCertificate.PackedSnapshot
namespace Lower74Signed.GridCertificate.Packed.ModesG4357252S831
open Lower74Assembly
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem banned : liveBan 11 4357252 831 := by
  apply caseWithModes 4357252 831 Lower74Signed.GridCertificate.PackedSnapshot.bank Lower74Signed.GridCertificate.PackedSnapshot.maps59 (stripedModes [0, 8, 0, 0]) (by decide +kernel) (by decide +kernel)
  iterate 12 (apply addMode (by decide +kernel))
  rfl
end Lower74Signed.GridCertificate.Packed.ModesG4357252S831
namespace Lower74Signed.GridCertificate.PackedSnapshot
open Packed Lower74Cuts PaidRows74
structure DocumentedCase where
  label : Nat × Nat
  verified : Lower74Assembly.liveBan 11 label.1 label.2

def recordCase {g s : Nat} (h : Lower74Assembly.liveBan 11 g s) : DocumentedCase :=
  ⟨(g,s),h⟩

structure DirectTask where
  gate : Nat
  support : Nat
  length : Nat
  recipe : Nat
  cutMask : Nat

structure SignedGroup where
  support : List (Nat × Nat)
  verified : Bans support
def DirectTask.done (d : DirectTask) : Prop := Lower74Assembly.liveBan 11 d.gate d.support

def coveredTasks (jobs : List DirectTask) := ∀ d ∈ jobs, DirectTask.done d

theorem taskHead {d : DirectTask} {tail : List DirectTask}
    (head : d.done) (rest : coveredTasks tail) : coveredTasks (d::tail) := by
  intro x hx
  rcases List.mem_cons.1 hx with same | mem
  · exact same ▸ head
  · exact rest x mem

def SignedGroup.withCoverage (jobs : List DirectTask) (h : coveredTasks jobs) : SignedGroup := by
  refine ⟨jobs.map (fun d => (d.gate,d.support)),?_⟩
  intro p hp
  obtain ⟨d,mem,rfl⟩ := List.mem_map.1 hp
  exact h d mem

def DirectTask.plan (d : DirectTask) := stripedModes
  ((List.range 13).map fun t => if d.cutMask.testBit t then 8 else 0)

theorem modeStep {d : DirectTask} {tail : List DirectTask}
    (setup : ready d.gate d.support && pOk 0 (bounds (projectionRow d.length d.recipe)) &&
      (projectionRow d.length d.recipe).all (transferOK bank d.gate d.support) = true)
    (complete : completePlan d.gate d.support d.plan = true)
    (checks : (modeJobs d.gate d.support d.plan).all
      (modePass d.gate d.support (bounds (projectionRow d.length d.recipe))) = true)
    (rest : coveredTasks tail) : coveredTasks (d :: tail) :=
  taskHead (caseWithModes d.gate d.support bank (projectionRow d.length d.recipe) d.plan setup complete checks) rest

theorem noTasks : coveredTasks [] := by intro d mem; simp at mem

def SignedGroup.existing (jobs : List DocumentedCase) : SignedGroup := by
  refine ⟨jobs.map DocumentedCase.label,?_⟩
  intro p hp
  obtain ⟨d,_,rfl⟩ := List.mem_map.1 hp
  exact d.verified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group0 : SignedGroup := SignedGroup.withCoverage [⟨1023,509,16,0x15516334cc1500c0145332c073280b6c02600801,15⟩, ⟨1023,511,0,0,0⟩, ⟨1023,959,0,0,0⟩, ⟨1023,1015,16,0x15c380dc6c1ac36460ce6c85645db10080b09801,0⟩, ⟨1023,1021,16,0x9db404c056cc0c018101540702c2607c0215001,0⟩, ⟨1023,1023,0,0,3⟩] (by
  iterate 6 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group1 : SignedGroup := SignedGroup.withCoverage [⟨31775,982,16,0x6e5b8349b71bcd105002004d3474d04640306c04,14⟩] (by
  iterate 1 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group2 : SignedGroup := SignedGroup.withCoverage [⟨1047552,503,16,0x340802403094981c059358970e5be08853011bd,0⟩, ⟨1047552,959,0,0,6⟩, ⟨1047552,1013,16,0x61c2361c1035c001808045bf05809490d700c04,6⟩] (by
  iterate 3 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group3 : SignedGroup := SignedGroup.withCoverage [⟨1047552,1015,16,0x61264903c0581103408024d70946c0d80349404,0⟩, ⟨1047552,1021,16,0xb4540f8991c85b1c45a0f43c0600d00c0935c04,0⟩, ⟨1047552,1023,0,0,0⟩, ⟨1048575,493,16,0x714cb4b92d4b09a3692b3652a4a528711c349c00,0⟩, ⟨1048575,495,16,0x4c931724394c1c8268530b9c77192849d2f4a400,0⟩, ⟨1048575,999,16,0x735364d43a36c5c101cc4d07372d264cc3f72800,0⟩, ⟨1048575,1005,16,0x32dd1741384b5cf4b1370bd2e268414adce4a800,0⟩, ⟨1048575,1007,16,0x755374c1d44d9d34cd32269d24d1314d43e0e000,7⟩] (by
  iterate 8 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group4 : SignedGroup := SignedGroup.withCoverage [] (by
  iterate 0 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group5 : SignedGroup := SignedGroup.withCoverage [⟨4194304,495,16,0x76cd625c7828d3e110533852f10c774f4420c400,0⟩, ⟨4194304,879,16,0x5194538d441107850ce2508e15053e5013d4fc00,6⟩, ⟨4194304,895,16,0x111e0391df779dd7714650d4250545511404fc00,2⟩] (by
  iterate 3 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group6 : SignedGroup := SignedGroup.withCoverage [] (by
  iterate 0 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group7 : SignedGroup := SignedGroup.withCoverage [⟨5412005,477,16,0x91557a4f0365e83bca43695454d523b8ed001e7,14⟩, ⟨5412005,478,16,0x7d0111e0ac7cdf27c5f07bdee02ded7b1eb001ea,0⟩, ⟨5412005,479,16,0x1f4431c01c1647c108392b0770b83102c4902800,6⟩, ⟨5412005,511,16,0x141d01c2e0780f1d8110c47d164431080b0000a,6⟩] (by
  iterate 4 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group8 : SignedGroup := SignedGroup.withCoverage [⟨5412005,959,16,0x184342b4051fc1d1607e01d560cc9c0680b0000a,6⟩, ⟨5412005,983,16,0x1cdf60e85c55c3f1206e3c4407d41402c0a12400,4⟩, ⟨5412005,989,16,0x560f11142a104e70281c2b8a5091553c0a43b400,0⟩, ⟨5412005,991,16,0x7edfa7e5567e1f755d583c40b0281c2b07c12400,2⟩] (by
  iterate 4 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group9 : SignedGroup := SignedGroup.withCoverage [⟨12988812,255,16,0x570771095b0e6042d6030b82212c310241780800,4⟩, ⟨12988812,509,16,0x114801101003cd93695d5484b550f33c80900017,6⟩, ⟨12988812,511,16,0x3c100e4b5030440742e12c080c4b60880900017,6⟩] (by
  iterate 3 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group10 : SignedGroup := SignedGroup.withCoverage [⟨12988812,703,16,0x2a07f3d46157cad2dc7e0cd5e160280260505c00,6⟩, ⟨12988812,759,16,0x2d44b8185c2dc6e1cc40584480e83f05c8158000,0⟩, ⟨12988812,765,16,0x1816217d615782f3d44b1144139c0905c6320000,0⟩, ⟨12988812,767,16,0x2d5622d8f581cb712c0905c8218c815715b57c00,0⟩, ⟨12988812,893,16,0x300f0bcd8598455740800165201648200958c17,0⟩, ⟨12988812,895,16,0x3c1802000839658360c82e0a592090256658c17,0⟩, ⟨12988812,959,16,0xcc1d2dc321e8f71ecf62ac792a0611f80900017,6⟩, ⟨12988812,1015,0,0,6⟩] (by
  iterate 8 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group11 : SignedGroup := SignedGroup.withCoverage [⟨12988812,1019,0,0,6⟩, ⟨12988812,1021,0,0,6⟩, ⟨12988812,1023,0,0,2⟩, ⟨16236015,507,16,0x5ae1c0d0f886c131916a86a1986217210032d883,6⟩] (by
  iterate 4 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def group12 : SignedGroup := SignedGroup.withCoverage [⟨31389629,447,16,0x336210616c07a203e816280f90c21f00c02024b9,0⟩, ⟨31389629,951,16,0x305d5b45c3e62488c0e078308880906c0200cb9,6⟩, ⟨31389629,958,16,0x6226038fa0783c0c169058a00096e89403024b9,0⟩, ⟨31389629,959,16,0x5b05d3dc1689c0e3e96d078a03e43000803024b9,2⟩] (by
  iterate 4 (apply modeStep (by decide +kernel) (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact noTasks)
def otherCases := SignedGroup.existing [recordCase Lower74Signed.GridCertificate.Packed.ModesG1082431S991.banned, recordCase Lower74Signed.GridCertificate.Packed.ModesG1082431S1022.banned, recordCase Lower74Signed.GridCertificate.Packed.ModesG4329631S958.banned, recordCase Lower74Signed.GridCertificate.Packed.ModesG4357252S831.banned]
def signedGroups : List SignedGroup := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, otherCases]
def extra := signedGroups.flatMap SignedGroup.support
theorem extraProofs : Bans extra := by
  intro p hp
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.1 hp
  exact g.verified p hg
def reuse0 : List Family := [0x2a16c76ca].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma shared0 : Bans (reuse0.flatMap labels) := fromFamilies (src := (bank.getD 46 emptyCut).receipt) (bank.getD 46 emptyCut).valid (by decide +kernel)
def reuse1 : List Family := [0x1300c0d].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma shared1 : Bans (reuse1.flatMap labels) := fromFamilies (src := (bank.getD 32 emptyCut).receipt) (bank.getD 32 emptyCut).valid (by decide +kernel)
def reuse2 : List Family := [0x241e062f2, 0x2e1dc6432, 0x601dc6073].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma shared2 : Bans (reuse2.flatMap labels) := fromFamilies (src := (bank.getD 91 emptyCut).receipt) (bank.getD 91 emptyCut).valid (by decide +kernel)
def known := ((((PackedCheckpoint.coveredPairs ++ extra) ++ reuse0.flatMap labels) ++ reuse1.flatMap labels) ++ reuse2.flatMap labels)
lemma proved : Bans known := (appendBans (appendBans (appendBans (appendBans PackedCheckpoint.certified extraProofs) shared0) shared1) shared2)
end Lower74Signed.GridCertificate.PackedSnapshot

namespace Lower74Assembly.MaskCoverage

def supportsFor (g : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: rest =>
    if p.1 = g then (1 <<< p.2) ||| supportsFor g rest else supportsFor g rest

lemma containsOfBit (g s : Nat) (xs : List (Nat × Nat)) :
    (supportsFor g xs).testBit s = true → (g,s) ∈ xs := by
  induction xs with
  | nil => simp [supportsFor]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    by_cases equal : a = g
    · subst a
      intro bit
      have step : supportsFor g ((g,b) :: xs) = (2 ^ b ||| supportsFor g xs) := by
        simp [supportsFor,Nat.one_shiftLeft]
      rw [step,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
      rcases bit with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)
    · intro bit
      exact List.mem_cons_of_mem _ (ih (by simpa [supportsFor,equal] using bit))

def checkedRow (xs : List (Nat × Nat)) (row : OrbitRow) : Bool :=
  let bits := supportsFor row.gate xs
  row.supports.all bits.testBit

theorem includes (xs : List (Nat × Nat)) (rows : List OrbitRow)
    (ok : rows.all (checkedRow xs) = true) : ∀ p ∈ receipts rows, p ∈ xs := by
  intro p hp
  obtain ⟨row,member,within⟩ := List.mem_flatMap.1 hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 within
  exact containsOfBit row.gate s xs (List.all_eq_true.1 (List.all_eq_true.1 ok row member) s hs)

theorem receiptsChecked (xs : List (Nat × Nat)) (rows : List OrbitRow)
    (ok : rows.all (checkedRow xs) = true) : (receipts rows).all xs.contains = true := by
  apply List.all_eq_true.2
  intro p hp
  exact List.contains_iff_mem.2 (includes xs rows ok p hp)

end Lower74Assembly.MaskCoverage

namespace PaidRows74
open Lower74Assembly Lower74Cuts

def bansAt (limit : Nat) (xs : List (Nat × Nat)) : Prop := ∀ p ∈ xs, liveBan limit p.1 p.2

def confirmsAt (limit : Nat) (src : CutReceipt) (r : Family) : Bool :=
  goes r.cut src r.code && r.supports.all fun s => pays limit r.cut.g s r.cut.s r.cut.n r.cut.b

lemma weakenBans {xs : List (Nat × Nat)} (proof : Bans xs) : bansAt 10 xs := by
  intro p hp k hk t hm
  exact proof p hp k (by omega) t hm

lemma appendBansAt {limit : Nat} {xs ys : List (Nat × Nat)}
    (ha : bansAt limit xs) (hb : bansAt limit ys) : bansAt limit (xs ++ ys) :=
  fun x h => (List.mem_append.1 h).elim (ha x) (hb x)

lemma fromFamiliesAt {limit : Nat} {src : CutReceipt} {rows : List Family}
    (lower : cutBound src.g src.s src.n src.b) (checked : rows.all (confirmsAt limit src) = true) :
    bansAt limit (rows.flatMap labels) := by
  intro p hp
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.1 hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.1 mem
  have h := List.all_eq_true.1 checked r hr
  change (_ && _) = true at h
  rw [Bool.and_eq_true] at h
  exact liveBanOfPaid limit r.cut.g s r.cut.s r.cut.n r.cut.b (List.all_eq_true.1 h.2 s hs) (recover h.1 lower)

end PaidRows74

namespace Lower74Signed.GridCertificate
open Lower74Assembly

noncomputable def tenPart (g s : Nat) (Q : List (Nat × Nat)) (t H ph : Nat) : Bool :=
  letI := machine g s
  topStock E Q 0 10 t (wires g s) H ph

noncomputable def tenPass (g s : Nat) (Q : List (Nat × Nat)) : Bool :=
  (List.range (12 - (wires g s).toFinset.card)).all fun t => !(tenPart g s Q t FF 1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem atTen (g s : Nat) (Q : List (Nat × Nat)) (setup : ready g s = true)
    (legal : pOk 0 Q = true) (refs : referencesValid g s Q) (passed : tenPass g s Q = true) :
    liveBan 10 g s := by
  letI := machine g s
  simp only [ready,Bool.and_eq_true] at setup
  apply liveBanOfSigned 10 g s (wires g s) setup.1.1
  intro k hk t hm
  have size := hm.size.1
  have index : t ∈ List.range (12 - (wires g s).toFinset.card) := List.mem_range.2 (by omega)
  have test : topStock E Q 0 10 t (wires g s) FF 1 = false := by
    simpa only [tenPart,Bool.not_eq_true'] using (List.all_eq_true.1 passed t index)
  exact (excludeExact (E := E) (Q := Q) (Z := 0) (L := 11) (V := wires g s)
    (by simp [E,six]) legal (by omega) (by decide) setup.1.2 setup.2 refs
    ⟨[(FF,1)],ffull,by simpa using test⟩) hm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem atTenEmpty (g s : Nat) (setup : ready g s = true) (passed : tenPass g s [] = true) :
    liveBan 10 g s :=
  atTen g s [] setup (by decide +kernel) (by simp [referencesValid]) passed
end Lower74Signed.GridCertificate

namespace PaidRows74.Bootstrap
open Lower74Cuts Lower74Assembly Table124074
open Lower74Signed
def rows2 : List Family := [0x2a32da351c70b].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban2 : bansAt 10 (rows2.flatMap labels) := fromFamiliesAt (src := ⟨1,1023,32471070,9⟩) Lower74Signed.closedRectangle2 (by decide +kernel)
def rows3 : List Family := [0x7f3aca2624a2160c879070f, 0x3a7c341a479070e].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban3 : bansAt 10 (rows3.flatMap labels) := fromFamiliesAt (src := ⟨4194304,1023,913275,9⟩) Lower74Signed.closedRectangle3 (by decide +kernel)
def rows29 : List Family := [0x532e2646442e707, 0x242cf080442e711, 0xa74242e70e].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban29 : bansAt 10 (rows29.flatMap labels) := fromFamiliesAt (src := ⟨33554400,1023,33554400,10⟩) Lower74Signed.closedRectangle29 (by decide +kernel)
def rows30 : List Family := [0x13c7c34501a546df07, 0x7c1c161a4c2cf0a, 0xa1800346df0f, 0x261c2cf0c, 0x40112d711].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban30 : bansAt 10 (rows30.flatMap labels) := fromFamiliesAt (src := ⟨17318431,1023,33522687,10⟩) Lower74Signed.closedRectangle30 (by decide +kernel)
def rows102 : List Family := [0xfa147db2c].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban102 : bansAt 10 (rows102.flatMap labels) := fromFamiliesAt (src := ⟨8,766,33522687,11⟩) Lower74Signed.closedRectangle102 (by decide +kernel)
def rows103 : List Family := [0x10811a050f].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban103 : bansAt 10 (rows103.flatMap labels) := fromFamiliesAt (src := ⟨1024,987,913275,10⟩) Lower74Signed.closedRectangle103 (by decide +kernel)
def rows114 : List Family := [0x1181d6062e, 0x10c1d2056f].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban114 : bansAt 10 (rows114.flatMap labels) := fromFamiliesAt (src := ⟨1023,507,913275,10⟩) Lower74Signed.closedRectangle114 (by decide +kernel)
def rows117 : List Family := [0xec143e511].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban117 : bansAt 10 (rows117.flatMap labels) := fromFamiliesAt (src := ⟨31775,951,33554400,11⟩) Lower74Signed.closedRectangle117 (by decide +kernel)
def rows124 : List Family := [0xe6e4247db4f].map PaidRows74.FamilyData.familyOf
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma ban124 : bansAt 10 (rows124.flatMap labels) := fromFamiliesAt (src := ⟨31775,767,33522687,11⟩) Lower74Signed.closedRectangle124 (by decide +kernel)
def rectangles := (((((((((Lower74Signed.GridCertificate.PackedSnapshot.known ++ rows2.flatMap labels) ++ rows3.flatMap labels) ++ rows29.flatMap labels) ++ rows30.flatMap labels) ++ rows102.flatMap labels) ++ rows103.flatMap labels) ++ rows114.flatMap labels) ++ rows117.flatMap labels) ++ rows124.flatMap labels)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rectProof : bansAt 10 rectangles := (appendBansAt (appendBansAt (appendBansAt (appendBansAt (appendBansAt (appendBansAt (appendBansAt (appendBansAt (appendBansAt (weakenBans Lower74Signed.GridCertificate.PackedSnapshot.proved) ban2) ban3) ban29) ban30) ban102) ban103) ban114) ban117) ban124)
def direct : List (Nat × Nat) := [(1082431, 990), (1083361, 989), (1113121, 987), (4329631, 862), (4329631, 892), (4329631, 894), (4357252, 827), (4357252, 883), (4357252, 889), (4357252, 891)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten1082431s990 : liveBan 10 1082431 990 := Lower74Signed.GridCertificate.atTenEmpty 1082431 990 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten1083361s989 : liveBan 10 1083361 989 := Lower74Signed.GridCertificate.atTenEmpty 1083361 989 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten1113121s987 : liveBan 10 1113121 987 := Lower74Signed.GridCertificate.atTenEmpty 1113121 987 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4329631s862 : liveBan 10 4329631 862 := Lower74Signed.GridCertificate.atTenEmpty 4329631 862 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4329631s892 : liveBan 10 4329631 892 := Lower74Signed.GridCertificate.atTenEmpty 4329631 892 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4329631s894 : liveBan 10 4329631 894 := Lower74Signed.GridCertificate.atTenEmpty 4329631 894 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4357252s827 : liveBan 10 4357252 827 := Lower74Signed.GridCertificate.atTenEmpty 4357252 827 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4357252s883 : liveBan 10 4357252 883 := Lower74Signed.GridCertificate.atTenEmpty 4357252 883 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4357252s889 : liveBan 10 4357252 889 := Lower74Signed.GridCertificate.atTenEmpty 4357252 889 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma ten4357252s891 : liveBan 10 4357252 891 := Lower74Signed.GridCertificate.atTenEmpty 4357252 891 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma directProof : bansAt 10 direct := by
  intro p hp
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ten1082431s990
  · exact ten1083361s989
  · exact ten1113121s987
  · exact ten4329631s862
  · exact ten4329631s892
  · exact ten4329631s894
  · exact ten4357252s827
  · exact ten4357252s883
  · exact ten4357252s889
  · exact ten4357252s891
theorem tenHead {g s : Nat} {tail : List (Nat × Nat)}
    (setup : GridCertificate.ready g s = true) (checked : GridCertificate.tenPass g s [] = true)
    (rest : bansAt 10 tail) : bansAt 10 ((g,s) :: tail) := by
  intro p hp
  rcases List.mem_cons.1 hp with h | h
  · subst p
    exact GridCertificate.atTenEmpty g s setup checked
  · exact rest p h

def deferredTen : List (Nat × Nat) := [(31775,507), (31775,511), (31775,958), (31775,959), (31775,979), (31775,988), (31775,989), (31775,991), (31775,1015), (31775,1017), (31775,1019), (31775,1021), (31775,1022), (31775,1023), (1082431,950), (1082431,959), (1082431,1015), (1082431,1023), (1083361,991), (1113121,507), (1113121,511), (1113121,991), (1113121,1023), (4329631,511), (4329631,855), (4329631,861), (4329631,893), (4329631,959), (4329631,991), (4329631,1015), (4329631,1020), (4329631,1021), (4329631,1023), (4357252,823), (4357252,830), (4357252,959), (4357252,1015), (4357252,1021), (4357252,1023), (5412005,1015), (5412005,1021), (5412005,1023), (8659231,509), (8659231,511), (8659231,767), (8659231,959), (8659231,991), (8659231,1023), (16236015,446), (16236015,447), (16236015,509), (16236015,511)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem deferredTenChecked : bansAt 10 deferredTen := by
  iterate 52 (apply tenHead (by decide +kernel) (by decide +kernel))
  intro p h
  simp at h

def pool := (rectangles ++ direct) ++ deferredTen
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma allChecked : bansAt 10 pool := appendBansAt (appendBansAt rectProof directProof) deferredTenChecked
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem all760 : MinimalCanonical.exactCases.all pool.contains = true := MaskCoverage.receiptsChecked pool (MinimalCanonical.seedRows.map orbitView) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem lower : ¬ Sol Z0 mask5 target5 11 available := by
  intro sol
  have h := MinimalCanonical.minimumFromCasesAt 10 (fun p hp =>
    allChecked p (List.contains_iff_mem.1 (List.all_eq_true.1 all760 p hp))) sol
  omega
end PaidRows74.Bootstrap

namespace Lower74Assembly
open Table124074 Lower74Cuts
open Lower74Signed

def primaryGate (g : ℕ) : Bool :=
  raw.any (fun a => (a ^^^ mask5 == g) || raw.any (fun b => (op false a b == g) || (op true a b == g)))

lemma stockWithin (g s : ℕ) : ((stock g s).toFinset : Set ℕ) ⊆ insert g available := by
  intro x hx
  rcases List.mem_cons.1 (List.mem_toFinset.1 hx) with rfl | mem
  · exact Or.inl rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.1 mem
    have range := List.mem_range.1 (List.mem_filter.1 hj).1
    have len : primary.length = 10 := rfl
    have small : j < primary.length := by omega
    apply Or.inr
    apply Or.inl
    apply List.mem_toFinset.2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem small]
    exact List.getElem_mem small

theorem freeStarter {g h q : ℕ} (enable : primaryGate g = true)
    (tail : Sol Z0 mask5 target5 q (insert h (insert g available))) :
    Sol Z0 mask5 target5 (q+1) (insert h available) := by
  simp only [primaryGate,List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at enable
  rw [Set.insert_comm] at tail
  obtain ⟨a,ha,neg | ⟨b,hb,band | bor⟩⟩ := enable
  · apply Sol.un (a := a) (Or.inr (raw_mem.2 ha)); simpa only [neg] using tail
  · apply Sol.bi (d := false) (Or.inr (raw_mem.2 ha)) (Or.inr (raw_mem.2 hb)) (al0 false a b)
    simpa only [band] using tail
  · apply Sol.bi (d := true) (Or.inr (raw_mem.2 ha)) (Or.inr (raw_mem.2 hb)) (al0 true a b)
    simpa only [bor] using tail

end Lower74Assembly

namespace Lower74Assembly
open Table124074 Lower74Cuts
open Lower74Signed

def bannedRound (B : List ℕ) : Bool :=
  B.all (fun h => relabelBits reverseCells (encodeTable h) == h)

theorem signedSecondWithConstants {g s h q : ℕ} {base : List ℕ}
    (first : primaryGate g = true) (fit : signedFits g s base = true)
    (roundTrip : relabelBits reverseCells (encodeTable h) = h)
    (known : blockedAt 11 h) (small : q ≤ 10) :
    ¬ Lower74Signed.Sol Lower74Signed.Z0 (Lower74Signed.mz 0) (Lower74Signed.tz 0) q
        (Lower74Signed.C (Lower74Signed.mz 0) (insert (encodeTable h) base.toFinset : Finset ℕ)) := by
  intro run
  apply known
  refine (freeStarter (h := h) (q := q) first ?_).mono (by omega) Set.Subset.rfl
  simp only [signedFits,Bool.and_eq_true,beq_iff_eq] at fit
  have rM : relabelBits reverseCells (Lower74Signed.mz 0) = mask5 := by rw [←encodedMask]; exact maskRound
  have rT : relabelBits reverseCells (Lower74Signed.tz 0) = target5 := by rw [←encodedTarget]; exact targetRound
  have back := relabel_solution reverseCells run (U := insert h (insert g available)) (by
    rintro x (bank | const)
    · rcases Finset.mem_insert.1 bank with rfl | hv
      · exact Or.inl roundTrip
      · have repr : x ∈ (stock g s).toFinset.image encodeTable := by rw [fit.2]; exact hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.1 repr
        have hback := beq_iff_eq.1 (List.all_eq_true.1 fit.1 u (List.mem_toFinset.1 hu))
        rw [hback]
        exact Or.inr (stockWithin g s hu)
    · rcases (show x = 0 ∨ x = Lower74Signed.mz 0 by simpa using const) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (by simp [relabel_zero])))
      · exact Or.inr (Or.inr (Or.inr (by simp [rM]))) )
  rwa [rM,rT] at back

end Lower74Assembly

namespace Lower74Assembly
open Table124074

def startersSeparate (B base : List ℕ) : Bool := B.all (fun h => !base.contains (encodeTable h))

theorem signedReserve {g s : ℕ} {base B : List ℕ}
    (first : primaryGate g = true) (fit : signedFits g s base = true)
    (rounds : bannedRound B = true) (separate : startersSeparate B base = true)
    (known : ∀ h ∈ B, blockedAt 11 h) :
    Lower74Signed.BlockedSearch.Reserve (B.map encodeTable) (Lower74Signed.mz 0)
      (Lower74Signed.tz 0) 11 base.toFinset := by
  apply Lower74Signed.BlockedSearch.root (k := 10)
  · intro big mem q small
    obtain ⟨h,hh,rfl⟩ := List.mem_map.1 mem
    exact signedSecondWithConstants first fit (beq_iff_eq.1 (List.all_eq_true.1 rounds h hh)) (known h hh) small
  · intro big mem
    obtain ⟨h,hh,rfl⟩ := List.mem_map.1 mem
    have hs := List.all_eq_true.1 separate h hh
    simpa using hs

end Lower74Assembly

namespace Lower74Assembly
open Table124074
open Lower74Signed

def starterCases (roots : List ℕ) (rows : List RuleRow) : List (ℕ × ℕ) :=
  receipts ((rows.filter (fun r => roots.contains r.gate)).map orbitView)

def starterWords (roots : List ℕ) (moves : List Route) : List ℕ :=
  (moves.filter (fun r => roots.contains r.canonical)).map Route.gate

theorem starterBans (limit : ℕ) {roots : List ℕ} {changes : List Change} {rows : List RuleRow} {moves : List Route}
    (hs : ∀ r ∈ rows, ruleClaims changes r = true ∧ allSupports r = true)
    (routes : moves.all (routeFits changes (rows.map orbitView)) = true)
    (prior : ¬ Sol Z0 mask5 target5 limit available)
    (cases : ∀ p ∈ starterCases roots rows, liveBan limit p.1 p.2) :
    ∀ g ∈ starterWords roots moves, blockedAt limit g := by
  intro g mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 mem
  obtain ⟨member,chosen⟩ := List.mem_filter.1 hr
  have checked := List.all_eq_true.1 routes r member
  simp only [routeFits,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨v,hv,gate⟩,fit⟩ := checked
  obtain ⟨row,where_,rfl⟩ := List.mem_map.1 hv
  apply transferFirst limit fit
  change row.gate = r.canonical at gate
  rw [←gate]
  have ok := hs row where_
  apply blockedByRules limit prior changes row ok.1 ok.2
  intro s sh
  apply cases (row.gate,s)
  apply List.mem_flatMap.2
  refine ⟨orbitView row,List.mem_map.2 ⟨row,List.mem_filter.2 ⟨where_,?_⟩,rfl⟩,?_⟩
  · simpa only [gate] using chosen
  · exact List.mem_map.2 ⟨s,sh,rfl⟩

end Lower74Assembly

namespace Lower74Assembly.StarterBank
open Table124074
open Lower74Signed
open Lower74Assembly.MinimalCanonical

def roots : List ℕ := [1,2,4,8,1023,1024,4096,1047552,1048575,4194304,12988812,31389629,32641156]
def cases := starterCases roots seedRows
def words : List ℕ := [1,2,4,8,16,32,64,128,256,512,1023,1024,2048,4096,8192,16384,32768,
  65536,131072,262144,524288,1047552,1048575,1048576,2097152,3247203,4194304,8388608,12988812,
  16777216,21648020,25977624,29224827,31389629,32472030,32505887,32506848,32538623,32641156,33522687]

theorem blocked (prior : ¬ Sol Z0 mask5 target5 11 available)
    (receipts : ∀ p ∈ cases, liveBan 11 p.1 p.2) : ∀ g ∈ words, blockedAt 11 g := by
  rw [show words = starterWords roots seedRoutes by decide +kernel]
  exact starterBans 11 seedRowsChecked seedRoutesChecked prior receipts

end Lower74Assembly.StarterBank

namespace Lower74Assembly.StarterBank
open Table124074

set_option maxRecDepth 200000 in
def index : Lower74Signed.BlockedSearch.Index := ⟨[0x2000100008000400020001000080004000200000000000000000000000000000000000003fe,
  0x7fff80200802008020080200802008020080200802008000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000200010000800040002000100008000400000000000000000000000000000000000ff800,
  0xffff000000401004010040100401004010040100401004010000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fffe0000000000802008020080200802008020080200802008020000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fffc00000000000001004010040100401004010040100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80004000200010000800040002000100008000000000000000000000000000000003fe00000,
  0x100008000400020001000080004000200010000000000000000000000000000000ff80000000,
  0x7fff8000000000000000002008020080200802008020080200802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffff00000000000000000000004010040100401004010040100401004010040100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xffff7fffbfffdfffeffff7fff87e1f87e1f87e1f87e1f87e1f87e1f87e1f87e1f8001e000f00078003c001e000f00078003c001e000000000000000000000000000000ffbfeffbfe,
  0x2000100008000400020001000080004000200000000000000000000000000003fe0000000000,
  0x4000200010000800040002000100008000400000000000000000000000000ff8000000000000,
  0x80004000200010000800040002000100008000000000000000000000003fe000000000000000,
  0x100008000400020001000080004000200010000000000000000000000ff800000000000000000,
  0x1fffe000000000000000000000000008020080200802008020080200802008020080200000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000100008000400020001000080004000200000000000000000003fe00000000000000000000,
  0x4000200010000800040002000100008000400000000000000000ff80000000000000000000000,
  0x80004000200010000800040002000100008000000000000003fe0000000000000000000000000,
  0x3fffc0000000000000000000000000000010040100401004010040100401004010040100400000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100008000400020001000080004000200010000000000000ff8000000000000000000000000000,
  0x3fffdfffe0000000000000000000000000180601806018060180601806018060180601806001fe00ff007f803fc01fe00ff007f803fc01fe00000000000ffbfeffbfeffbfeffbfe0000000000,
  0x3fffdfffeffff7fffbfffdfffeffff7fff9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f81ffe0fff07ff83ffc1ffe0fff07ff83ffc1ffe0000000000ffbfeffbfeffbfeffbfeffbfeffbfe,
  0x2000100008000400020001000080004000200000000003fe000000000000000000000000000000,
  0x4000200010000800040002000100008000400000000ff800000000000000000000000000000000,
  0x3fffc000000007fff81204812048120481204812048120481204812048666a3335199a8ccd4666a3335199a8ccd4666a00000ffbfe00000ffbfe00000ffbfe003fe003fe,
  0x7fff800000000000000000000000000000000020080200802008020080200802008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x80004000200010000800040002000100008000003fe00000000000000000000000000000000000,
  0x7fffbfffc000000007fff800000000ffff0000324c9324c9324c9324c9324c9324c9324c9324c90899444ca226511328899444ca2265113288994003fe00000003fe00000ffbfe00000ff800ff800,
  0x100008000400020001000080004000200010000ff80000000000000000000000000000000000000,
  0x7fff80001fffeffff000000001fffe000000002c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b2118948c4a46252312918948c4a4625231291894ff80000000ffbfe00000003fe00000ff800ff800,
  0x3fffdfffeffff7fff80001fffeffff00001ec7b1ec7b1ec7b1ec7b1ec7b1ec7b1ec7b1ec7b19100c8806440322019100c8806440322019100ffbfe00000ff80000000ff800000000000000000,
  0x3fffdfffeffff7fffbfffdfffeffff7fff9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9f76afbb57ddabeed5f76afbb57ddabeed5f76affbfeffbfeff800ffbfeff800ffbfe003fe003fe,
  0x7fffbfffdfffeffff7fffbfffdfffeffff00003fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcff1bbb6dddb6eedb776dbbb6dddb6eedb776dbbb6ffbfe003feffbfe003feffbfe003feff800ffbfe,
  0x7fffbfffdfffeffff7fff80001fffeffff7fffbeefbbeefbbeefbbeefbbeefbbeefbbeefbbeefb9dddceeee77773bbb9dddceeee77773bbb9dddcffbfeff800ffbfeff800ffbfeff800ffbfeff800,
  0x7fff8000000000000000000001fffeffff7fffa0e83a0e83a0e83a0e83a0e83a0e83a0e83a0e839e006f0037801bc00de006f0037801bc00de006ffbfeffbfe0000000000000000000000000ffbfe,
  0x7fff800000000ffff7fffbfffc0000000000002709c2709c2709c2709c2709c2709c2709c2709c1e018f00c78063c031e018f00c78063c031e018ffbfeffbfe00000000000000000000ffbfe00000,
  0x7fff80001fffeffff7fffbfffdfffeffff7fffafebfafebfafebfafebfafebfafebfafebfafebf9e1fef0ff787fbc3fde1fef0ff787fbc3fde1feffbfeffbfe0000000000ffbfeffbfeffbfeffbfe,
  0x7fff800000000000000000000000000000000020080200802008020080200802008020080200801e894f44a7a253d129e894f44a7a253d129e894ffbfeffbfe003fe00000003fe00000ff800ff800,
  0x7fffbfffc0000ffff7fffbfffdfffeffff7fffb7edfb7edfb7edfb7edfb7edfb7edfb7edfb7edf9fe1eff0f7f87bfc3dfe1eff0f7f87bfc3dfe1effbfeffbfeffbfeffbfe0000000000ffbfeffbfe],0x8000800000008000000000100000020000000000000800000000000000200000000044004010000000004204020002200000000000040000001400000040000100000000002000000000008000000400000400000004000c800020010000000900000000000000202000000800041000000000040000000000000000000000⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem indexWords : index.words = words.map encodeTable := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem roundWords : bannedRound words = true := by decide +kernel

end Lower74Assembly.StarterBank

namespace Lower74Signed.BlockedSearch
open Lower74Assembly
variable [Config]
noncomputable def topStock (B : Index) (E Q : List (ℕ × ℕ)) (Z K t : ℕ) (V : List ℕ) (H ph : ℕ) : Bool :=
  let v := exactWireList E Q Z V
  BlockedSearch.topC B (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K H ph K t
    (pL (Q.map fun e => 16 + (K - e.2)) - sumc v) v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma excludeExact (B : Index) {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {V : List ℕ}
    (hE6 : ∀ e ∈ E, e ∈ six) (hp : pOk Z Q = true) (hk : k < L) (hL : L ≤ 16)
    (inside : V.all (fun v => (rawL E).any (fun w => v == (w &&& mz Z))) = true)
    (prim : rawP.all (fun w => let v := w &&& mz Z; v == 0 || v == mz Z || V.contains v) = true)
    (hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) V.toFinset)))
    (guard : Reserve B.words (mz Z) (tz Z) (L-1) V.toFinset)
    (tests : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, topStock B E Q Z (L-1) t V p.1 p.2 = false) :
    ¬ Min Z0 (mz Z) (tz Z) k t V.toFinset := by
  classical
  intro hm
  let S := V.toFinset
  change Min Z0 (mz Z) (tz Z) k t S at hm
  have hl := hm.1
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h eq => by rw [eq, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    obtain ⟨w, hw, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 inside x (List.mem_toFinset.1 hx))
    exact ⟨w, hw, beq_iff_eq.1 he⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  obtain ⟨M,hMf,hchk⟩ := tests
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have veq : exactWireList E Q Z V = v := by
    apply List.filter_congr
    intro w _
    simp [S, List.contains_iff_mem, Bool.eq_iff_iff]
  have all : ∀ p ∈ M, BlockedSearch.topC B (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p h
    simpa only [topStock, veq] using hchk p h
  refine BlockedSearch.topC_sound X B (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod guard (by omega) hl ?_
  intro q hq trial
  apply hm.2 q hq (trial.mono le_rfl ?_)
  rw [rIdx_WZ]
  rintro x ((hx | hx) | hx)
  · obtain ⟨w, hw, rfl⟩ := hx
    have h := List.all_eq_true.1 prim w (by simpa [rawL] using hw)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with ((h | h) | h)
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
    · exact Or.inl (List.mem_toFinset.2 h)
  · exact Or.inl hx
  · exact Or.inr hx
open GridCertificate
noncomputable def guardedPart (B : Index) (g s : Nat) (Q : List (Nat × Nat)) (t H ph : Nat) : Bool :=
  letI := machine g s
  topStock B E Q 0 11 t (wires g s) H ph
end Lower74Signed.BlockedSearch

namespace Lower74Signed.GridCertificate
open Lower74Assembly

def passesMode (f : Nat → Nat → Bool) : Prop :=
  ∃ M : List (Nat × Nat), mFull M = true ∧ ∀ p ∈ M, f p.1 p.2 = false

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma mixedCase (B : BlockedSearch.Index) (g s : Nat) (Q : List (Nat × Nat))
    (readyG : ready g s = true) (legal : pOk 0 Q = true) (refs : referencesValid g s Q)
    (reserve : BlockedSearch.Reserve B.words (mz 0) (tz 0) 11 (wires g s).toFinset)
    (tests : ∀ t < 13 - (wires g s).toFinset.card,
      passesMode (constrainedPart g s Q t) ∨ passesMode (BlockedSearch.guardedPart B g s Q t)) :
    liveBan 11 g s := by
  letI := machine g s
  simp only [ready,Bool.and_eq_true] at readyG
  apply liveBanOfSigned 11 g s (wires g s) readyG.1.1
  intro k hk t hm
  have size := hm.size.1
  rcases tests t (by omega) with unguarded | guarded
  · exact (excludeExact (E := E) (Q := Q) (Z := 0) (L := 12) (V := wires g s)
      (by simp [E,six]) legal (by omega) (by decide) readyG.1.2 readyG.2 refs unguarded) hm
  · exact (BlockedSearch.excludeExact B (E := E) (Q := Q) (Z := 0) (L := 12) (V := wires g s)
      (by simp [E,six]) legal (by omega) (by decide) readyG.1.2 readyG.2 refs reserve guarded) hm
end Lower74Signed.GridCertificate

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly Table124074

def routedSector (code : Nat) : Nat × Nat :=
  if code = 0 then (FF,1) else if code = 1 then (0,1) else (gateStripe (code / 128) (code % 128),0)

def routedPlan (sectors : List (List Nat)) (t : Nat) : List (Nat × Nat) :=
  (sectors.getD t []).map routedSector

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.MaskCoverage
theorem startersChecked (xs : List (Nat × Nat)) (roots : List Nat) (rows : List RuleRow)
    (ok : ((rows.filter (fun r => roots.contains r.gate)).map orbitView).all (checkedRow xs) = true) :
    (starterCases roots rows).all xs.contains = true := receiptsChecked xs _ ok

end Lower74Assembly.MaskCoverage

namespace Lower74Assembly.StarterBank
open PaidRows74
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seedCoverage : cases.all Lower74Signed.GridCertificate.PackedSnapshot.known.contains = true := MaskCoverage.startersChecked Lower74Signed.GridCertificate.PackedSnapshot.known roots MinimalCanonical.seedRows (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem credited : ∀ b ∈ words, blockedAt 11 b := by
  apply blocked Bootstrap.lower
  intro p hp
  exact Lower74Signed.GridCertificate.PackedSnapshot.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 seedCoverage p hp))
end Lower74Assembly.StarterBank

namespace Lower74Assembly.Tiered
open Table124074
open Lower74Signed.BlockedSearch
open Lower74Signed

structure Layer where
  words : List Nat
  index : Index
  encoded : index.words = words.map encodeTable
  valid : bannedRound words = true

def Known (a : Layer) : Prop := ∀ h ∈ a.words, blockedAt 11 h

def combine (a b : Layer) (fingerprint : Nat) : Layer where
  words := a.words ++ b.words
  index := ⟨a.index.words ++ b.index.words,fingerprint⟩
  encoded := by simp only [List.map_append,a.encoded,b.encoded]
  valid := by simpa only [bannedRound,List.all_append,Bool.and_eq_true] using And.intro a.valid b.valid

theorem combineKnown {a b : Layer} {fp : Nat} (ha : Known a) (hb : Known b) : Known (combine a b fp) := by
  intro x hx
  exact (List.mem_append.1 hx).elim (ha x) (hb x)

def familyCases (g : Nat) := starterCases [g] MinimalCanonical.seedRows

theorem familyKnown {g : Nat} (a : Layer)
    (check : a.words = starterWords [g] MinimalCanonical.seedRoutes)
    (prior : ¬ Sol Z0 mask5 target5 11 available)
    (proofs : ∀ p ∈ familyCases g, liveBan 11 p.1 p.2) : Known a := by
  intro h hh
  rw [check] at hh
  exact starterBans 11 MinimalCanonical.seedRowsChecked MinimalCanonical.seedRoutesChecked prior proofs h hh

theorem initial (a : Layer) {g s : Nat} {base : List Nat}
    (first : primaryGate g = true) (fits : signedFits g s base = true)
    (apart : a.index.words.all (fun x => !base.contains x) = true) (proven : Known a) :
    Reserve a.index.words (Lower74Signed.mz 0) (Lower74Signed.tz 0) 11 base.toFinset := by
  rw [a.encoded] at apart ⊢
  apply signedReserve first fits a.valid _ proven
  apply List.all_eq_true.2
  intro h hh
  exact List.all_eq_true.1 apart _ (List.mem_map.2 ⟨h,hh,rfl⟩)

end Lower74Assembly.Tiered

namespace Lower74Assembly.Tiered
open Table124074
open Lower74Signed.BlockedSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def stage0 : Layer := ⟨StarterBank.words,StarterBank.index,by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff1 : Layer := ⟨[5412005, 6494406, 32537600, 33521664],⟨[0x7fff800000000000000003fffc000000000000210842108421084210842108421084210842108402ab6155b0aad8556c2ab6155b0aad8556c2ab600000003fe003fe003fe003fe003feff800ffbfe,0x7fff8000000000000000000000000000007fffa0280a0280a0280a0280a0280a0280a0280a028084cdc266e1337099b84cdc266e1337099b84cdc00000ff800003feff800003feff800ffbfeff800,0x7fff80001fffe0000000000000000000000000280a0280a0280a0280a0280a0280a0280a0280a01e1e0f0f078783c3c1e1e0f0f078783c3c1e1e0ffbfeffbfe0000000000ffbfeffbfe0000000000,0x7fffbfffc00000000000000000000000000000300c0300c0300c0300c0300c0300c0300c0300c01fe00ff007f803fc01fe00ff007f803fc01fe00ffbfeffbfeffbfeffbfe00000000000000000000],0⟩,by decide +kernel,by decide +kernel⟩
def stage1 : Layer := combine stage0 diff1 0x8000800000008000000000100000020000000000000800000000000000200000000044404010000000004204020002200000000000040000001400000040000100000000002000000000008000000400000400000004000c800020010000000900000000000000202000000800041000005000040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add1 (earlier : Known stage0) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 5412005, liveBan 11 p.1 p.2) : Known stage1 :=
  combineKnown earlier (familyKnown diff1 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff2 : Layer := ⟨[16236015, 24895223, 33553439, 33554400],⟨[0x7fffbfffc000000007fffbfffc0000ffff7fffb36cdb36cdb36cdb36cdb36cdb36cdb36cdb36cd8effe77ff3bff9dffceffe77ff3bff9dffceffe003feffbfe003feffbfeffbfeffbfeffbfeffbfe,0x7fff80001fffeffff00003fffdfffe00007fffadab6adab6adab6adab6adab6adab6adab6adab697efebf7f5fbfafdfd7efebf7f5fbfafdfd7efeff800ffbfeffbfeffbfe003feffbfeffbfeffbfe,0x7fffbfffdfffe0000000000001fffeffff7fffb8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee39ffe6fff37ff9bffcdffe6fff37ff9bffcdffe6ffbfeffbfeffbfeffbfeffbfeffbfe00000ffbfe,0x7fffbfffdfffeffff7fffbfffc0000000000003f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc3f0fc1fff8fffc7ffe3fff1fff8fffc7ffe3fff1fff8ffbfeffbfeffbfeffbfeffbfeffbfeffbfe00000],0⟩,by decide +kernel,by decide +kernel⟩
def stage2 : Layer := combine stage1 diff2 0x8000820000008000000002100000020000000000000820000000000000200000000044404010000000004204020002200000000000040000001400000040000100000000002000000000008000000400000400000004000c800020810000000900000000000000202000000800041000005000040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add2 (earlier : Known stage1) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 16236015, liveBan 11 p.1 p.2) : Known stage2 :=
  combineKnown earlier (familyKnown diff2 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff3 : Layer := ⟨[1083361, 2164831, 9412872, 17333776],⟨[0xffff7fffbfffc0000000000000701c0701c0701c0701c0701c0701c0701c0701c0223a111d088e84474223a111d088e84474223a00000003fe00000003fe00000003feffbfe003fe,0x1fffeffff7fff80e0380e0380e0380e0380e0380e0380e0380e038444e222711138889c444e222711138889c444e00000ff80000000ff80000000ff800003feffbfe,0x3fffc000000007fff800000000ffff0000124491244912449124491244912449124491244909f004f8027c013e009f004f8027c013e009f00003fe00000ffbfeffbfeff800000000000000000,0x1fffeffff000000001fffe000000000c8320c8320c8320c8320c8320c8320c8320c832111e088f04478223c111e088f04478223c111e0ff80000000ff80000000ffbfeffbfe0000000000],0⟩,by decide +kernel,by decide +kernel⟩
def stage3 : Layer := combine stage2 diff3 0x8000820000008000000002100000120000000000000820000000000020200000000044404010200000004204020002200000000000040000001400000040000100000000002000000000008000000400000400000004000c800020810000000900000000000000a02000000800041000005000040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add3 (earlier : Known stage2) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 1083361, liveBan 11 p.1 p.2) : Known stage3 :=
  combineKnown earlier (familyKnown diff3 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff4 : Layer := ⟨[1082431, 2165730, 8682760, 17809936],⟨[0x3fffdfffeffff7fff81e0781e0781e0781e0781e0781e0781e0781e0782226111308898444c2226111308898444c222600000003fe00000003fe00000003fe00000ffbfe,0xffff7fffbfffc000000007fff8721c8721c8721c8721c8721c8721c8721c8721c84458222c1116088b04458222c1116088b0445800000ff80000000ff80000000ff800ffbfe00000,0x3fffdfffe00007fff800000000ffff00001a4691a4691a4691a4691a4691a4691a4691a469081e040f02078103c081e040f02078103c081e0003fe000000000000000ffbfeffbfe0000000000,0x3fffdfffeffff000000001fffe000000001c8721c8721c8721c8721c8721c8721c8721c87211e008f00478023c011e008f00478023c011e00ff80000000ffbfeffbfe00000000000000000000],0⟩,by decide +kernel,by decide +kernel⟩
def stage4 : Layer := combine stage3 diff4 0x8000820000008000000002100000124000000000000820000000000020200000000444404010200000004204020002600000000000040000001400000140000100000000002000000000008000000400000400000004000c800020810000000900000000000000a02000000800041000005000040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add4 (earlier : Known stage3) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 1082431, liveBan 11 p.1 p.2) : Known stage4 :=
  combineKnown earlier (familyKnown diff4 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff5 : Layer := ⟨[31775, 32736, 1015839, 1016800, 9741609, 10824010, 18400817, 19483218],⟨[0x1fffe0000000000001fffeffff7fff88e2388e2388e2388e2388e2388e2388e2388e23801e600f30079803cc01e600f30079803cc01e600000000000000000000ffbfeffbfe00000ffbfe,0x1fffeffff7fffbfffc0000000000000f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c001f800fc007e003f001f800fc007e003f001f800000000000000000000ffbfeffbfeffbfe00000,0x3fffc00000000000000001fffeffff7fff90e4390e4390e4390e4390e4390e4390e4390e4381e060f03078183c0c1e060f03078183c0c1e060000000000ffbfeffbfe000000000000000ffbfe,0x3fffc0000ffff7fffbfffc0000000000001705c1705c1705c1705c1705c1705c1705c1705c01e180f0c078603c301e180f0c078603c301e180000000000ffbfeffbfe0000000000ffbfe00000,0x3fffc000000007fffbfffc0000ffff00001344d1344d1344d1344d1344d1344d1344d1344d0a322519128c894644a322519128c894644a322003fe003fe00000003feff800003fe00000003fe,0x3fffc000000007fff800000000ffff7fff92649926499264992649926499264992649926498c54862a4315218a90c54862a4315218a90c548003feff80000000ff800ff800ff800003fe00000,0x1fffeffff00003fffdfffe000000000d8360d8360d8360d8360d8360d8360d8360d8361322299114c88a6445322299114c88a64453222ff800003feff800003fe00000003fe00000003fe,0x1fffeffff000000001fffe00007fff8ca328ca328ca328ca328ca328ca328ca328ca3295448aa2455122a8915448aa2455122a8915448ff800ff800ff800ff80000000ff800003fe00000],0⟩,by decide +kernel,by decide +kernel⟩
def stage5 : Layer := combine stage4 diff5 0x8000820001008000000002100000124008000000000820002000000020200000000444424010200000004204020002600000000000040000001400000140000100000000002000000000008000000400000400000004000c800020810040000900000000000008a02200000800041000005080040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add5 (earlier : Known stage4) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 31775, liveBan 11 p.1 p.2) : Known stage5 :=
  combineKnown earlier (familyKnown diff5 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff6 : Layer := ⟨[1113121, 2065441, 2194498, 3115074],⟨[0x1fffe000000003fffc0000000000000902409024090240902409024090240902409024023e211f108f8847c423e211f108f8847c423e200000003fe00000003feffbfeffbfe00000003fe,0x3fffc0000000000003fffc000000000000110441104411044110441104411044110441104403e221f110f8887c443e221f110f8887c443e2200000003feffbfeffbfe00000003fe00000003fe,0x1fffe0000000000000000000007fff8822088220882208822088220882208822088220845e822f4117a08bd045e822f4117a08bd045e800000ff80000000ff800ffbfeffbfe003fe00000,0x3fffc00000000000000000000000007fff902409024090240902409024090240902409024085e482f2417920bc905e482f2417920bc905e4800000ff800ffbfeffbfe00000ff800003fe00000],0⟩,by decide +kernel,by decide +kernel⟩
def stage6 : Layer := combine stage5 diff6 0x8000820001008000080002100000124008000000000820002000000020200000000444424010200000004204020002600000000000040000001400000140000100000000002000000000008000000400000400800004000c800020810040000900000000000008a02200000800841000007080040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add6 (earlier : Known stage5) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 1113121, liveBan 11 p.1 p.2) : Known stage6 :=
  combineKnown earlier (familyKnown diff6 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff7 : Layer := ⟨[8659231, 8659944, 17318431, 17318896],⟨[0x3fffc000000007fff80001fffeffff7fff92e4b92e4b92e4b92e4b92e4b92e4b92e4b92e4b88106408320419020c8106408320419020c8106003fe000000000000000ff8000000000000ffbfe,0x3fffc0000ffff7fffbfffc0000ffff00001745d1745d1745d1745d1745d1745d1745d1745d08118408c2046102308118408c2046102308118003fe000000000000000ff80000000ffbfe00000,0x1fffeffff000000001fffeffff7fff8ce338ce338ce338ce338ce338ce338ce338ce339100688034401a200d100688034401a200d1006ff80000000ff80000000000000000000000ffbfe,0x1fffeffff7fffbfffdfffe000000000f83e0f83e0f83e0f83e0f83e0f83e0f83e0f83e11018880c4406220311018880c4406220311018ff80000000ff800000000000000000ffbfe00000],0⟩,by decide +kernel,by decide +kernel⟩
def stage7 : Layer := combine stage6 diff7 0x8000820001008000080002100100124008000000000820002000001020200000000444424010200000004204020002600000000000040000001400000140000100000000002000000000108000000400000400800004000c800020810040000900000000001008a02200000800841000007080040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add7 (earlier : Known stage6) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 8659231, liveBan 11 p.1 p.2) : Known stage7 :=
  combineKnown earlier (familyKnown diff7 (by decide +kernel) lower closed)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def diff8 : Layer := ⟨[4329631, 4330468, 32776456, 33047056],⟨[0x7fff8000000000000000000001fffeffff7fffa0e83a0e83a0e83a0e83a0e83a0e83a0e83a0e8380896044b02258112c0896044b02258112c08960000000000003fe00000003fe00000ff800ffbfe,0x7fff800000000ffff7fffbfffc0000000000002709c2709c2709c2709c2709c2709c2709c2709c0089c044e022701138089c044e022701138089c0000000000003fe00000003fe00000ffbfeff800,0x7fffbfffc000000007fff800000000ffff0000324c9324c9324c9324c9324c9324c9324c9324c91e100f08078403c201e100f08078403c201e100ffbfeffbfe0000000000ff800000000000000000,0x7fff80001fffeffff000000001fffe000000002c8b22c8b22c8b22c8b22c8b22c8b22c8b22c8b21f000f8007c003e001f000f8007c003e001f000ffbfeffbfeff8000000000000000000000000000],0⟩,by decide +kernel,by decide +kernel⟩
def stage8 : Layer := combine stage7 diff8 0x8000820001008000080002100104124008000000000820002000001020200000000444424010200000004204020002600000000000040000041400000140000100000000002000000000108800000400000400800004000c800020810050000900000000001008a02200000800841000007080040000000000000000020000
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem add8 (earlier : Known stage7) (lower : ¬ Lower74Signed.Sol Lower74Signed.Z0 mask5 target5 11 available) (closed : ∀ p ∈ familyCases 4329631, liveBan 11 p.1 p.2) : Known stage8 :=
  combineKnown earlier (familyKnown diff8 (by decide +kernel) lower closed)
end Lower74Assembly.Tiered

namespace Lower74Assembly.ScopedSwap
open Lower74Cuts Lower74Signed Table124074
open Lower74Signed.GridCertificate Lower74Signed.BlockedSearch

def coversStock (g a : Nat) (kept : List Nat) (clash : List (Nat × Nat)) : Bool :=
  (List.range 1024).all fun s =>
    !(stock g s).all (fun w => (stock g a).contains w) || kept.contains s ||
      clash.any (fun p => clashes g s p.1 p.2)

theorem restrictStock {g a limit : Nat} {kept : List Nat} {clash : List (Nat × Nat)}
    (prior : ¬ Sol Z0 mask5 target5 limit available) (bounded : g &&& mask5 = g)
    (tests : coversStock g a kept clash = true)
    (cases : ∀ u ∈ kept, liveBan limit g u) :
    ¬ Sol Z0 mask5 target5 limit (C mask5 ((stock g a).toFinset : Set Nat)) := by
  apply restrictedLive limit g prior bounded
  · rintro x (mem | hc)
    · exact stockWithin g a mem
    · exact Or.inr (Or.inr hc)
  · intro x hx
    exact Or.inr hx
  · intro u range sub zero full
    have inside : (stock g u).all (fun w => (stock g a).contains w) = true := by
      apply List.all_eq_true.2
      intro w hw
      have mem := List.mem_toFinset.2 hw
      rcases sub mem with good | hc
      · exact List.contains_iff_mem.2 (List.mem_toFinset.1 good)
      · rcases (show w=0 ∨ w=mask5 by simpa using hc) with rfl | rfl
        · exact (zero mem).elim
        · exact (full mem).elim
    have ok := List.all_eq_true.1 tests u (List.mem_range.2 range)
    simp only [inside,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem,
      List.any_eq_true] at ok
    rcases ok with kept | ⟨p,_,cl⟩
    · exact cases u kept
    · exact liveBanOfClash limit g u p.1 p.2 cl

lemma moveStock {p : List (Nat × Nat)} {m n T U k : Nat} {A D : List Nat}
    (mask : relabelBits p m = n) (label : relabelBits p T = U)
    (fit : A.all (fun w => D.contains (relabelBits p w)) = true)
    (sol : Sol Z0 m T k (C m (A.toFinset : Set Nat))) :
    Sol Z0 n U k (C n (D.toFinset : Set Nat)) := by
  have mapped := relabel_solution p sol (U := C n (D.toFinset : Set Nat)) (by
    rintro w (hw | hc)
    · apply Or.inl
      exact List.mem_toFinset.2 (List.contains_iff_mem.1
        (List.all_eq_true.1 fit w (List.mem_toFinset.1 hw)))
    · rcases (show w=0 ∨ w=m by simpa using hc) with rfl | rfl
      · exact Or.inr (by simp [relabel_zero])
      · exact Or.inr (by simp [mask]))
  rwa [mask,label] at mapped

theorem safer {a b : List Nat} {m T k : Nat} {S : Finset Nat}
    (ha : Reserve a m T k S) (hb : Reserve b m T k S) : Reserve (a ++ b) m T k S := by
  constructor
  · intro w hw
    exact (List.mem_append.1 hw).elim (ha.free w) (hb.free w)
  · intro w hw
    exact (List.mem_append.1 hw).elim (ha.seen w) (hb.seen w)

structure Rule where
  gate : Nat
  support : Nat
  word : Nat
  rootGate : Nat
  upper : Nat
  change : Nat
  kind : Nat
  left : Nat
  right : Nat
  kept : List Nat
  clashes : List (Nat × Nat)

def Rule.shift (d : Rule) := (MinimalCanonical.orbitTransforms.getD d.change ⟨[],[]⟩).forward
def Rule.image (d : Rule) := relabelBits d.shift d.gate
def Rule.bank (d : Rule) := stock d.rootGate d.upper
def Rule.a (d : Rule) := primary.getD d.left 0
def Rule.b (d : Rule) := primary.getD d.right 0
def Rule.made (d : Rule) := if d.kind = 0 then d.a ^^^ mask5 else op (d.kind == 2) d.a d.b
def Rule.raw (d : Rule) := d.word :: stock d.gate d.support
def Rule.coded (d : Rule) := encodeTable d.word :: wires d.gate d.support

def Rule.Valid (d : Rule) : Prop :=
  d.rootGate &&& mask5 = d.rootGate ∧ coversStock d.rootGate d.upper d.kept d.clashes = true ∧
  relabelBits d.shift mask5 = mask5 ∧ relabelBits d.shift target5 = target5 ∧
  d.coded.all (fun w => d.raw.contains (relabelBits reverseCells w)) = true ∧
  d.raw.all (fun w => (d.image :: d.bank).contains (relabelBits d.shift w)) = true ∧
  d.a ∈ d.bank.toFinset ∧ d.b ∈ d.bank.toFinset ∧ d.made = d.image ∧
  encodeTable d.word ∉ (wires d.gate d.support).toFinset

instance (d : Rule) : Decidable d.Valid := by unfold Rule.Valid; infer_instance

theorem constrained (d : Rule) (lower : ¬ Sol Z0 mask5 target5 11 available) (v : d.Valid)
    (known : ∀ u ∈ d.kept, liveBan 11 d.rootGate u) :
    Reserve [encodeTable d.word] (mz 0) (tz 0) 11 (wires d.gate d.support).toFinset := by
  obtain ⟨bounded,tests,mask,label,toRaw,toBank,a,b,output,apart⟩ := v
  apply BlockedSearch.root (k := 10)
  · intro w hw q room candidate
    rcases List.mem_singleton.1 hw with rfl
    have start : Sol Z0 (mz 0) (tz 0) q (C (mz 0) (d.coded.toFinset : Set Nat)) := by
      simpa only [Rule.coded,List.toFinset_cons] using candidate
    have raw := moveStock (p := reverseCells) (D := d.raw)
      (by decide +kernel : relabelBits reverseCells (mz 0) = mask5)
      (by decide +kernel : relabelBits reverseCells (tz 0) = target5) toRaw start
    have mapped := moveStock (p := d.shift) (D := d.image :: d.bank) mask label toBank raw
    let bank := C mask5 (d.bank.toFinset : Set Nat)
    have tail : Sol Z0 mask5 target5 q (insert d.image bank) := by
      apply mapped.mono le_rfl
      rintro x (hx | hc)
      · rcases List.mem_cons.1 (List.mem_toFinset.1 hx) with hit | rest
        · exact Or.inl hit
        · exact Or.inr (Or.inl (List.mem_toFinset.2 rest))
      · exact Or.inr (Or.inr hc)
    rw [←output] at tail
    have short : Sol Z0 mask5 target5 (q+1) bank := by
      by_cases unary : d.kind = 0
      · apply Sol.un (a := d.a) (Or.inl a)
        simpa only [Rule.made,if_pos unary] using tail
      · apply Sol.bi (d := d.kind == 2) (a := d.a) (b := d.b) (Or.inl a) (Or.inl b) (al0 _ _ _)
        simpa only [Rule.made,if_neg unary] using tail
    exact restrictStock lower bounded tests known (short.mono (by omega) Set.Subset.rfl)
  · intro w hw
    rcases List.mem_singleton.1 hw with rfl
    exact apart

def selected (rs : List Rule) (g s : Nat) := rs.filter fun d => d.gate == g && d.support == s
def extraWords (rs : List Rule) (g s : Nat) := (selected rs g s).map fun d => encodeTable d.word

def extendWith (rs : List Rule) (B : Index) (g s : Nat) : Index :=
  match extraWords rs g s with
  | [] => B
  | w :: rest => ⟨B.words ++ (w :: rest),
    (w :: rest).foldl (fun fingerprint v => fingerprint ||| (1 <<< (v % 1021))) B.fingerprint⟩

theorem extendWithValid (rs : List Rule) (B : Index) {g s : Nat}
    (each : ∀ d ∈ rs, Reserve [encodeTable d.word] (mz 0) (tz 0) 11 (wires d.gate d.support).toFinset)
    (old : Reserve B.words (mz 0) (tz 0) 11 (wires g s).toFinset) :
    Reserve (extendWith rs B g s).words (mz 0) (tz 0) 11 (wires g s).toFinset := by
  have localWord : ∀ w ∈ extraWords rs g s,
      Reserve [w] (mz 0) (tz 0) 11 (wires g s).toFinset := by
    intro w hw
    obtain ⟨d,mem,rfl⟩ := List.mem_map.1 hw
    obtain ⟨inside,matchKey⟩ := List.mem_filter.1 mem
    simp only [Bool.and_eq_true,beq_iff_eq] at matchKey
    obtain ⟨rfl,rfl⟩ := matchKey
    exact each d inside
  have extra : Reserve (extraWords rs g s) (mz 0) (tz 0) 11 (wires g s).toFinset :=
    ⟨fun w hw => (localWord w hw).free w (by simp),fun w hw => (localWord w hw).seen w (by simp)⟩
  unfold extendWith
  cases eq : extraWords rs g s with
  | nil => exact old
  | cons w tail => exact safer old (eq ▸ extra)

def regions : List (Nat × Nat × List Nat × List (Nat × Nat)) := [
  (4357252,509,[505,509],[(4,0),(5,0),(9,6),(14,12),(14,13),(15,5),(20,5)]),
  (4357252,759,[627,631,755,759],[(3,0),(8,6),(14,13),(15,5),(16,1),(22,17)]),
  (4329631,507,[506,507],[(4,0),(4,2),(9,6),(10,5),(14,13),(18,13),(22,12)]),
  (4329631,509,[508,509],[(4,0),(4,2),(9,6),(10,5),(14,13),(15,5),(20,5)]),
  (31775,767,[747,750,751,755,758,759,761,763,764,765,766,767],[(3,0),(3,2),(8,6),(14,13),(11,1),(15,5),(20,5),(22,17)]),
  (31775,765,[761,764,765],[(3,0),(3,2),(8,6),(14,13),(15,5),(20,5),(11,1)]),
  (4329631,951,[950,951],[(1,0),(2,1),(8,6),(9,6),(15,5),(18,13),(22,17)]),
  (1113121,759,[723,727,755,759],[(3,2),(8,6),(14,13),(15,5),(16,1),(22,17)])]

def atRegion (i g s w k op a b : Nat) : Rule :=
  let r := regions.getD i default
  ⟨g,s,w,r.1,r.2.1,k,op,a,b,r.2.2.1,r.2.2.2⟩

def rules : List Rule := [
  atRegion 0 1113121 730 5214340 3 2 3 6,
  atRegion 1 31775 985 32573506 6 2 9 5,
  atRegion 1 4329631 860 32573506 6 2 9 4,
  atRegion 2 31775 985 32776456 4 2 8 5,
  atRegion 0 1113121 730 32573506 7 2 6 3,
  atRegion 3 31775 505 32776456 4 2 8 5,
  atRegion 4 8659231 255 1015839 1 2 0 9,
  atRegion 0 31775 505 32539681 4 2 8 5,
  atRegion 2 31775 985 33047056 5 2 8 6,
  atRegion 5 31775 505 1015839 1 2 0 3,
  atRegion 3 31775 505 4329631 0 2 0 2,
  atRegion 6 31775 950 32776456 4 2 8 5,
  atRegion 0 4357252 761 5214340 1 2 3 7,
  atRegion 7 31775 985 3115074 7 2 9 6,
  atRegion 4 31775 1020 19483218 7 2 9 6,
  atRegion 0 4357252 633 32539681 5 2 6 4,
  atRegion 4 4357252 1017 19483218 7 2 6 4,
  atRegion 4 31775 1020 10824010 6 2 9 5,
  atRegion 3 1113121 730 33047056 7 2 6 3,
  atRegion 4 4357252 1017 10824010 6 2 5 4,
  atRegion 3 1113121 730 4330468 3 2 3 6]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ruleTests : rules.all (fun d => decide d.Valid &&
    d.kept.all (fun u => PaidRows74.PackedCheckpoint.coveredPairs.contains (d.rootGate,u))) = true := by decide +kernel

theorem perRule (d : Rule) (hd : d ∈ rules) :
    Reserve [encodeTable d.word] (mz 0) (tz 0) 11 (wires d.gate d.support).toFinset := by
  have v := Bool.and_eq_true_iff.1 (List.all_eq_true.1 ruleTests d hd)
  apply constrained d PaidRows74.Bootstrap.lower (of_decide_eq_true v.1)
  intro u hu
  exact PaidRows74.PackedCheckpoint.certified (d.rootGate,u) (List.contains_iff_mem.1 (List.all_eq_true.1 v.2 u hu))

def extend (B : Index) (g s : Nat) := extendWith rules B g s

theorem extendValid (B : Index) {g s : Nat}
    (hr : Reserve B.words (mz 0) (tz 0) 11 (wires g s).toFinset) :
    Reserve (extend B g s).words (mz 0) (tz 0) 11 (wires g s).toFinset :=
  extendWithValid rules B perRule hr

end Lower74Assembly.ScopedSwap

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly Table124074
noncomputable def tierPart (layer : Tiered.Layer) (guarded g s : Nat) (Q : List (Nat × Nat)) (t H phase : Nat) : Bool :=
  if guarded.testBit t then BlockedSearch.guardedPart (ScopedSwap.extend layer.index g s) g s Q t H phase
  else constrainedPart g s Q t H phase

noncomputable def tierJob (layer : Tiered.Layer) (guarded g s : Nat) (Q : List (Nat × Nat)) (job : ModeJob) : Bool :=
  !(tierPart layer guarded g s Q job.1 job.2.1 job.2.2)

theorem caseWithLayerModes (layer : Tiered.Layer) (g s : Nat) (bank : List CertifiedCut) (rows : List Projection)
    (Q : List (Nat × Nat)) (same : Q = bounds rows) (guarded : Nat) (plan : Nat → List (Nat × Nat))
    (known : Tiered.Known layer)
    (setup : (ready g s && pOk 0 Q && rows.all (transferOK bank g s)) = true)
    (starter : (primaryGate g && layer.index.words.all (fun w => !(wires g s).contains w)) = true)
    (complete : completePlan g s plan = true)
    (tests : (modeJobs g s plan).all (tierJob layer guarded g s Q) = true) : liveBan 11 g s := by
  simp only [Bool.and_eq_true] at setup starter
  have stock := setup.1.1
  simp only [ready,Bool.and_eq_true] at stock
  have refs : referencesValid g s Q := by rw [same]; exact useBank setup.2
  apply mixedCase (ScopedSwap.extend layer.index g s) g s Q setup.1.1 setup.1.2 refs
    (ScopedSwap.extendValid layer.index (Tiered.initial layer starter.1 stock.1.1 starter.2 known))
  intro t ht
  have within : t ∈ notCounts g s := List.mem_range.2 ht
  have full := List.all_eq_true.1 complete t within
  have checked : ∀ p ∈ plan t, tierPart layer guarded g s Q t p.1 p.2 = false := by
    intro p hp
    have hj : (t,p) ∈ modeJobs g s plan :=
      List.mem_flatMap.2 ⟨t,within,List.mem_map.2 ⟨p,hp,rfl⟩⟩
    simpa only [tierJob,Bool.not_eq_true'] using List.all_eq_true.1 tests (t,p) hj
  cases choice : guarded.testBit t with
  | false => exact Or.inl ⟨plan t,full,by simpa [tierPart,choice] using checked⟩
  | true => exact Or.inr ⟨plan t,full,by simpa [tierPart,choice] using checked⟩

end Lower74Signed.GridCertificate.Packed

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly Table124074
structure StagedTask where
  gate : Nat
  support : Nat
  count : Nat
  projections : Nat
  boundsCode : Nat
  guard : Nat
  sectors : List (List Nat)
  width : Nat
def readBounds : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, w => (w % 1024,(w >>> 10) % 16) :: readBounds n (w >>> 14)
def StagedTask.rows (d : StagedTask) := PackedSnapshot.projectionRow d.count d.projections
def StagedTask.Q (d : StagedTask) := readBounds d.count d.boundsCode
def refineSector (width sector : Nat) : List (Nat × Nat) :=
  if sector = 0 then (0,1) :: (List.range width).map (fun j => (gateStripe width j,0))
  else if sector = 1 || width ≤ sector / 128 then [routedSector sector]
  else (List.range (width / (sector / 128))).map fun j => (gateStripe width (sector % 128 + j * (sector / 128)),0)

def StagedTask.plan (d : StagedTask) (t : Nat) :=
  if d.width = 1 then (d.sectors.getD t []).map fun s => if s ≥ 32768 then (2 ^ (s - 32768),0) else routedSector s
  else if t = 0 || d.width = 0 then routedPlan d.sectors t
  else (d.sectors.getD t []).flatMap (refineSector d.width)

def StagedTask.readyAt (layer : Tiered.Layer) (d : StagedTask) : Bool :=
  (d.Q == bounds d.rows) &&
  (ready d.gate d.support && pOk 0 d.Q && d.rows.all (transferOK PackedSnapshot.bank d.gate d.support)) &&
  (primaryGate d.gate && layer.index.words.all (fun w => !(wires d.gate d.support).contains w)) &&
  completePlan d.gate d.support d.plan
def StagedTask.proved (layer : Tiered.Layer) (known : Tiered.Known layer) (d : StagedTask)
    (setup : d.readyAt layer = true)
    (tests : (modeJobs d.gate d.support d.plan).all (tierJob layer d.guard d.gate d.support d.Q) = true) :
    PackedSnapshot.DocumentedCase :=
  PackedSnapshot.recordCase (g := d.gate) (s := d.support) (by
    unfold StagedTask.readyAt at setup
    have whole := Bool.and_eq_true_iff.1 setup
    have mid := Bool.and_eq_true_iff.1 whole.1
    have first := Bool.and_eq_true_iff.1 mid.1
    exact caseWithLayerModes layer d.gate d.support PackedSnapshot.bank d.rows d.Q (beq_iff_eq.1 first.1)
      d.guard d.plan known first.2 mid.2 whole.2 tests)
def stageLabels (ds : List StagedTask) := ds.map fun d => (d.gate,d.support)

theorem emptyStages : PaidRows74.Bans (stageLabels []) := by intro p h; simp [stageLabels] at h

theorem stageStep (layer : Tiered.Layer) (known : Tiered.Known layer) {d : StagedTask} {tail : List StagedTask}
    (setup : d.readyAt layer = true)
    (tests : (modeJobs d.gate d.support d.plan).all (tierJob layer d.guard d.gate d.support d.Q) = true)
    (rest : PaidRows74.Bans (stageLabels tail)) : PaidRows74.Bans (stageLabels (d :: tail)) := by
  intro p hp
  rcases List.mem_cons.1 hp with h | h
  · subst p
    exact (StagedTask.proved layer known d setup tests).verified
  · exact rest p h

def stageBatch (ds : List StagedTask) (ok : PaidRows74.Bans (stageLabels ds)) : PackedSnapshot.SignedGroup := ⟨stageLabels ds,ok⟩
end Lower74Signed.GridCertificate.Packed

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger0
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨5412005,1015,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨5412005,1021,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨5412005,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 3 (apply stageStep Tiered.stage0 StarterBank.credited (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed1 := stageBatch [
  ⟨8659231,766,24,0x2cd14622ad0d4381a04e448c2ab03e5ccbe4448b6bc0944c024544a32462,0x781986a35b560d33cd8633e7124742ccf4d6341b0c419ce6750b52276932508619a44168b2808689a840,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩] (by
  iterate 1 (apply stageStep Tiered.stage0 StarterBank.credited (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra1 := completed1.support
private lemma extra1Proved : Bans extra1 := completed1.verified
def known := ((Lower74Signed.GridCertificate.PackedSnapshot.known ++ extra0) ++ extra1)
lemma proved : Bans known := (appendBans (appendBans Lower74Signed.GridCertificate.PackedSnapshot.proved extra0Proved) extra1Proved)
end Lower74Assembly.StageLedger0

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known1 : Known stage1 := by
  apply add1 StarterBank.credited PaidRows74.Bootstrap.lower
  have included : (familyCases 5412005).all Lower74Assembly.StageLedger0.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger0.known [5412005] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger0.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Assembly.StageLedger1
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨16236015,446,16,0x84d51191691b6120d16803a1159c848420f00c83,0x7c21e8478a1f80785192c7889998781a22066522087a4192a9812a00,65535,[[0],[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0],[0]],0⟩,
  ⟨16236015,447,16,0x858df1b6158500e1fc64019670d0840156800c83,0x6c29e24785198c7c21e067a41e287815994788a20870959989812a00,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0],[0]],0⟩,
  ⟨16236015,509,16,0xf0ed360f8018131902f8784b1161d2100500c83,0x7831f407c11e487815e4178a1b907c218657e022408821c259812a00,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨16236015,511,16,0x2e03e0f043018343e00e04c640ec05210b600c83,0x558db0c78314e37815e227921e067905e287119c2588218639812a00,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩] (by
  iterate 4 (apply stageStep Tiered.stage1 Tiered.known1 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def known := Lower74Assembly.StageLedger0.known ++ completed0.support
lemma proved : Bans known := appendBans Lower74Assembly.StageLedger0.proved completed0.verified
end Lower74Assembly.StageLedger1

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known2 : Known stage2 := by
  apply add2 known1 PaidRows74.Bootstrap.lower
  have included : (familyCases 16236015).all Lower74Assembly.StageLedger1.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger1.known [16236015] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger1.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger2
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨1083361,1021,16,0x914a14250830d7f01ca21d8110789e0989d1400a,0x7189a456531e227489a4c808594980a20248181e05a009d09908a820,7,[[0], [0], [0]],0⟩,
  ⟨1083361,479,16,0x90e424ed78288c3428bc90453424300289d14026,0x7429c4370a9c236525d22624dc468029c136532042a081d09908a802,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨1083361,983,16,0x5f90b2f0c3120a136d170504027c300289e14026,0x6349e067119d227289a4570c9c439091c927c12042a081e05908a802,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨1083361,989,16,0x441e0c0079117f424a12893927c502789d02826,0x8092060810a0216c31a4c6531a456525f087c124227815d09a082802,15,[[0], [0], [0], [0]],8⟩,
  ⟨8659231,255,32,0x154d605559005ae0ac971dd770e2962bc96450422c4b2628702e059261755c84344d01128024007d,0x71858536525923a005c626195833630d82b618d84b54b586961a98a3559552b552d4d3558d4b351cd46b45b94e3619916da02244145ad0f3,15,[[0], [0], [0], [0]],0⟩,
  ⟨1083361,991,16,0x2880e074a12805d0ed397649f0c09e0289d02c26,0x6525e067489a457429c627119f087129f048109e05a081d09908a802,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩] (by
  iterate 6 (apply stageStep Tiered.stage2 Tiered.known2 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger1.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger1.proved extra0Proved)
end Lower74Assembly.StageLedger2

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known3 : Known stage3 := by
  apply add3 known2 PaidRows74.Bootstrap.lower
  have included : (familyCases 1083361).all Lower74Assembly.StageLedger2.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger2.known [1083361] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger2.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger3
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨1082431,1014,16,0x300192144836c1e01d08900738fc20004141400a,0x7185c257491ca270ca0608085e228481cb07512441a006424908a820,15,[[0], [0], [0], [0]],8⟩,
  ⟨1082431,510,32,0x3d05d0e1031c1770f4961082b5d869408b22bcb825d758e498165745cd01008ff10cb102d005c87d,0x6495c62618d92a534d82b64b1869628d86561a9866653152b54b556360cd46b559947352cd34c419d16d9105326538d565908916b45b90f3,15,[[0], [0], [0], [0]],0⟩,
  ⟨1082431,511,16,0x8f63c2ed045e63b8e8c05e066064070805002801,0x60ad92361958a361a58336495c61708dc2970960219106422a082801,7,[[0], [0], [0]],0⟩,
  ⟨31775,985,24,0x21c0c8c001200100181307c15048232905e09029294861384d19c028bc1c,0x5a71d41493680159a5d097815e414e719496915b056d05b095d1570d5d250d3491d16d49b64414e6134d,31,[[0], [1, 512, 513, 514, 515], [0], [0], [0]],0⟩,
  ⟨1082431,958,24,0x16c4f8f80f0f41d40d072317a22c27308c1418fe28d74005052701a02c51,0x68b1a2674a1d2464b1d2264a972c5c9972a489dc293d350e344b5165728134ca00512b90a2424908932e,15,[[0], [1, 512, 513, 514, 1027, 1031], [0], [0]],0⟩,
  ⟨1082431,990,16,0x420650784c30c76044075f5020817c1417b02801,0x7889d098181e05748a0288092021693194c9105e449089d48a082801,14,[[0], [1, 512, 515, 1025, 1026, 2053, 2054, 2062, 4109, 8221, 8253], [0], [0]],0⟩,
  ⟨1082431,950,16,0x760df03c7375c9c1d47426cde758dd0500b028dc,0x70c9e247491cb084824288246481789a023888a4219092422a082c01,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0],[0]],0⟩,
  ⟨1082431,959,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031]],0⟩,
  ⟨1082431,1015,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨1082431,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 10 (apply stageStep Tiered.stage3 Tiered.known3 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger2.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger2.proved extra0Proved)
end Lower74Assembly.StageLedger3

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known4 : Known stage4 := by
  apply add4 known3 PaidRows74.Bootstrap.lower
  have included : (familyCases 1082431).all Lower74Assembly.StageLedger3.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger3.known [1082431] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger3.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger4
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨1113121,955,24,0x37d030d03d16c4f03c1d029075e88c4318761906015854143202c1a1449c,0x789192a788992c68b1a267491d22a08172c5ca9726559134948b512d7094d6b44ad39c908a4244cba428,15,[[0], [0], [0], [0]],8⟩,
  ⟨31775,1020,16,0x216385c637064080591f0a80d045200800108404,0x7491e44743179870961048111b90818600c8091b8891068019812804,15,[[0], [0], [0], [0]],0⟩,
  ⟨31775,505,16,0x2ecfb198192e8658a4ca54cf33c8ef3b82000628,0x619594970a5c257505d097126009909210c94120619086441a006c04,31,[[0], [0], [0], [0], [0]],0⟩,
  ⟨31775,510,16,0x2ee2a214bc064930580d0201148c210800108804,0x6195d447491c46709592a811200c841202461aa60491068018432804,15,[[0], [0], [0], [0]],0⟩,
  ⟨31775,950,16,0xa14e37a2b06cdd1d47426ca63a4e808414010dc,0x7252005808d9b091124218246481789a304881a5049812424a012c01,31,[[0], [0], [0], [0], [0]],0⟩,
  ⟨31775,955,16,0x20191984c1949401e2e8b41a0cc210822c01001,0x8411c2570a5e0574260058085a9880264247246604910592aa012801,15,[[0], [0], [0], [0]],8⟩,
  ⟨31775,1014,24,0x354050383b53c120ac6913c570de363fc6b1a0933f8fd03c2506c1400c2c,0x7115c257819c467099a4561958666899467589cd6e4c996473e7192a459534574910f391124249811267,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨31775,987,24,0xc0c018151782304c120a4bf03a322f8bd1f16f13a3121889124022201c,0x9811d4178159496c25b057905a455c3514b7818e6d399cf2e5d2530e491d32a434d78c5d164414e7134d,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨31775,990,24,0x27c235c03e22a3521d1e0a4492b2348cc4e224023f0bf0396f3500307088,0x7c11b056a51b0c5671b145a71b185c357455d3171c5e612475e324415e5114b781930e91126044d3539c,15,[[0], [0], [0], [0]],0⟩,
  ⟨31775,507,16,0x15427334106d4050e40c330ca14c070880400801,0x7185c29710dd097125c25624dd41708e009704e02184328049106801,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,511,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,958,16,0x3ccf160180146d03808034940a0930040306804,0x7491c2c7a11d0c7095e14781a1048032005725192aa0066049092804,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,959,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,979,16,0x1b9b64751c06d1b00d1a4640434cd2344d000801,0x7305c518c1210191120039811c9194128047916241810e2059106801,65535,[[0],[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0],[0]],0⟩,
  ⟨31775,988,16,0x61bb25406481ba1bc0847c0d0091e0040335004,0x7431e147511e056e21c4c72521046e4200c9105b18a0066049112804,65535,[[0],[0],[0],[0],[0]],0⟩,
  ⟨31775,989,16,0x40080a80d1bc1c090120a423018d400c0201001,0x7426104818600c725134d5d15a455c35b0578164449812441a012801,65535,[[0],[0],[0],[0]],0⟩,
  ⟨31775,991,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,1015,16,0xe82c1ac570482b0dcd50180506c030081401001,0x7245267591d4676915865589dc457815c2591126049106424a012801,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,1017,16,0x489bc05521014130180c09c07040030102a00801,0x68a59256525b097095e417815d4170a60217426604a0120619106801,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0],[0]],0⟩,
  ⟨31775,1019,16,0x25812054380141315406030270400700c0400801,0x61a5a4565258637095e417185e057505c29742602198128049106801,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,1021,0,0,0x0,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,1022,16,0x3c3b0141803806058930440d0200248c0100c04,0x7491c467095d0c7819e05811192a809200c841244161aa8019812804,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨31775,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 23 (apply stageStep Tiered.stage4 Tiered.known4 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger3.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger3.proved extra0Proved)
end Lower74Assembly.StageLedger4

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known5 : Known stage5 := by
  apply add5 known4 PaidRows74.Bootstrap.lower
  have included : (familyCases 31775).all Lower74Assembly.StageLedger4.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger4.known [31775] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger4.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger5
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨1113121,730,32,0x6125560c5a6080b606545d85b1a65313e52602519424f3824e9364c92c8192a493124818e4791882,0x58b529c43c9a4c434e4224e61cb061a9a2c619a20c689964a593a06259aac04712504b909116e4cb9267b08139c43cde4849b5c4a725126e,63,[[0], [0], [0], [0], [0], [0]],0⟩,
  ⟨1113121,987,24,0x2587195d0c028be62588074341a4351a13c380e461c046040b958036093a,0x61a594c5925564a080e675438d6d7489e226198cf33e71d48712531c4d268044e62422452e604434d949,15,[[0], [1, 512, 513, 514, 515], [0], [0]],16⟩,
  ⟨4329631,863,24,0x4341021c8a2381308c121780c054290d6602fc861f0492244e000880081c,0x5d11d095a7159c4c71e416c15a456c25d41652570d33cd661452d0d35d257455e31247924139c910534d,15,[[0], [0], [0], [0]],0⟩,
  ⟨1113121,507,16,0x4ec0503c5d3313a074760441e01c223800402c0a,0x70a9c257491c62708d949748a0288092060808610c7126804908a820,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨1113121,511,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨1113121,991,16,0xf0180ec050381176806020160340b4f00a00c04,0x7831d0c7119c25781a0246525e058412044803242275228209812804,65535,[[0],[1,1024,1025,1026,1027,1028,1029,1030,1031],[0]],0⟩,
  ⟨1113121,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 7 (apply stageStep Tiered.stage5 Tiered.known5 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger4.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger4.proved extra0Proved)
end Lower74Assembly.StageLedger5

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known6 : Known stage6 := by
  apply add6 known5 PaidRows74.Bootstrap.lower
  have included : (familyCases 1113121).all Lower74Assembly.StageLedger5.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger5.known [1113121] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger5.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger6
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨8659231,694,32,0x240c76b851076976a8741e4dd6a11824513158a63a88c378372ccb441832370251ec2c454361d4c9,0x538d4f1718932e748a5106c1a48166524216c51a2362c5866628e3048641726808d6277819e2244b539cb0050f35e5126768b14b38245a26,6,[[0], [1, 512, 513, 514, 515], [0], [0], [0], [0]],8⟩,
  ⟨8659231,763,24,0x18aabaaaa9452a8a9c385aea6a96a4a8ea25a868a86a0a7c4a2d002a7a9d,0xa1018d161c592361a98c3650d86353c554b54ad4b3538d46b558cf9c534d4734d26808788a44143cd16b,15,[[0], [0], [0], [0]],0⟩,
  ⟨8659231,703,24,0x2cc0509d5aa6e9a4151201835618aba64c922c100ca98004512d0334544a,0x7819c2570a62087831e2844ad0b37814cf348b578c458da26489dd094e7130da00532e7889c9168b2808,15,[[0], [1, 512, 514, 515, 1025, 1029], [0], [0]],0⟩,
  ⟨8659231,759,24,0x324561882ba70911ac6c241250d96031c376bc0c3f857040fd004020942c,0x68998a3a10186561c58b1591d4d3538d47352cd66353c56276931d4145954677425345a00644143cd267,15,[[0], [0], [0], [0]],0⟩,
  ⟨8659231,509,16,0x2c0af054f4030103ccef024023c8ee05c6212801,0x559552d65259257505d09843206194224419412421a402840a022801,65535,[[0],[0],[0],[0]],0⟩,
  ⟨8659231,511,16,0x2c8152c5fd7f0103d00c564220240205c6212801,0x54ad949559590b650dd096495d41648e10c9422441a402840a022801,65535,[[0],[0],[0]],0⟩,
  ⟨8659231,767,16,0x18b48055a05a007fc07025fe2cc170086212801,0x7815e228182208811200c810a0219422028781a9009106840a022801,65535,[[0],[0],[0]],0⟩,
  ⟨8659231,959,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨8659231,991,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨8659231,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 10 (apply stageStep Tiered.stage6 Tiered.known6 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger5.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger5.proved extra0Proved)
end Lower74Assembly.StageLedger6

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known7 : Known stage7 := by
  apply add7 known6 PaidRows74.Bootstrap.lower
  have included : (familyCases 8659231).all Lower74Assembly.StageLedger6.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger6.known [8659231] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger6.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger7
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨4329631,510,24,0x62a5b2be5a964b82c89896031108770e4591c0b110c8d0082e405000007d,0x552d4e254b5598664156354ad47343ca088628d8c3624d4b3534d565538d34c9105c9845b516b92410f3,15,[[0], [0], [0], [0]],0⟩,
  ⟨4329631,860,32,0x19c1208c5e43c5f1818e1358d0558c43846974470910d21c8a2958b0b42907c1c9708e0084e51c8d,0x49b5a456c15b096661b846e21a8c45b589c652571466317945c617985d157445a7159c5d257485e3170d4e7134d734131c9105247a24134c,63,[[0], [1, 512, 513, 515, 1026, 2054, 2062], [1, 512, 513, 515, 1026, 2054, 2062], [0], [0], [0]],0⟩,
  ⟨4329631,862,32,0x3985e0550f08d90438292298b4358f2388d97d8513a5e394be304492fc35224fc2187c008002201c,0x7641b0965259986c15994663170d56717485d117984c7134c3664d6b491cd9a7248e67438d745452ccf35e31794434d74991064904e7134d,6,[[0], [1, 512, 513, 514, 515], [0], [0], [0]],0⟩,
  ⟨4329631,892,24,0x5200217c12200991c8473158c2c02d090462388d0044d104670008f0a81f,0x6c164416e11a4559a562d54b57985c35714559578c5d157944c7134ca00516d734126d924134d818539c,31,[[0], [0], [0], [0], [0]],8⟩,
  ⟨4329631,990,24,0x1bd4b399906354943d0e9854c2298e5c087224fc070e563c860094a00088,0x7251c9876419946271d88666198c6a61e905671a8c6a5169c5e317944d35c925e610d39105e84924139c,15,[[0], [0], [0], [0]],0⟩,
  ⟨4329631,1014,24,0xe99865c48245963384098c565f8c765490650570fc6c988363182c00025,0x72458e16345ca262c58f0630dc9263898a363494f162c94e353c946776414d34d114b34e5126792410f3,15,[[0], [1, 512, 513, 515, 1026, 1030], [0], [0]],0⟩,
  ⟨4329631,1022,16,0x198ba0659938c651e0a313044388073842000400,0x70a5d4170958927a01d097301ca07815d8072220217212441a006490,2,[[0], [1, 512, 513, 514, 515], [0]],0⟩,
  ⟨4329631,894,16,0x64cfb6488d3004c2e86664465064072382000001,0x6915949618d34c7185e057505c297905d0970960214c724419242801,6,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨4329631,895,16,0x5e4bb64cfb648c0644662e8191306501c0008001,0x61a58656915949618dc617905c297505c257815d0980864909106801,2,[[0], [1, 512, 513, 514, 515], [0]],0⟩,
  ⟨4329631,511,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨4329631,855,16,0x8c0c468d546d1c791e3788d3348d13400278401,0x6c15d417245c45800e101824a1909209e4589060438816441a242801,65535,[[0],[0],[0],[0],[0]],0⟩,
  ⟨4329631,861,16,0x294240a4a4048151782304c0c0a8060400251c01,0x5d257455c35b4169159496c25b057905d418185e057426441a242801,65535,[[0],[0],[0],[0],[0]],0⟩,
  ⟨4329631,893,16,0x488150ad215201309c0c01407018100002a00801,0x68a59496195b096c15e4170a5d4170960217815d0992420619106801,65535,[[0],[0],[0],[0]],0⟩,
  ⟨4329631,959,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨4329631,991,16,0x4815530e652c131bc0c52810394065240200001,0x69159497a41d907261e417251d417a11d097249e0576224419242801,65535,[[0],[0],[0]],0⟩,
  ⟨4329631,1015,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨4329631,1020,16,0x140707c471182d0bc601045f39c2a1140200400,0x70960214e717985e5178c6e41b887341b8483020617e02441a006490,65535,[[0],[0],[0],[0]],0⟩,
  ⟨4329631,1021,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨4329631,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 19 (apply stageStep Tiered.stage7 Tiered.known7 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
def known := (Lower74Assembly.StageLedger6.known ++ extra0)
lemma proved : Bans known := (appendBans Lower74Assembly.StageLedger6.proved extra0Proved)
end Lower74Assembly.StageLedger7

namespace Lower74Assembly.Tiered
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem known8 : Known stage8 := by
  apply add8 known7 PaidRows74.Bootstrap.lower
  have included : (familyCases 4329631).all Lower74Assembly.StageLedger7.known.contains = true := MaskCoverage.startersChecked Lower74Assembly.StageLedger7.known [4329631] MinimalCanonical.seedRows (by decide +kernel)
  intro p hp
  exact Lower74Assembly.StageLedger7.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 included p hp))
end Lower74Assembly.Tiered

namespace Lower74Signed.GridCertificate.Packed
open Lower74Assembly

end Lower74Signed.GridCertificate.Packed

namespace Lower74Assembly.StageLedger8
open PaidRows74
open Lower74Signed.GridCertificate Lower74Signed.GridCertificate.Packed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed0 := stageBatch [
  ⟨4357252,1011,24,0x658ce65c56660916509031e95a501b1a0bd00c3f3186ca4c360102c00025,0x63c18c363458a363858b153c94e353c534162524443e70f2e9811d904e514d34c894b3a01126792410f3,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,507,16,0x440d0202199e66996644282e669040883101000,0x809200c841260443cd4d352cd4e3624dc98630d8a38432088a012490,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,511,16,0x2150a2f0190359a0b80804431058214102200004,0x74918937119c2580318c3726210480920888112604628e10c9242804,7,[[0], [0], [0]],0⟩,
  ⟨4357252,633,24,0x14a6911c5b00da00485a6106367d9e20881674bd3126807c8f6700066c6a,0x4d25e445e61a2c98116296915a4c58b526d4ca1cd049b9267b010f2e43ce4444e7134d88324907251269,63,[[0], [0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,635,16,0x9c5a2682700366f0466e9b66c05a6b684210026a,0x630e08458a600680318938092014592a00581118a388326049242c04,30,[[0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,761,24,0x18272699a50bda40b46a68c4611cbd66d9d1484d2081f678c83119c18c00,0x6e220c04a714d36e414b35e3126943c57945e60f2e7252c044d2516d49b939c734132a43ce20c49b6490,31,[[0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,763,24,0x9e98060da39e5a79e2779da75691a500c63688829d0819cc52321a1000c4,0x628564e43c90f1538907353858a3624d8c352cd4d3981126d821126e7251267538d3494caa20c92410f3,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,819,32,0x24a7c241aa050746a47a0a0e8159a8244e9654320dcaa1e48c440ea0da7b0942c298511d47b26d4d,0x41cde84538db069092481498d59c7252504628db1462c620662c939c589da9466517265c8a19052cd43343cd2678c1132e8245794789a890,6,[[0], [0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,826,24,0xa20a90f687a1a8544284a0e82a06809fe7e3b07a1456e9f41a29d5032032,0x647189c64b170a5c397265c8978c5e517185e6171c5cb17285a7159c4cb9cb049ba4247c228904ca939c,63,[[0], [0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,827,16,0x1850b1fc192b408035101f8940cc21068a700004,0x7641e067a41c2572621048031722762200572466049091f089242804,30,[[0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,883,16,0x643f42c5c130851006e020480e82106c1400004,0x7095d907819cd07815d247249cc18411ca2724660491124249242804,30,[[0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,887,24,0xec0e0ac041a44f048570dc6b30a8a44689318953fcfd094140001b0b003,0x7119e0661968046199a266915467589d6473d3532a50b544e4e51d444c9934543ce4249242444499e604,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,1017,24,0x2b9ab14845698544585f1806a0bc2d118473159f010411347223c0019c1f,0x5d317184d25f804a7171c4671b846e212696e4178c5e517985c35328a011cd045b552d4d3649049b539c,15,[[0], [1, 512, 513, 514, 515], [0], [0]],0⟩,
  ⟨4357252,1019,16,0x5c5991301638c1111078034a3021a73882101000,0x743189278160447a020247601cc08031ca084110737222604a012490,6,[[0], [1, 512, 513, 514, 515], [0]],0⟩,
  ⟨4357252,895,24,0x3c050483e318e416c7101111a480e256910184f6b05a248690002b0f403,0x7491c256915b0c4e5131c68b194ca01142d4d25e0675112637815a2648b9a4c41cd866924186564b2604,7,[[0], [1, 512, 513, 514, 515], [0]],0⟩,
  ⟨4357252,823,16,0x7940553d4e3a81b1d47426ca63a4e800c1453404,0x7451c25709a00586424448246481789a304881a5049812424a242804,65535,[[0],[0],[0],[0],[0]],0⟩,
  ⟨4357252,830,16,0xf1e6544181b40f33c0e0a008034a700c1a54004,0x7831e247a11d0c7851d2470b1e0672521048031f089812424a242804,65535,[[0],[0],[0],[0],[0]],0⟩,
  ⟨4357252,959,16,0xc8ec1ec7a2acaa3ac792a4580a0a800c1a00004,0x4e7169c5e5159c5e31a946a319946271e84725198c98124249242804,65535,[[0],[0],[0]],0⟩,
  ⟨4357252,1015,16,0x143f0385c0180f1006e020480e80306c1400004,0x7095d907819cd07815d247249cc18411ca2724660491124249242804,65535,[[0],[0],[0]],0⟩,
  ⟨4357252,1021,0,0,0x0,65535,[[0],[0],[0]],0⟩,
  ⟨4357252,1023,0,0,0x0,65535,[[0],[0]],0⟩] (by
  iterate 21 (apply stageStep Tiered.stage8 Tiered.known8 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra0 := completed0.support
private lemma extra0Proved : Bans extra0 := completed0.verified
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def completed1 := stageBatch [
  ⟨4357252,889,32,0x168710bc602c0241c82d118ae6ac5411c6a14a8d0d68ca2c04314996248b1349200c4123c0019c1f,0x693194c6e41b88559574554b578c5e5174c5c6171c5e612694d24e6e33cd8914cb28045c3562d543922745b50739811cd04d3649049b539c,6,[[0], [0], [0], [0], [0]],0⟩,
  ⟨4357252,891,24,0x13c3b3040f308046a43543005a3c956b0680188ba383d148030006a32092,0x6899c46438dd243d36804498ccf35591c255435d4448b8f9c781522749a992c4d2660492412694ca9073,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,893,24,0x17cf02c03e1c45a1c8242642d4e0ae11854a4004314920008f00c4d19c1f,0x6e11b445595b0c6531a4c54b574558b578c6c5174c5e5171c41ba8045c35073924134d981116d49b539c,15,[[0], [0], [0], [0]],0⟩,
  ⟨4357252,955,24,0x3d8a93acaa6b47a2acf73b07b305070cc5118435160521a81a4488c00032,0x666189c6a31a946a6159c5e317985a71794438d72c724532e7640cf37a1134949a642442cd726924139c,15,[[0], [0], [0], [0]],0⟩] (by
  iterate 4 (apply stageStep Tiered.stage8 Tiered.known8 (by decide +kernel) (by
    repeat' apply addMode (by decide +kernel)
    rfl))
  exact emptyStages)
def extra1 := completed1.support
private lemma extra1Proved : Bans extra1 := completed1.verified
def known := ((Lower74Assembly.StageLedger7.known ++ extra0) ++ extra1)
lemma proved : Bans known := (appendBans (appendBans Lower74Assembly.StageLedger7.proved extra0Proved) extra1Proved)
end Lower74Assembly.StageLedger8

namespace Lower74Assembly.FinalLedger
open PaidRows74
def known := Lower74Assembly.StageLedger8.known
lemma proved : Bans known := Lower74Assembly.StageLedger8.proved
end Lower74Assembly.FinalLedger
namespace Lower74Assembly.FinalLedger
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma coverage : MinimalCanonical.exactCases.all known.contains = true := MaskCoverage.receiptsChecked known (MinimalCanonical.seedRows.map orbitView) (by decide +kernel)
end Lower74Assembly.FinalLedger
end PEqualNP.Outside.V_meta_124074__k13

theorem PEqualNP.Outside.V_meta_124074__k13 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · exact PEqualNP.Outside.V_meta_124074__k13.Table124074.upper13
  · intro C fan _ correct
    apply PEqualNP.Outside.V_meta_124074__k13.Lower74Assembly.MinimalCanonical.thirteenOfExactCases _ C fan correct
    intro p hp
    exact PEqualNP.Outside.V_meta_124074__k13.Lower74Assembly.FinalLedger.proved p (List.contains_iff_mem.1 (List.all_eq_true.1 PEqualNP.Outside.V_meta_124074__k13.Lower74Assembly.FinalLedger.coverage p hp))
