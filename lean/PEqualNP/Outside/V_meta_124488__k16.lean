import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124488__k16.TableB10010030
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Z0 : ℕ → ℕ := fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.zero {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : t = 0 := by
  induction h with
  | stop => rfl
  | bi _ _ _ ih => exact ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := False
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by exact False.elim h
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) := by exact False.elim h
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Dom (T a b : ℕ) : Prop := ∀ i, (T.testBit i = true → a.testBit i = true → b.testBit i = true) ∧
    (T.testBit i = false → b.testBit i = true → a.testBit i = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.refl (T a : ℕ) : Dom T a a := fun _ => ⟨fun _ h => h,fun _ h => h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.eq_target {T b : ℕ} (h : Dom T T b) : b = T := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨hp,hn⟩ := h i
  cases ht : T.testBit i
  · cases hb : b.testBit i
    · rfl
    · exact Bool.noConfusion (ht.symm.trans (hn ht hb))
  · exact hp ht ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.op {T a b c e : ℕ} (ha : Dom T a c) (hb : Dom T b e) (d : Bool) :
    Dom T (op d a b) (op d c e) := by
  intro i
  obtain ⟨hp,hn⟩ := ha i
  obtain ⟨hq,hr⟩ := hb i
  rw [op_bit,op_bit]
  cases d <;> cases ht : T.testBit i <;> cases ea : a.testBit i <;>
    cases eb : b.testBit i <;> cases ec : c.testBit i <;> cases ee : e.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sol.dom {m T k : ℕ} {S : Set ℕ} (h : Sol Z0 m T k S) :
    ∀ S' : Set ℕ, (∀ a ∈ S, ∃ b ∈ S', Dom T a b) → Sol Z0 m T k S' := by
  induction h with
  | done h =>
    intro S' hD
    obtain ⟨b,hb,hd⟩ := hD _ h
    exact .done (hd.eq_target ▸ hb)
  | @bi q S d a b ha hb _ _ ih =>
    intro S' hD
    obtain ⟨c,hc,ac⟩ := hD a ha
    obtain ⟨e,he,be⟩ := hD b hb
    apply Sol.bi (d:=d) hc he (al0 d c e)
    apply ih
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨op d c e,Or.inl rfl,ac.op be d⟩
    · obtain ⟨y,hy,hxy⟩ := hD x hx
      exact ⟨y,Or.inr hy,hxy⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Bi.undominated {R : ℕ → ℕ} {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ}
    (step : Bi R d a b S S') (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) :
    ∀ y ∈ C m S, ¬ Dom T (op d a b) y := by
  intro y hy hD
  apply least k (by omega)
  apply live.sol.dom
  intro x hx
  rcases Finset.mem_insert.mp (step.sub.2.2 hx) with rfl|hx
  · exact ⟨y,hy,hD⟩
  · exact ⟨x,Or.inl hx,Dom.refl T x⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Cm where
  a : List Nat
  b : List Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NN : Nat := 334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AA : Nat := 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HX : Nat := 0x1001001001001001001001001001001001001001000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HY : Nat := 0x200040008001000200040008001000200040008000000000000000000000000000000000000000000000
noncomputable section core
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dominatesB (T a b : ℕ) : Bool :=
  Nat.beq ((a ^^^ b) &&& (a ^^^ T)) (a ^^^ b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def blocked (m a : ℕ) (v : List W) : Bool :=
  let T := AA &&& m
  dominatesB T a 0 || dominatesB T a m || v.any (fun w => dominatesB T a w.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dominatesB_sound {T a b : ℕ} (h : dominatesB T a b = true) : Dom T a b := by
  intro i
  have hh := congrArg (fun n : ℕ => n.testBit i) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and,Nat.testBit_xor] at hh
  cases ht : T.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def putUnchecked (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  bif blocked m s v then false else putUnchecked m s x y v h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsX : List (ℕ × ℕ) := [(0, 12), (12, 24), (24, 36), (36, 48), (48, 60), (60, 72), (72, 84), (84, 96), (96, 108), (108, 120), (120, 132), (132, 144), (144, 156), (156, 168)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsY : List (ℕ × ℕ) := [(168, 183), (183, 198), (198, 213), (213, 228), (228, 243), (243, 258), (258, 273), (273, 288), (288, 303), (303, 318), (318, 333)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      have possibilities : x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 ∨ x = 31 := by omega
      rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  target : T = AA &&& m
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc

section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    have firstCases : fa = 0 ∨ fa = 1 := by omega
    have secondCases : fc = 0 ∨ fc = 1 := by omega
    rcases firstCases with rfl | rfl <;> rcases secondCases with rfl | rfl <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (hpass : blocked m o.s v = false) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, hpass, Bool.cond_false, putUnchecked, st_eq, hb0, hb1, ho]
  rw [← hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    exact False.elim hu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  have pass : blocked m (opW d' a c).s v = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [blocked,Bool.or_eq_true,List.any_eq_true] at bad
    have avoid := hb.undominated hl hm.2
    rw [X.target] at avoid
    rw [opW_s] at bad
    rcases bad with (h0|h1)|⟨w,hw,hw'⟩
    · exact avoid 0 (by simp [C]) (dominatesB_sound h0)
    · exact avoid m (by simp [C]) (dominatesB_sound h1)
    · exact avoid w.s (Or.inl (hs.rep.mem.2 ⟨w,hw,rfl⟩)) (dominatesB_sound hw')
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1 pass, hins]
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by exact False.elim hb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by exact False.elim hb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : TableB10010030.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by exact False.elim hb
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (TableB10010030.X → TableB10010030.X → Bool) → List TableB10010030.X → Bool}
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (TableB10010030.X → TableB10010030.X → Bool) → List TableB10010030.X → Bool}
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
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
        have : a.s = c.s := congrArg TableB10010030.X.s e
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
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t z v S h hs _ k' hk hm
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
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
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (TableB10010030.X → TableB10010030.X → Bool) → List TableB10010030.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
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
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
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
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg TableB10010030.X.s e))
end sound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawP : List ℕ := [0xfffdfff80180180180180180180180180180180180180180180038007000e001c0038007000e001c0038007000e000000000000000000000000000000000ffeffeffe,0x3fff7ffe0000000006006006006006006006006006006006006006006001c0038007000e001c0038007000e001c00380070000000000000000000000000ffeffeffe000000000,0x1fff80000000000000000800800800800800800800800800800800800800801e003c007800f001e003c007800f001e003c00780000000000000ffeffeffeffe000000000000000000,0x3fff7ffefffc00000000000000000007007007007007007007007007007007007007007006000c00180030006000c00180030006000c001800000000ffeffe000000000000000000000000000000,0x7ffefffdfff800000000000000000000000000000380380380380380380380380380380380380380380180030006000c00180030006000c00180030006000ffeffe000000000000000000000000000000000000,0x1fff8008008008008008008008008008008008008008008a24144828905120a24144828905120a2414482890000ffe000ffe000000000ffe000000ffe000000000,0x1fff80000000fffc00000007ffe0000000092092092092092092092092092092092092092092004080810102020404080810102020404080810102000000000000000000ffe000000000000000000ffe,0xfffc00000007ffe0000000000000000000000120120120120120120120120120120120120120120008901120224044808901120224044808901120224000000000000000ffe000000000ffe000000ffe000,0x3fff00000000000000000000000000040040040040040040040040040040040040040040111222244448889111222244448889111222244448ffe000000000ffe000000000ffe000000ffe000000,0x7ffe0000000000000000001fffbfff0000fffc00020d20d20d20d20d20d20d20d20d20d20d20d20d20d040008001000200040008001000200040008001000000000ffe000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def six : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawG : List ℕ := rawL six
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FPM : ℕ := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FULL : ℕ := 2 ^ NN - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TG : ℕ := AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      · have casesDigit : d = 0 ∨ d = 1 := by omega
        rcases casesDigit with rfl | rfl <;> simp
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 10 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 10 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def MM : ℕ := 214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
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
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : TableB10010030.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg TableB10010030.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_zero {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) 0 p.1 p.2 = false) : Imp E Z L := by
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
  obtain ⟨M, hMf, hchk0⟩ := hb
  have hchk : ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false := by rw [hl.zero]; exact hchk0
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
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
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
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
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
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FF : ℕ := 2 ^ MM - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerRule (Q : List (Nat × Nat)) (Z B : Nat) (hp : pOk Z Q = true) (hle : B≤16)
    (known : ∀ q ∈ Q, Imp [] q.1 q.2)
    (checked : chk [] Q Z (B-1) 0 FF 1 = false) : Imp [] Z B := by
  apply imp_zero (Or.inl rfl) hp hle known
  right
  refine ⟨[(FF,1)],ffull,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Suffix := Nat → Nat → Nat → Nat → List W → Bool
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SuffixSound (P : List ℕ) (l m T : ℕ) (R : ℕ → ℕ) (F : Suffix) : Prop :=
    ∀ (k t lb z : ℕ) (v : List W) (S : Finset ℕ), F k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topWith (F : Suffix) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startWith (F : Suffix) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topWith F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chkWith (F : Suffix) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startWith F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topWith_sound {F : Suffix} (hF : SuffixSound P l m T R F) (hR : RR R) (hRle : ∀ x, R x ≤ 10) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topWith F l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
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
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := F) hF hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : TableB10010030.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg TableB10010030.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_with {F : Suffix} {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hF : SuffixSound (PZ Q) (lz Z) (mz Z) (tz Z) (rIdx (mz Z)) F) (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkWith F E Q Z (L - 1) 0 p.1 p.2 = false) : Imp E Z L := by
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
  obtain ⟨M, hMf, hchk0⟩ := hb
  have hchk : ∀ p ∈ M, chkWith F E Q Z (L - 1) t p.1 p.2 = false := by rw [hl.zero]; exact hchk0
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
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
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
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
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
  have all : ∀ p ∈ M, topWith F (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chkWith, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startWith, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topWith F (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topWith_sound X hF (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q66 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut66 : Imp [] 66 10 := by
  apply lowerRule Q66 66 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q68 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut68 : Imp [] 68 10 := by
  apply lowerRule Q68 68 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q68]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q130 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut130 : Imp [] 130 10 := by
  apply lowerRule Q130 130 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q130]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q144 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut144 : Imp [] 144 10 := by
  apply lowerRule Q144 144 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q144]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q272 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut272 : Imp [] 272 10 := by
  apply lowerRule Q272 272 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q272]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q516 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut516 : Imp [] 516 10 := by
  apply lowerRule Q516 516 10 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  simp [Q516]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q2 : List (Nat × Nat) := [(66,10),(130,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut2 : Imp [] 2 11 := by
  apply lowerRule Q2 2 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact cut66
  · exact cut130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q4 : List (Nat × Nat) := [(68,10),(516,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut4 : Imp [] 4 11 := by
  apply lowerRule Q4 4 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact cut68
  · exact cut516

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q16 : List (Nat × Nat) := [(144,10),(272,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut16 : Imp [] 16 11 := by
  apply lowerRule Q16 16 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact cut144
  · exact cut272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q64 : List (Nat × Nat) := [(66,10),(68,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut64 : Imp [] 64 11 := by
  apply lowerRule Q64 64 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q64,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact cut66
  · exact cut68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q128 : List (Nat × Nat) := [(130,10),(144,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut128 : Imp [] 128 11 := by
  apply lowerRule Q128 128 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact cut130
  · exact cut144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q256 : List (Nat × Nat) := [(272,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut256 : Imp [] 256 11 := by
  apply lowerRule Q256 256 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q256,List.mem_cons,List.not_mem_nil,or_false] at h
  subst q
  exact cut272

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Q512 : List (Nat × Nat) := [(516,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cut512 : Imp [] 512 11 := by
  apply lowerRule Q512 512 11 (by decide +kernel) (by decide) ?_ (by decide +kernel)
  intro q h
  simp only [Q512,List.mem_cons,List.not_mem_nil,or_false] at h
  subst q
  exact cut516

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fastQ : List (Nat × Nat) := [(66,10),(68,10),(130,10),(144,10),(272,10),(516,10),(2,11),(4,11),(16,11),(64,11),(128,11),(256,11),(512,11)]
deriving instance DecidableEq for W
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure FirstState where
  k : ℕ
  t : ℕ
  lb : ℕ
  z : ℕ
  v : List W
  deriving DecidableEq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fstCode (a b : ℕ) (d ka kb : Bool) : ℕ :=
  8*(10*a + b) + 4*d.toNat + 2*ka.toNat + kb.toNat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def decodeCode (c : ℕ) : ℕ × ℕ × Bool × Bool × Bool :=
  (c / 80, c/8 % 10, c.testBit 2, c.testBit 1, c.testBit 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def firstState (c : ℕ) : FirstState :=
  let (i,j,d,keepI,keepJ) := decodeCode c
  let P := PZ fastQ
  let m := mz 0
  let stock := avl P m rawP
  let a := mkW P m ((rawP.getD i 0) &&& m)
  let b := mkW P m ((rawP.getD j 0) &&& m)
  let o := opW d a b
  let z := (pL (fastQ.map fun e => 16 + (13 - e.2)) - sumc stock
                + (a.c &&& b.c) - o.c)
                - (if keepI then a.c else 0) - (if keepJ then b.c else 0)
  let v := (addS o stock).filter fun w =>
    (keepI || !(w.s == a.s)) && (keepJ || !(w.s == b.s))
  ⟨12,0,gkey a.r b.r d + 1,z,v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def stateTest (c : ℕ) : Bool :=
  let w := firstState c
  look1 (lz 0) (mz 0) (pL (fastQ.map fun _ => 16)) 13 13 w.k w.t w.lb w.z w.v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rootContains (c : ℕ) : Bool :=
  chkWith (fun k t lb z v => decide (firstState c = ⟨k,t,lb,z,v⟩))
    [] fastQ 0 13 0 FF 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def outsideAll (codes : List ℕ) : Suffix :=
  fun k t lb z v =>
    let i := (lb-1)/32
    let j := (lb-1)%32/2
    let c := fstCode (i-1) (j-1) ((lb-1).testBit 0)
      (v.any fun w => w.r == i) (v.any fun w => w.r == j)
    !(decide (c ∈ codes) && decide (firstState c = ⟨k,t,lb,z,v⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastKnown : ∀e∈fastQ, Imp [] e.1 e.2 := by
  intro e h
  simp only [fastQ,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut66
  · exact cut68
  · exact cut130
  · exact cut144
  · exact cut272
  · exact cut516
  · exact cut2
  · exact cut4
  · exact cut16
  · exact cut64
  · exact cut128
  · exact cut256
  · exact cut512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromCells (codes : List ℕ)
    (known : ∀ c ∈ codes, stateTest c = false)
    (cover : chkWith (outsideAll codes) [] fastQ 0 13 0 FF 1 = false) :
    Imp [] 0 14 := by
  have hs : SuffixSound (PZ fastQ) (lz 0) (mz 0) (tz 0) (rIdx (mz 0)) (outsideAll codes) := by
    intro k t lb z v S h hst hcod k' hk hl hm
    simp only [outsideAll, Bool.not_eq_false', Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hc,he⟩ := h
    have hneg := known _ hc
    simp only [stateTest] at hneg
    rw [he] at hneg
    have ctx : Ctx (PZ fastQ) (lz 0) (mz 0) (pL (fastQ.map fun _ => 16)) (tz 0) := by
      refine ⟨rfl,fun i hi => lz_lg 0 i hi,?_,?_⟩
      · intro j hj
        have : j < 13 := hj
        have possibleIndex : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
        rcases possibleIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · rw [pL_pk, List.length_map, PZ, List.length_map]
        apply pk_congr
        intro j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,List.getElem?_eq_getElem hj]
        rfl
    exact look1_sound ctx (rIdx_R _) (rIdx_le _) (rIdx_inj _) 13 _ _ _ _ _ _ hneg hst hcod k' hk hl hm
  apply imp_with hs (Or.inl rfl) (by decide +kernel) (by decide) fastKnown
  right
  refine ⟨[(FF,1)],ffull,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact cover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullCodes : List Nat := [15, 21, 23, 31, 39, 44, 45, 46, 47, 55, 63, 71, 76, 77, 78, 79, 101, 103, 111, 118, 119, 127, 132, 133, 134, 151, 156, 157, 158, 159, 191, 198, 199, 207, 223, 231, 236, 237, 238, 279, 283, 287, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 314, 367, 372, 373, 374, 375, 380, 381, 382, 396, 397, 398, 399, 455, 463, 471, 478, 479, 541, 543, 549, 551, 559, 629, 631, 639, 719]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedCover : chkWith (outsideAll fullCodes) [] fastQ 0 13 0 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Query where
  ord : Bool
  fuel : Nat
  k : Nat
  t : Nat
  lb : Nat
  z : Nat
  v : List W
  deriving DecidableEq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def runAt (l m g K : ℕ) (c : Query) : Bool :=
  bif c.ord then look1 l m g K c.fuel c.k c.t c.lb c.z c.v
  else look l m g c.fuel c.k c.t c.z c.v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def oneLevel (F : Query → Bool) (l m g K : ℕ) (c : Query) : Bool :=
  match c with
  | ⟨mode,0,k,t,_,_,v⟩ => feasible (pos t) l (k+1-t) v
  | ⟨mode,i+1,k,t,lb,z,v⟩ =>
    let unsort := fun n k t z v => F ⟨false,n,k,t,0,z,v⟩
    let sort := fun k t lb z v => F ⟨true,i,k,t,lb,z,v⟩
    let visit := fun y => bif mode then
      Bool.rec (motive := fun _ => Bool) (mv (unsort K) l m g k t z v y) true
        (nodeO lb (sort (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS)
      else mv (unsort i) l m g k t z v y
    Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k+1-t) v visit)
      (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem oneLevel_eval (l m g K : Nat) (c : Query) :
    oneLevel (runAt l m g K) l m g K c = runAt l m g K c := by
  rcases c with ⟨s,n,k,t,lb,z,v⟩
  cases n <;> cases s <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def skipQueries (l m g K : ℕ) (done : List Query) (c : Query) : Bool :=
  if c ∈ done then false else runAt l m g K c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replayOne (l m g K : Nat) (done : List Query) (c : Query)
    (h : ∀ b ∈ done, runAt l m g K b = false)
    (checked : oneLevel (skipQueries l m g K done) l m g K c = false) :
    runAt l m g K c = false := by
  have ef : skipQueries l m g K done = runAt l m g K := by
    funext b
    by_cases hb : b ∈ done
    · simp [skipQueries,hb,h _ hb]
    · simp [skipQueries,hb]
  rwa [ef,oneLevel_eval] at checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def firstQuery (c : ℕ) : Query :=
  let w := firstState c
  ⟨true,13,w.k,w.t,w.lb,w.z,w.v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def derived (w : Query) (u : ℕ) : Query :=
  let i := u/96
  let j := u/8%12
  let d := u.testBit 2
  let ka := u.testBit 1
  let kb := u.testBit 0
  let a := w.v.getD i ⟨0,0,0,0,0⟩
  let b := w.v.getD j ⟨0,0,0,0,0⟩
  let o := opW d a b
  let z := (w.z + (a.c &&& b.c) - o.c) - (if ka then a.c else 0) - (if kb then b.c else 0)
  let v := (addS o w.v).filter fun x => (ka || !(x.s == a.s)) && (kb || !(x.s == b.s))
  let ord := w.ord && !(a.r == 0 || b.r == 0)
  ⟨ord,if w.ord && !ord then 13 else w.fuel-1,w.k-1,w.t,if ord then gkey a.r b.r d + 1 else 0,z,v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pathQuery (c : ℕ) (p : List ℕ) : Query := p.foldl derived (firstQuery c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l0 := 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m0 := l0 ||| (l0 <<< 334)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g0 := (pL (fastQ.map fun _ => 16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pathTest (c : ℕ) (p : List ℕ) : Bool := runAt l0 m0 g0 13 (pathQuery c p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pathRoot (c : ℕ) : pathTest c [] = stateTest c := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma path_append (c : ℕ) (p : List ℕ) (i : ℕ) : pathQuery c (p++[i]) = derived (pathQuery c p) i := by simp [pathQuery]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def replayPath (c : ℕ) (p ids : List ℕ) : Bool :=
  let v := pathQuery c p
  oneLevel (skipQueries l0 m0 g0 13 (ids.map (derived v))) l0 m0 g0 13 v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_sound (c : ℕ) (p ids : List ℕ)
    (children : ∀ i∈ids, pathTest c (p++[i]) = false)
    (parent : replayPath c p ids = false) : pathTest c p = false := by
  unfold pathTest
  apply replayOne (done:=ids.map (derived (pathQuery c p))) (checked:=parent)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have eq := children i hi
  simpa only [pathTest,path_append] using eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def forceWs : List W → (List W → Bool) → Bool
  | [],f => f []
  | w::ws,f =>
    st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r =>
      forceWs ws (fun rest => f (⟨s,a,b,c,r⟩::rest))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma forceWs_unfold (v : List W) (f : List W → Bool) : forceWs v f = f v := by
  induction v generalizing f with
  | nil => rfl
  | cons w ws ih => simp only [forceWs,st_eq,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def forceQ (q : Query) (f : Query → Bool) : Bool :=
  st q.fuel fun nf => st q.k fun k => st q.t fun t => st q.lb fun lb => st q.z fun z =>
    forceWs q.v (fun vs => f ⟨q.ord,nf,k,t,lb,z,vs⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma forceQ_unfold (q : Query) (f : Query → Bool) : forceQ q f = f q := by
  simp [forceQ,st_eq,forceWs_unfold]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def part (c : ℕ) (p ids : List ℕ) : Bool :=
  st l0 fun l => st m0 fun m => st g0 fun g =>
    forceQ (pathQuery c p) fun w =>
      ids.any (fun i => forceQ (derived w i) (runAt l m g 13))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_sound {c : ℕ} {p ids : List ℕ} (h : part c p ids = false) : ∀i∈ids, pathTest c (p++[i]) = false := by
  simp only [part,st_eq,forceQ_unfold,List.any_eq_false] at h
  intro i hi
  simp only [pathTest,path_append]
  exact Bool.eq_false_iff.mpr (h i hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem groups_sound (c : ℕ) (p : List ℕ) (groups : List (List ℕ))
    (hs : ∀is ∈ groups, part c p is = false)
    (hp : replayPath c p groups.flatten = false) : pathTest c p = false := by
  apply path_sound _ _ _ (parent:=hp)
  intro i hi
  obtain ⟨is,his,h⟩ := List.mem_flatten.mp hi
  exact part_sound (hs _ his) _ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue0 : W := ⟨0x7ffefffdfff800000000000000000000000000000380380380380380380380380380380380380380380180030006000c00180030006000c00180030006000ffeffe000000000000000000000000000000000000,0x10000108000,0x0,0x10000108000,0x5⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue1 : W := ⟨0x7ffe0000000000000000001fffbfff0000fffc00020d20d20d20d20d20d20d20d20d20d20d20d20d20d040008001000200040008001000200040008001000000000ffe000000000000000000000000000000000,0x1000000002000000,0x0,0x1000000002000000,0xa⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue2 : W := ⟨0xfffc00000007ffe0000000000000000000000120120120120120120120120120120120120120120008901120224044808901120224044808901120224000000000000000ffe000000000ffe000000ffe000,0x4000000008400,0x0,0x4000000008400,0x8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue3 : W := ⟨0x1fff80000000fffc00000007ffe0000000092092092092092092092092092092092092092092004080810102020404080810102020404080810102000000000000000000ffe000000000000000000ffe,0x200000000021,0x0,0x200000000021,0x7⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue4 : W := ⟨0x3fff7ffefffc00000000000000000007007007007007007007007007007007007007007006000c00180030006000c00180030006000c001800000000ffeffe000000000000000000000000000000,0x0,0x0,0x0,0x4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue5 : W := ⟨0x3fff00000000000000000000000000040040040040040040040040040040040040040040111222244448889111222244448889111222244448ffe000000000ffe000000000ffe000000ffe000000,0x80000000100000,0x0,0x80000000100000,0x9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue6 : W := ⟨0x1fff80000000000000000800800800800800800800800800800800800800801e003c007800f001e003c007800f001e003c00780000000000000ffeffeffeffe000000000000000000,0x802000020,0x0,0x802000020,0x3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue7 : W := ⟨0x3fff7ffefffdfff807807807807807807807807807807807807807807801f803f007e00fc01f803f007e00fc01f803f007e000000000000000000000000ffeffeffeffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue8 : W := ⟨0x3fff7ffe0000000006006006006006006006006006006006006006006001c0038007000e001c0038007000e001c00380070000000000000000000000000ffeffeffe000000000,0x40000401,0x0,0x40000401,0x2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue9 : W := ⟨0xfffdfff80180180180180180180180180180180180180180180038007000e001c0038007000e001c0038007000e000000000000000000000000000000000ffeffeffe,0x0,0x0,0x0,0x1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue10 : W := ⟨0x1fff8008008008008008008008008008008008008008008a24144828905120a24144828905120a2414482890000ffe000ffe000000000ffe000000ffe000000000,0x0,0x0,0x0,0x6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit15 : FirstState := ⟨12,0,38,20231912853962539568,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue7,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching15 : firstState 15 = cellLit15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state15 : stateTest 15 = false := by
  unfold stateTest
  rw [matching15]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 38 0x118c6318c2318c230 cellLit15.v = false
  have test : forceWs cellLit15.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 38 0x118c6318c2318c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit15.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_append (c : ℕ) (p a b : List ℕ) :
    part c p (a++b) = (part c p a || part c p b) := by
  simp [part,st_eq,forceQ_unfold,List.any_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joinFalseParts {c : ℕ} {p a b : List ℕ}
    (ha : part c p a = false) (hb : part c p b = false) : part c p (a++b) = false := by
  simp only [part_append,ha,hb,Bool.or_false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleton_complete {c i : ℕ} {p : List ℕ} (h : pathTest c (p++[i]) = false) :
    part c p [i] = false := by
  simpa only [part,st_eq,forceQ_unfold,List.any_cons,List.any_nil,Bool.or_false,pathTest,path_append] using h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21Cover : replayPath 21 [] ([[446, 254, 463, 173, 428, 20, 655], [741, 356, 551, 231, 12, 222, 439, 148], [459, 69, 62, 39, 28, 30, 55, 22], [740, 847, 71, 430, 149, 14, 21, 653], [164, 60, 156, 431, 228, 237, 79, 247], [165, 455, 229, 429, 333, 271, 647, 535], [325, 542, 357, 324, 230, 559, 239]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K0 : part 21 [] [446, 254, 463, 173, 428, 20, 655] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K1 : part 21 [] [741, 356, 551, 231, 12, 222, 439, 148] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K2 : part 21 [] [459, 69, 62, 39, 28, 30, 55, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740Cover : replayPath 21 [740] ([[325, 428, 53, 237, 20, 247, 635], [451, 230, 28, 30, 647, 741, 148, 63], [229, 157, 643, 12, 21, 743, 156, 447], [149, 165, 222, 231, 639, 239, 535, 255], [429, 324, 228, 333, 263, 14, 439, 543], [430, 455, 431, 39, 551, 71, 55, 22]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K0 : part 21 [740] [325, 428, 53, 237, 20, 247, 635] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K1 : part 21 [740] [451, 230, 28, 30, 647, 741, 148, 63] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K2 : part 21 [740] [229, 157, 643, 12, 21, 743, 156, 447] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K3 : part 21 [740] [149, 165, 222, 231, 639, 239, 535, 255] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K4 : part 21 [740] [429, 324, 228, 333, 263, 14, 439, 543] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21X740K5 : part 21 [740] [430, 455, 431, 39, 551, 71, 55, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path21X740 : pathTest 21 [740] = false := by
  apply groups_sound (groups:=[[325, 428, 53, 237, 20, 247, 635], [451, 230, 28, 30, 647, 741, 148, 63], [229, 157, 643, 12, 21, 743, 156, 447], [149, 165, 222, 231, 639, 239, 535, 255], [429, 324, 228, 333, 263, 14, 439, 543], [430, 455, 431, 39, 551, 71, 55, 22]]) (hp:=BoardBPad21X740Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad21X740K0
  · exact BoardBPad21X740K1
  · exact BoardBPad21X740K2
  · exact BoardBPad21X740K3
  · exact BoardBPad21X740K4
  · exact BoardBPad21X740K5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3AAA : part 21 [] [740] = false := singleton_complete (c:=21) (p:=[]) (i:=740) path21X740

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3AAB : part 21 [] [847] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3AA : part 21 [] [740, 847] = false := joinFalseParts (c:=21) (p:=[]) (a:=[740]) (b:=[847]) BoardBPad21K3AAA BoardBPad21K3AAB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3AB : part 21 [] [71, 430] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3A : part 21 [] [740, 847, 71, 430] = false := joinFalseParts (c:=21) (p:=[]) (a:=[740, 847]) (b:=[71, 430]) BoardBPad21K3AA BoardBPad21K3AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3B : part 21 [] [149, 14, 21, 653] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K3 : part 21 [] [740, 847, 71, 430, 149, 14, 21, 653] = false := joinFalseParts (c:=21) (p:=[]) (a:=[740, 847, 71, 430]) (b:=[149, 14, 21, 653]) BoardBPad21K3A BoardBPad21K3B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4AAA : part 21 [] [164] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4AAB : part 21 [] [60] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4AA : part 21 [] [164, 60] = false := joinFalseParts (c:=21) (p:=[]) (a:=[164]) (b:=[60]) BoardBPad21K4AAA BoardBPad21K4AAB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4AB : part 21 [] [156, 431] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4A : part 21 [] [164, 60, 156, 431] = false := joinFalseParts (c:=21) (p:=[]) (a:=[164, 60]) (b:=[156, 431]) BoardBPad21K4AA BoardBPad21K4AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4B : part 21 [] [228, 237, 79, 247] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K4 : part 21 [] [164, 60, 156, 431, 228, 237, 79, 247] = false := joinFalseParts (c:=21) (p:=[]) (a:=[164, 60, 156, 431]) (b:=[228, 237, 79, 247]) BoardBPad21K4A BoardBPad21K4B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K5 : part 21 [] [165, 455, 229, 429, 333, 271, 647, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad21K6 : part 21 [] [325, 542, 357, 324, 230, 559, 239] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path21 : pathTest 21 [] = false := by
  apply groups_sound (groups:=[[446, 254, 463, 173, 428, 20, 655], [741, 356, 551, 231, 12, 222, 439, 148], [459, 69, 62, 39, 28, 30, 55, 22], [740, 847, 71, 430, 149, 14, 21, 653], [164, 60, 156, 431, 228, 237, 79, 247], [165, 455, 229, 429, 333, 271, 647, 535], [325, 542, 357, 324, 230, 559, 239]]) (hp:=BoardBPad21Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad21K0
  · exact BoardBPad21K1
  · exact BoardBPad21K2
  · exact BoardBPad21K3
  · exact BoardBPad21K4
  · exact BoardBPad21K5
  · exact BoardBPad21K6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state21 : stateTest 21 = false := by rw [←pathRoot]; exact path21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23Cover : replayPath 23 [] ([[172, 428, 229, 71, 855, 87, 246], [949, 325, 429, 455, 431, 567, 279], [948, 28, 62, 551, 467, 22, 661], [740, 446, 254, 30, 951, 149, 645], [164, 165, 357, 230, 14, 21, 55, 439], [462, 78, 542, 333, 79, 39, 647, 535], [60, 173, 12, 20, 237, 231, 663], [356, 324, 270, 181, 559, 239, 54], [558, 156, 69, 430, 463, 148, 438], [741, 950, 228, 222, 271, 471, 534, 247]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K0 : part 23 [] [172, 428, 229, 71, 855, 87, 246] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K1 : part 23 [] [949, 325, 429, 455, 431, 567, 279] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K2 : part 23 [] [948, 28, 62, 551, 467, 22, 661] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K3 : part 23 [] [740, 446, 254, 30, 951, 149, 645] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K4 : part 23 [] [164, 165, 357, 230, 14, 21, 55, 439] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K5 : part 23 [] [462, 78, 542, 333, 79, 39, 647, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K6 : part 23 [] [60, 173, 12, 20, 237, 231, 663] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K7 : part 23 [] [356, 324, 270, 181, 559, 239, 54] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K8 : part 23 [] [558, 156, 69, 430, 463, 148, 438] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad23K9 : part 23 [] [741, 950, 228, 222, 271, 471, 534, 247] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path23 : pathTest 23 [] = false := by
  apply groups_sound (groups:=[[172, 428, 229, 71, 855, 87, 246], [949, 325, 429, 455, 431, 567, 279], [948, 28, 62, 551, 467, 22, 661], [740, 446, 254, 30, 951, 149, 645], [164, 165, 357, 230, 14, 21, 55, 439], [462, 78, 542, 333, 79, 39, 647, 535], [60, 173, 12, 20, 237, 231, 663], [356, 324, 270, 181, 559, 239, 54], [558, 156, 69, 430, 463, 148, 438], [741, 950, 228, 222, 271, 471, 534, 247]]) (hp:=BoardBPad23Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad23K0
  · exact BoardBPad23K1
  · exact BoardBPad23K2
  · exact BoardBPad23K3
  · exact BoardBPad23K4
  · exact BoardBPad23K5
  · exact BoardBPad23K6
  · exact BoardBPad23K7
  · exact BoardBPad23K8
  · exact BoardBPad23K9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state23 : stateTest 23 = false := by rw [←pathRoot]; exact path23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue11 : W := ⟨0x3fff7ffefffc00000000000fffdfff87187187187187187187187187187187187187187186038c07180e301c6038c07180e301c6038c07180e000000ffeffe000000000000000000000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit31 : FirstState := ⟨12,0,42,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue11,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching31 : firstState 31 = cellLit31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state31 : stateTest 31 = false := by
  unfold stateTest
  rw [matching31]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 42 0x118c6318c6318c631 cellLit31.v = false
  have test : forceWs cellLit31.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 42 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit31.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue12 : W := ⟨0x7ffefffdfff80000000000000000000000fffdfffb81b81b81b81b81b81b81b81b81b81b81b81b81b819803b007600ec01d803b007600ec01d803b007600effeffe000000000000000000000000000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit39 : FirstState := ⟨12,0,44,20231911755523573297,[packedValue12,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching39 : firstState 39 = cellLit39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state39 : stateTest 39 = false := by
  unfold stateTest
  rw [matching39]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 44 0x118c6308c63084631 cellLit39.v = false
  have test : forceWs cellLit39.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 44 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit39.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44Cover : replayPath 44 [] ([[447, 157, 149, 223, 743, 222, 20], [639, 543, 247, 129, 428, 359, 143], [327, 61, 53, 350, 647, 28, 29], [439, 348, 349, 326, 165, 71, 237], [431, 451, 429, 455, 167, 127, 21], [325, 63, 535, 551, 324, 263, 15, 119], [638, 229, 159, 55, 228, 333, 30, 14], [39, 231, 430, 230, 239, 335, 31, 22]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K0AA : part 44 [] [447] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K0AB : part 44 [] [157, 149] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K0A : part 44 [] [447, 157, 149] = false := joinFalseParts (c:=44) (p:=[]) (a:=[447]) (b:=[157, 149]) BoardBPad44K0AA BoardBPad44K0AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K0B : part 44 [] [223, 743, 222, 20] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K0 : part 44 [] [447, 157, 149, 223, 743, 222, 20] = false := joinFalseParts (c:=44) (p:=[]) (a:=[447, 157, 149]) (b:=[223, 743, 222, 20]) BoardBPad44K0A BoardBPad44K0B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K1AA : part 44 [] [639] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K1AB : part 44 [] [543, 247] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K1A : part 44 [] [639, 543, 247] = false := joinFalseParts (c:=44) (p:=[]) (a:=[639]) (b:=[543, 247]) BoardBPad44K1AA BoardBPad44K1AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K1B : part 44 [] [129, 428, 359, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K1 : part 44 [] [639, 543, 247, 129, 428, 359, 143] = false := joinFalseParts (c:=44) (p:=[]) (a:=[639, 543, 247]) (b:=[129, 428, 359, 143]) BoardBPad44K1A BoardBPad44K1B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2AA : part 44 [] [327] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2ABA : part 44 [] [61] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2ABB : part 44 [] [53] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2AB : part 44 [] [61, 53] = false := joinFalseParts (c:=44) (p:=[]) (a:=[61]) (b:=[53]) BoardBPad44K2ABA BoardBPad44K2ABB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2A : part 44 [] [327, 61, 53] = false := joinFalseParts (c:=44) (p:=[]) (a:=[327]) (b:=[61, 53]) BoardBPad44K2AA BoardBPad44K2AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2B : part 44 [] [350, 647, 28, 29] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K2 : part 44 [] [327, 61, 53, 350, 647, 28, 29] = false := joinFalseParts (c:=44) (p:=[]) (a:=[327, 61, 53]) (b:=[350, 647, 28, 29]) BoardBPad44K2A BoardBPad44K2B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3AA : part 44 [] [439] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3ABA : part 44 [] [348] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3ABB : part 44 [] [349] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3AB : part 44 [] [348, 349] = false := joinFalseParts (c:=44) (p:=[]) (a:=[348]) (b:=[349]) BoardBPad44K3ABA BoardBPad44K3ABB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3A : part 44 [] [439, 348, 349] = false := joinFalseParts (c:=44) (p:=[]) (a:=[439]) (b:=[348, 349]) BoardBPad44K3AA BoardBPad44K3AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3B : part 44 [] [326, 165, 71, 237] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K3 : part 44 [] [439, 348, 349, 326, 165, 71, 237] = false := joinFalseParts (c:=44) (p:=[]) (a:=[439, 348, 349]) (b:=[326, 165, 71, 237]) BoardBPad44K3A BoardBPad44K3B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K4 : part 44 [] [431, 451, 429, 455, 167, 127, 21] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K5A : part 44 [] [325, 63, 535, 551] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K5B : part 44 [] [324, 263, 15, 119] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K5 : part 44 [] [325, 63, 535, 551, 324, 263, 15, 119] = false := joinFalseParts (c:=44) (p:=[]) (a:=[325, 63, 535, 551]) (b:=[324, 263, 15, 119]) BoardBPad44K5A BoardBPad44K5B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638Cover : replayPath 44 [638] ([[446, 430, 324, 28, 21, 551, 55], [325, 165, 222, 428, 239, 30, 22], [254, 62, 429, 230, 451, 263, 71], [542, 149, 431, 643, 647, 455, 247], [60, 229, 39, 333, 237, 14, 439], [156, 741, 231, 53, 228, 20, 535]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K0 : part 44 [638] [446, 430, 324, 28, 21, 551, 55] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K1 : part 44 [638] [325, 165, 222, 428, 239, 30, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K2 : part 44 [638] [254, 62, 429, 230, 451, 263, 71] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K3 : part 44 [638] [542, 149, 431, 643, 647, 455, 247] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K4 : part 44 [638] [60, 229, 39, 333, 237, 14, 439] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44X638K5 : part 44 [638] [156, 741, 231, 53, 228, 20, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path44X638 : pathTest 44 [638] = false := by
  apply groups_sound (groups:=[[446, 430, 324, 28, 21, 551, 55], [325, 165, 222, 428, 239, 30, 22], [254, 62, 429, 230, 451, 263, 71], [542, 149, 431, 643, 647, 455, 247], [60, 229, 39, 333, 237, 14, 439], [156, 741, 231, 53, 228, 20, 535]]) (hp:=BoardBPad44X638Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad44X638K0
  · exact BoardBPad44X638K1
  · exact BoardBPad44X638K2
  · exact BoardBPad44X638K3
  · exact BoardBPad44X638K4
  · exact BoardBPad44X638K5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6AAA : part 44 [] [638] = false := singleton_complete (c:=44) (p:=[]) (i:=638) path44X638

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6AAB : part 44 [] [229] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6AA : part 44 [] [638, 229] = false := joinFalseParts (c:=44) (p:=[]) (a:=[638]) (b:=[229]) BoardBPad44K6AAA BoardBPad44K6AAB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6AB : part 44 [] [159, 55] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6A : part 44 [] [638, 229, 159, 55] = false := joinFalseParts (c:=44) (p:=[]) (a:=[638, 229]) (b:=[159, 55]) BoardBPad44K6AA BoardBPad44K6AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6B : part 44 [] [228, 333, 30, 14] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K6 : part 44 [] [638, 229, 159, 55, 228, 333, 30, 14] = false := joinFalseParts (c:=44) (p:=[]) (a:=[638, 229, 159, 55]) (b:=[228, 333, 30, 14]) BoardBPad44K6A BoardBPad44K6B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad44K7 : part 44 [] [39, 231, 430, 230, 239, 335, 31, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path44 : pathTest 44 [] = false := by
  apply groups_sound (groups:=[[447, 157, 149, 223, 743, 222, 20], [639, 543, 247, 129, 428, 359, 143], [327, 61, 53, 350, 647, 28, 29], [439, 348, 349, 326, 165, 71, 237], [431, 451, 429, 455, 167, 127, 21], [325, 63, 535, 551, 324, 263, 15, 119], [638, 229, 159, 55, 228, 333, 30, 14], [39, 231, 430, 230, 239, 335, 31, 22]]) (hp:=BoardBPad44Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad44K0
  · exact BoardBPad44K1
  · exact BoardBPad44K2
  · exact BoardBPad44K3
  · exact BoardBPad44K4
  · exact BoardBPad44K5
  · exact BoardBPad44K6
  · exact BoardBPad44K7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state44 : stateTest 44 = false := by rw [←pathRoot]; exact path44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45Cover : replayPath 45 [] ([[458, 150, 324, 12, 270, 239, 743], [462, 654, 231, 55, 174, 271, 71, 359], [638, 439, 228, 247, 165, 237, 551], [158, 63, 751, 28, 21, 559, 119, 164], [156, 350, 230, 535, 172, 451, 143, 646], [447, 430, 428, 13, 78, 367, 335], [61, 148, 326, 29, 173, 15, 127], [325, 349, 431, 129, 366, 22, 175], [459, 429, 327, 655, 30, 14, 263, 166], [750, 53, 39, 463, 222, 31, 455], [229, 157, 149, 159, 333, 79, 647], [348, 639, 543, 558, 20, 223, 167]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458Cover : replayPath 45 [458] ([[228, 21, 29, 556, 327, 174, 71, 263], [428, 76, 30, 652, 431, 335, 167, 359], [324, 430, 173, 653, 231, 31, 143, 551], [28, 333, 237, 14, 366, 15, 271, 647], [20, 365, 269, 172, 558, 79, 367, 743], [128, 364, 165, 557, 654, 119, 455, 175], [429, 326, 222, 22, 78, 223, 559], [325, 230, 268, 749, 750, 127, 655], [129, 229, 77, 748, 270, 239, 751]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K0 : part 45 [458] [228, 21, 29, 556, 327, 174, 71, 263] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K1 : part 45 [458] [428, 76, 30, 652, 431, 335, 167, 359] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K2 : part 45 [458] [324, 430, 173, 653, 231, 31, 143, 551] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K3 : part 45 [458] [28, 333, 237, 14, 366, 15, 271, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K4 : part 45 [458] [20, 365, 269, 172, 558, 79, 367, 743] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K5 : part 45 [458] [128, 364, 165, 557, 654, 119, 455, 175] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K6 : part 45 [458] [429, 326, 222, 22, 78, 223, 559] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K7 : part 45 [458] [325, 230, 268, 749, 750, 127, 655] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X458K8 : part 45 [458] [129, 229, 77, 748, 270, 239, 751] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45X458 : pathTest 45 [458] = false := by
  apply groups_sound (groups:=[[228, 21, 29, 556, 327, 174, 71, 263], [428, 76, 30, 652, 431, 335, 167, 359], [324, 430, 173, 653, 231, 31, 143, 551], [28, 333, 237, 14, 366, 15, 271, 647], [20, 365, 269, 172, 558, 79, 367, 743], [128, 364, 165, 557, 654, 119, 455, 175], [429, 326, 222, 22, 78, 223, 559], [325, 230, 268, 749, 750, 127, 655], [129, 229, 77, 748, 270, 239, 751]]) (hp:=BoardBPad45X458Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45X458K0
  · exact BoardBPad45X458K1
  · exact BoardBPad45X458K2
  · exact BoardBPad45X458K3
  · exact BoardBPad45X458K4
  · exact BoardBPad45X458K5
  · exact BoardBPad45X458K6
  · exact BoardBPad45X458K7
  · exact BoardBPad45X458K8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K0AA : part 45 [] [458] = false := singleton_complete (c:=45) (p:=[]) (i:=458) path45X458

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K0AB : part 45 [] [150, 324] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K0A : part 45 [] [458, 150, 324] = false := joinFalseParts (c:=45) (p:=[]) (a:=[458]) (b:=[150, 324]) BoardBPad45K0AA BoardBPad45K0AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K0B : part 45 [] [12, 270, 239, 743] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K0 : part 45 [] [458, 150, 324, 12, 270, 239, 743] = false := joinFalseParts (c:=45) (p:=[]) (a:=[458, 150, 324]) (b:=[12, 270, 239, 743]) BoardBPad45K0A BoardBPad45K0B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K1AA : part 45 [] [462, 654] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K1AB : part 45 [] [231, 55] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K1A : part 45 [] [462, 654, 231, 55] = false := joinFalseParts (c:=45) (p:=[]) (a:=[462, 654]) (b:=[231, 55]) BoardBPad45K1AA BoardBPad45K1AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K1B : part 45 [] [174, 271, 71, 359] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K1 : part 45 [] [462, 654, 231, 55, 174, 271, 71, 359] = false := joinFalseParts (c:=45) (p:=[]) (a:=[462, 654, 231, 55]) (b:=[174, 271, 71, 359]) BoardBPad45K1A BoardBPad45K1B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638Cover : replayPath 45 [638] ([[60, 429, 741, 222, 231, 22, 455], [748, 172, 558, 148, 14, 463, 655], [156, 62, 21, 53, 39, 79, 647], [446, 325, 149, 270, 237, 55, 439, 551], [324, 12, 230, 165, 333, 239, 535], [749, 462, 430, 654, 30, 643, 71], [428, 542, 650, 78, 459, 247, 559], [228, 28, 229, 173, 431, 651, 263], [458, 254, 20, 740, 164, 451, 271]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K0AA : part 45 [638] [60] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K0AB : part 45 [638] [429, 741] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K0A : part 45 [638] [60, 429, 741] = false := joinFalseParts (c:=45) (p:=[638]) (a:=[60]) (b:=[429, 741]) BoardBPad45X638K0AA BoardBPad45X638K0AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K0B : part 45 [638] [222, 231, 22, 455] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K0 : part 45 [638] [60, 429, 741, 222, 231, 22, 455] = false := joinFalseParts (c:=45) (p:=[638]) (a:=[60, 429, 741]) (b:=[222, 231, 22, 455]) BoardBPad45X638K0A BoardBPad45X638K0B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K1 : part 45 [638] [748, 172, 558, 148, 14, 463, 655] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K2 : part 45 [638] [156, 62, 21, 53, 39, 79, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K3 : part 45 [638] [446, 325, 149, 270, 237, 55, 439, 551] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K4 : part 45 [638] [324, 12, 230, 165, 333, 239, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K5 : part 45 [638] [749, 462, 430, 654, 30, 643, 71] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K6 : part 45 [638] [428, 542, 650, 78, 459, 247, 559] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K7 : part 45 [638] [228, 28, 229, 173, 431, 651, 263] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X638K8 : part 45 [638] [458, 254, 20, 740, 164, 451, 271] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45X638 : pathTest 45 [638] = false := by
  apply groups_sound (groups:=[[60, 429, 741, 222, 231, 22, 455], [748, 172, 558, 148, 14, 463, 655], [156, 62, 21, 53, 39, 79, 647], [446, 325, 149, 270, 237, 55, 439, 551], [324, 12, 230, 165, 333, 239, 535], [749, 462, 430, 654, 30, 643, 71], [428, 542, 650, 78, 459, 247, 559], [228, 28, 229, 173, 431, 651, 263], [458, 254, 20, 740, 164, 451, 271]]) (hp:=BoardBPad45X638Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45X638K0
  · exact BoardBPad45X638K1
  · exact BoardBPad45X638K2
  · exact BoardBPad45X638K3
  · exact BoardBPad45X638K4
  · exact BoardBPad45X638K5
  · exact BoardBPad45X638K6
  · exact BoardBPad45X638K7
  · exact BoardBPad45X638K8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K2AA : part 45 [] [638] = false := singleton_complete (c:=45) (p:=[]) (i:=638) path45X638

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K2AB : part 45 [] [439, 228] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K2A : part 45 [] [638, 439, 228] = false := joinFalseParts (c:=45) (p:=[]) (a:=[638]) (b:=[439, 228]) BoardBPad45K2AA BoardBPad45K2AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K2B : part 45 [] [247, 165, 237, 551] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K2 : part 45 [] [638, 439, 228, 247, 165, 237, 551] = false := joinFalseParts (c:=45) (p:=[]) (a:=[638, 439, 228]) (b:=[247, 165, 237, 551]) BoardBPad45K2A BoardBPad45K2B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K3AA : part 45 [] [158, 63] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K3AB : part 45 [] [751, 28] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K3A : part 45 [] [158, 63, 751, 28] = false := joinFalseParts (c:=45) (p:=[]) (a:=[158, 63]) (b:=[751, 28]) BoardBPad45K3AA BoardBPad45K3AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K3B : part 45 [] [21, 559, 119, 164] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K3 : part 45 [] [158, 63, 751, 28, 21, 559, 119, 164] = false := joinFalseParts (c:=45) (p:=[]) (a:=[158, 63, 751, 28]) (b:=[21, 559, 119, 164]) BoardBPad45K3A BoardBPad45K3B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156Cover : replayPath 45 [156] ([[454, 431, 39, 70, 127, 167, 359], [229, 13, 247, 222, 151, 155, 639], [325, 231, 455, 237, 55, 263, 638, 543], [53, 428, 647, 333, 131, 551, 335, 255], [646, 228, 28, 327, 443, 239, 31, 71], [430, 162, 29, 21, 159, 135, 15, 447], [429, 230, 550, 358, 163, 143, 149, 63], [439, 451, 262, 535, 30, 119, 223, 351]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K0 : part 45 [156] [454, 431, 39, 70, 127, 167, 359] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K1 : part 45 [156] [229, 13, 247, 222, 151, 155, 639] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K2 : part 45 [156] [325, 231, 455, 237, 55, 263, 638, 543] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K3AA : part 45 [156] [53, 428] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K3AB : part 45 [156] [647, 333] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K3A : part 45 [156] [53, 428, 647, 333] = false := joinFalseParts (c:=45) (p:=[156]) (a:=[53, 428]) (b:=[647, 333]) BoardBPad45X156K3AA BoardBPad45X156K3AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K3B : part 45 [156] [131, 551, 335, 255] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K3 : part 45 [156] [53, 428, 647, 333, 131, 551, 335, 255] = false := joinFalseParts (c:=45) (p:=[156]) (a:=[53, 428, 647, 333]) (b:=[131, 551, 335, 255]) BoardBPad45X156K3A BoardBPad45X156K3B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K4AA : part 45 [156] [646, 228] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K4AB : part 45 [156] [28, 327] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K4A : part 45 [156] [646, 228, 28, 327] = false := joinFalseParts (c:=45) (p:=[156]) (a:=[646, 228]) (b:=[28, 327]) BoardBPad45X156K4AA BoardBPad45X156K4AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K4B : part 45 [156] [443, 239, 31, 71] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K4 : part 45 [156] [646, 228, 28, 327, 443, 239, 31, 71] = false := joinFalseParts (c:=45) (p:=[156]) (a:=[646, 228, 28, 327]) (b:=[443, 239, 31, 71]) BoardBPad45X156K4A BoardBPad45X156K4B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K5 : part 45 [156] [430, 162, 29, 21, 159, 135, 15, 447] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K6 : part 45 [156] [429, 230, 550, 358, 163, 143, 149, 63] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X156K7 : part 45 [156] [439, 451, 262, 535, 30, 119, 223, 351] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45X156 : pathTest 45 [156] = false := by
  apply groups_sound (groups:=[[454, 431, 39, 70, 127, 167, 359], [229, 13, 247, 222, 151, 155, 639], [325, 231, 455, 237, 55, 263, 638, 543], [53, 428, 647, 333, 131, 551, 335, 255], [646, 228, 28, 327, 443, 239, 31, 71], [430, 162, 29, 21, 159, 135, 15, 447], [429, 230, 550, 358, 163, 143, 149, 63], [439, 451, 262, 535, 30, 119, 223, 351]]) (hp:=BoardBPad45X156Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45X156K0
  · exact BoardBPad45X156K1
  · exact BoardBPad45X156K2
  · exact BoardBPad45X156K3
  · exact BoardBPad45X156K4
  · exact BoardBPad45X156K5
  · exact BoardBPad45X156K6
  · exact BoardBPad45X156K7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4AAA : part 45 [] [156] = false := singleton_complete (c:=45) (p:=[]) (i:=156) path45X156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4AAB : part 45 [] [350] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4AA : part 45 [] [156, 350] = false := joinFalseParts (c:=45) (p:=[]) (a:=[156]) (b:=[350]) BoardBPad45K4AAA BoardBPad45K4AAB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4AB : part 45 [] [230, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4A : part 45 [] [156, 350, 230, 535] = false := joinFalseParts (c:=45) (p:=[]) (a:=[156, 350]) (b:=[230, 535]) BoardBPad45K4AA BoardBPad45K4AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4B : part 45 [] [172, 451, 143, 646] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K4 : part 45 [] [156, 350, 230, 535, 172, 451, 143, 646] = false := joinFalseParts (c:=45) (p:=[]) (a:=[156, 350, 230, 535]) (b:=[172, 451, 143, 646]) BoardBPad45K4A BoardBPad45K4B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K5AA : part 45 [] [447] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K5AB : part 45 [] [430, 428] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K5A : part 45 [] [447, 430, 428] = false := joinFalseParts (c:=45) (p:=[]) (a:=[447]) (b:=[430, 428]) BoardBPad45K5AA BoardBPad45K5AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K5B : part 45 [] [13, 78, 367, 335] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K5 : part 45 [] [447, 430, 428, 13, 78, 367, 335] = false := joinFalseParts (c:=45) (p:=[]) (a:=[447, 430, 428]) (b:=[13, 78, 367, 335]) BoardBPad45K5A BoardBPad45K5B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61Cover : replayPath 45 [61] ([[156, 429, 78, 129, 655, 67, 559], [748, 654, 30, 28, 164, 75, 71, 79], [348, 229, 14, 333, 174, 39, 47], [542, 462, 430, 173, 431, 451, 647], [228, 325, 558, 150, 12, 53, 15, 143], [749, 158, 149, 165, 459, 55, 175, 167], [324, 148, 74, 741, 535, 463, 455, 13], [428, 458, 172, 237, 439, 646, 551, 166]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K0 : part 45 [61] [156, 429, 78, 129, 655, 67, 559] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K1 : part 45 [61] [748, 654, 30, 28, 164, 75, 71, 79] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K2 : part 45 [61] [348, 229, 14, 333, 174, 39, 47] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K3 : part 45 [61] [542, 462, 430, 173, 431, 451, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K4 : part 45 [61] [228, 325, 558, 150, 12, 53, 15, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K5 : part 45 [61] [749, 158, 149, 165, 459, 55, 175, 167] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K6 : part 45 [61] [324, 148, 74, 741, 535, 463, 455, 13] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X61K7 : part 45 [61] [428, 458, 172, 237, 439, 646, 551, 166] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45X61 : pathTest 45 [61] = false := by
  apply groups_sound (groups:=[[156, 429, 78, 129, 655, 67, 559], [748, 654, 30, 28, 164, 75, 71, 79], [348, 229, 14, 333, 174, 39, 47], [542, 462, 430, 173, 431, 451, 647], [228, 325, 558, 150, 12, 53, 15, 143], [749, 158, 149, 165, 459, 55, 175, 167], [324, 148, 74, 741, 535, 463, 455, 13], [428, 458, 172, 237, 439, 646, 551, 166]]) (hp:=BoardBPad45X61Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45X61K0
  · exact BoardBPad45X61K1
  · exact BoardBPad45X61K2
  · exact BoardBPad45X61K3
  · exact BoardBPad45X61K4
  · exact BoardBPad45X61K5
  · exact BoardBPad45X61K6
  · exact BoardBPad45X61K7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K6AA : part 45 [] [61] = false := singleton_complete (c:=45) (p:=[]) (i:=61) path45X61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K6AB : part 45 [] [148, 326] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K6A : part 45 [] [61, 148, 326] = false := joinFalseParts (c:=45) (p:=[]) (a:=[61]) (b:=[148, 326]) BoardBPad45K6AA BoardBPad45K6AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K6B : part 45 [] [29, 173, 15, 127] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K6 : part 45 [] [61, 148, 326, 29, 173, 15, 127] = false := joinFalseParts (c:=45) (p:=[]) (a:=[61, 148, 326]) (b:=[29, 173, 15, 127]) BoardBPad45K6A BoardBPad45K6B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K7AA : part 45 [] [325] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K7AB : part 45 [] [349, 431] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K7A : part 45 [] [325, 349, 431] = false := joinFalseParts (c:=45) (p:=[]) (a:=[325]) (b:=[349, 431]) BoardBPad45K7AA BoardBPad45K7AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K7B : part 45 [] [129, 366, 22, 175] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K7 : part 45 [] [325, 349, 431, 129, 366, 22, 175] = false := joinFalseParts (c:=45) (p:=[]) (a:=[325, 349, 431]) (b:=[129, 366, 22, 175]) BoardBPad45K7A BoardBPad45K7B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K8AA : part 45 [] [459, 429] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K8AB : part 45 [] [327, 655] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K8A : part 45 [] [459, 429, 327, 655] = false := joinFalseParts (c:=45) (p:=[]) (a:=[459, 429]) (b:=[327, 655]) BoardBPad45K8AA BoardBPad45K8AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K8B : part 45 [] [30, 14, 263, 166] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K8 : part 45 [] [459, 429, 327, 655, 30, 14, 263, 166] = false := joinFalseParts (c:=45) (p:=[]) (a:=[459, 429, 327, 655]) (b:=[30, 14, 263, 166]) BoardBPad45K8A BoardBPad45K8B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K9AA : part 45 [] [750] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K9AB : part 45 [] [53, 39] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K9A : part 45 [] [750, 53, 39] = false := joinFalseParts (c:=45) (p:=[]) (a:=[750]) (b:=[53, 39]) BoardBPad45K9AA BoardBPad45K9AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K9B : part 45 [] [463, 222, 31, 455] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K9 : part 45 [] [750, 53, 39, 463, 222, 31, 455] = false := joinFalseParts (c:=45) (p:=[]) (a:=[750, 53, 39]) (b:=[463, 222, 31, 455]) BoardBPad45K9A BoardBPad45K9B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K10AA : part 45 [] [229] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K10AB : part 45 [] [157, 149] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K10A : part 45 [] [229, 157, 149] = false := joinFalseParts (c:=45) (p:=[]) (a:=[229]) (b:=[157, 149]) BoardBPad45K10AA BoardBPad45K10AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K10B : part 45 [] [159, 333, 79, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K10 : part 45 [] [229, 157, 149, 159, 333, 79, 647] = false := joinFalseParts (c:=45) (p:=[]) (a:=[229, 157, 149]) (b:=[159, 333, 79, 647]) BoardBPad45K10A BoardBPad45K10B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348Cover : replayPath 45 [348] ([[450, 13, 647, 237, 31, 71, 167], [454, 550, 166, 14, 443, 119, 255], [53, 535, 165, 455, 239, 351, 447], [646, 358, 157, 164, 223, 15, 543], [439, 231, 262, 70, 335, 263, 638], [451, 431, 39, 55, 127, 551, 63], [429, 247, 12, 21, 343, 359, 159], [149, 230, 129, 29, 327, 639, 143]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K0 : part 45 [348] [450, 13, 647, 237, 31, 71, 167] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K1 : part 45 [348] [454, 550, 166, 14, 443, 119, 255] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K2 : part 45 [348] [53, 535, 165, 455, 239, 351, 447] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K3 : part 45 [348] [646, 358, 157, 164, 223, 15, 543] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K4 : part 45 [348] [439, 231, 262, 70, 335, 263, 638] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K5 : part 45 [348] [451, 431, 39, 55, 127, 551, 63] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K6 : part 45 [348] [429, 247, 12, 21, 343, 359, 159] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45X348K7 : part 45 [348] [149, 230, 129, 29, 327, 639, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45X348 : pathTest 45 [348] = false := by
  apply groups_sound (groups:=[[450, 13, 647, 237, 31, 71, 167], [454, 550, 166, 14, 443, 119, 255], [53, 535, 165, 455, 239, 351, 447], [646, 358, 157, 164, 223, 15, 543], [439, 231, 262, 70, 335, 263, 638], [451, 431, 39, 55, 127, 551, 63], [429, 247, 12, 21, 343, 359, 159], [149, 230, 129, 29, 327, 639, 143]]) (hp:=BoardBPad45X348Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45X348K0
  · exact BoardBPad45X348K1
  · exact BoardBPad45X348K2
  · exact BoardBPad45X348K3
  · exact BoardBPad45X348K4
  · exact BoardBPad45X348K5
  · exact BoardBPad45X348K6
  · exact BoardBPad45X348K7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K11AA : part 45 [] [348] = false := singleton_complete (c:=45) (p:=[]) (i:=348) path45X348

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K11AB : part 45 [] [639, 543] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K11A : part 45 [] [348, 639, 543] = false := joinFalseParts (c:=45) (p:=[]) (a:=[348]) (b:=[639, 543]) BoardBPad45K11AA BoardBPad45K11AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K11B : part 45 [] [558, 20, 223, 167] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad45K11 : part 45 [] [348, 639, 543, 558, 20, 223, 167] = false := joinFalseParts (c:=45) (p:=[]) (a:=[348, 639, 543]) (b:=[558, 20, 223, 167]) BoardBPad45K11A BoardBPad45K11B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path45 : pathTest 45 [] = false := by
  apply groups_sound (groups:=[[458, 150, 324, 12, 270, 239, 743], [462, 654, 231, 55, 174, 271, 71, 359], [638, 439, 228, 247, 165, 237, 551], [158, 63, 751, 28, 21, 559, 119, 164], [156, 350, 230, 535, 172, 451, 143, 646], [447, 430, 428, 13, 78, 367, 335], [61, 148, 326, 29, 173, 15, 127], [325, 349, 431, 129, 366, 22, 175], [459, 429, 327, 655, 30, 14, 263, 166], [750, 53, 39, 463, 222, 31, 455], [229, 157, 149, 159, 333, 79, 647], [348, 639, 543, 558, 20, 223, 167]]) (hp:=BoardBPad45Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad45K0
  · exact BoardBPad45K1
  · exact BoardBPad45K2
  · exact BoardBPad45K3
  · exact BoardBPad45K4
  · exact BoardBPad45K5
  · exact BoardBPad45K6
  · exact BoardBPad45K7
  · exact BoardBPad45K8
  · exact BoardBPad45K9
  · exact BoardBPad45K10
  · exact BoardBPad45K11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state45 : stateTest 45 = false := by rw [←pathRoot]; exact path45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46Cover : replayPath 46 [] ([[172, 429, 39, 129, 29, 223, 743], [173, 175, 63, 228, 159, 239, 647], [174, 430, 231, 428, 165, 14, 119, 359], [558, 348, 439, 247, 222, 335, 143], [270, 157, 271, 543, 28, 237, 31, 167], [325, 61, 53, 230, 535, 30, 127, 263], [366, 559, 349, 326, 333, 451, 551, 71], [638, 639, 431, 367, 350, 55, 455, 22], [229, 447, 327, 149, 324, 20, 21, 15]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K0 : part 46 [] [172, 429, 39, 129, 29, 223, 743] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K1 : part 46 [] [173, 175, 63, 228, 159, 239, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K2 : part 46 [] [174, 430, 231, 428, 165, 14, 119, 359] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K3 : part 46 [] [558, 348, 439, 247, 222, 335, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K4 : part 46 [] [270, 157, 271, 543, 28, 237, 31, 167] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K5 : part 46 [] [325, 61, 53, 230, 535, 30, 127, 263] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K6 : part 46 [] [366, 559, 349, 326, 333, 451, 551, 71] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K7 : part 46 [] [638, 639, 431, 367, 350, 55, 455, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad46K8 : part 46 [] [229, 447, 327, 149, 324, 20, 21, 15] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path46 : pathTest 46 [] = false := by
  apply groups_sound (groups:=[[172, 429, 39, 129, 29, 223, 743], [173, 175, 63, 228, 159, 239, 647], [174, 430, 231, 428, 165, 14, 119, 359], [558, 348, 439, 247, 222, 335, 143], [270, 157, 271, 543, 28, 237, 31, 167], [325, 61, 53, 230, 535, 30, 127, 263], [366, 559, 349, 326, 333, 451, 551, 71], [638, 639, 431, 367, 350, 55, 455, 22], [229, 447, 327, 149, 324, 20, 21, 15]]) (hp:=BoardBPad46Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad46K0
  · exact BoardBPad46K1
  · exact BoardBPad46K2
  · exact BoardBPad46K3
  · exact BoardBPad46K4
  · exact BoardBPad46K5
  · exact BoardBPad46K6
  · exact BoardBPad46K7
  · exact BoardBPad46K8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state46 : stateTest 46 = false := by rw [←pathRoot]; exact path46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47Cover : replayPath 47 [] ([[172, 350, 431, 271, 15, 119], [156, 349, 447, 247, 175, 567, 167, 551], [348, 149, 86, 543, 165, 223, 143], [174, 53, 21, 30, 327, 646, 263], [148, 157, 13, 181, 439, 742, 359], [558, 429, 374, 182, 22, 127, 262], [428, 20, 29, 639, 55, 451, 71], [228, 662, 278, 450, 535, 454, 455], [324, 229, 129, 14, 367, 239, 358], [270, 158, 430, 237, 759, 335, 375], [173, 758, 566, 333, 467, 166, 183], [638, 12, 150, 63, 31, 471, 647], [28, 466, 230, 222, 164, 663, 743], [366, 470, 326, 39, 159, 70, 279], [61, 325, 180, 231, 559, 87, 550]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K0 : part 47 [] [172, 350, 431, 271, 15, 119] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K1 : part 47 [] [156, 349, 447, 247, 175, 567, 167, 551] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K2 : part 47 [] [348, 149, 86, 543, 165, 223, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K3 : part 47 [] [174, 53, 21, 30, 327, 646, 263] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K4 : part 47 [] [148, 157, 13, 181, 439, 742, 359] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K5 : part 47 [] [558, 429, 374, 182, 22, 127, 262] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K6 : part 47 [] [428, 20, 29, 639, 55, 451, 71] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K7 : part 47 [] [228, 662, 278, 450, 535, 454, 455] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K8 : part 47 [] [324, 229, 129, 14, 367, 239, 358] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K9 : part 47 [] [270, 158, 430, 237, 759, 335, 375] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K10 : part 47 [] [173, 758, 566, 333, 467, 166, 183] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K11 : part 47 [] [638, 12, 150, 63, 31, 471, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K12 : part 47 [] [28, 466, 230, 222, 164, 663, 743] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K13 : part 47 [] [366, 470, 326, 39, 159, 70, 279] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad47K14 : part 47 [] [61, 325, 180, 231, 559, 87, 550] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path47 : pathTest 47 [] = false := by
  apply groups_sound (groups:=[[172, 350, 431, 271, 15, 119], [156, 349, 447, 247, 175, 567, 167, 551], [348, 149, 86, 543, 165, 223, 143], [174, 53, 21, 30, 327, 646, 263], [148, 157, 13, 181, 439, 742, 359], [558, 429, 374, 182, 22, 127, 262], [428, 20, 29, 639, 55, 451, 71], [228, 662, 278, 450, 535, 454, 455], [324, 229, 129, 14, 367, 239, 358], [270, 158, 430, 237, 759, 335, 375], [173, 758, 566, 333, 467, 166, 183], [638, 12, 150, 63, 31, 471, 647], [28, 466, 230, 222, 164, 663, 743], [366, 470, 326, 39, 159, 70, 279], [61, 325, 180, 231, 559, 87, 550]]) (hp:=BoardBPad47Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad47K0
  · exact BoardBPad47K1
  · exact BoardBPad47K2
  · exact BoardBPad47K3
  · exact BoardBPad47K4
  · exact BoardBPad47K5
  · exact BoardBPad47K6
  · exact BoardBPad47K7
  · exact BoardBPad47K8
  · exact BoardBPad47K9
  · exact BoardBPad47K10
  · exact BoardBPad47K11
  · exact BoardBPad47K12
  · exact BoardBPad47K13
  · exact BoardBPad47K14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state47 : stateTest 47 = false := by rw [←pathRoot]; exact path47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue13 : W := ⟨0x1fff80000000fffc00000007ffefffdfff89389389389389389389389389389389389389389380438087010e021c0438087010e021c0438087010e000000000000000000ffe000000000000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit55 : FirstState := ⟨12,0,48,20231877670664193552,[packedValue0,packedValue1,packedValue2,packedValue13,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching55 : firstState 55 = cellLit55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state55 : stateTest 55 = false := by
  unfold stateTest
  rw [matching55]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 48 0x118c6118c6318c610 cellLit55.v = false
  have test : forceWs cellLit55.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 48 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit55.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue14 : W := ⟨0xfffc00000007ffe000000000000000fffdfff921921921921921921921921921921921921921921808b8117022e045c08b8117022e045c08b8117022e000000000000000ffe000000000ffe000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit63 : FirstState := ⟨12,0,50,20230786955129406001,[packedValue0,packedValue1,packedValue14,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching63 : firstState 63 = cellLit63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state63 : stateTest 63 = false := by
  unfold stateTest
  rw [matching63]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 50 0x118c2318c63184231 cellLit63.v = false
  have test : forceWs cellLit63.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 50 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit63.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue15 : W := ⟨0x3fff0000000000000000000fffdfff8418418418418418418418418418418418418418419113a227444e889d113a227444e889d113a227444effe000000000ffe000000000ffe000000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit71 : FirstState := ⟨12,0,52,20195884058016269873,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue15,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching71 : firstState 71 = cellLit71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state71 : stateTest 71 = false := by
  unfold stateTest
  rw [matching71]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 52 0x11846318c6308c631 cellLit71.v = false
  have test : forceWs cellLit71.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 52 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit71.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76Cover : replayPath 76 [] ([[451, 53, 543, 430, 326, 71, 237], [455, 39, 61, 551, 143, 324, 335], [439, 535, 325, 167, 228, 428, 222, 31], [647, 231, 229, 63, 230, 15, 119, 165], [447, 431, 429, 263, 151, 159, 333, 149], [639, 327, 247, 55, 350, 223, 29, 21], [743, 638, 131, 359, 135, 239, 127]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K0AA : part 76 [] [451] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K0AB : part 76 [] [53, 543] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K0A : part 76 [] [451, 53, 543] = false := joinFalseParts (c:=76) (p:=[]) (a:=[451]) (b:=[53, 543]) BoardBPad76K0AA BoardBPad76K0AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K0B : part 76 [] [430, 326, 71, 237] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K0 : part 76 [] [451, 53, 543, 430, 326, 71, 237] = false := joinFalseParts (c:=76) (p:=[]) (a:=[451, 53, 543]) (b:=[430, 326, 71, 237]) BoardBPad76K0A BoardBPad76K0B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K1 : part 76 [] [455, 39, 61, 551, 143, 324, 335] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K2A : part 76 [] [439, 535, 325, 167] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K2B : part 76 [] [228, 428, 222, 31] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K2 : part 76 [] [439, 535, 325, 167, 228, 428, 222, 31] = false := joinFalseParts (c:=76) (p:=[]) (a:=[439, 535, 325, 167]) (b:=[228, 428, 222, 31]) BoardBPad76K2A BoardBPad76K2B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K3 : part 76 [] [647, 231, 229, 63, 230, 15, 119, 165] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K4 : part 76 [] [447, 431, 429, 263, 151, 159, 333, 149] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K5 : part 76 [] [639, 327, 247, 55, 350, 223, 29, 21] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6AA : part 76 [] [743] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6ABA : part 76 [] [638] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6ABB : part 76 [] [131] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6AB : part 76 [] [638, 131] = false := joinFalseParts (c:=76) (p:=[]) (a:=[638]) (b:=[131]) BoardBPad76K6ABA BoardBPad76K6ABB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6A : part 76 [] [743, 638, 131] = false := joinFalseParts (c:=76) (p:=[]) (a:=[743]) (b:=[638, 131]) BoardBPad76K6AA BoardBPad76K6AB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6B : part 76 [] [359, 135, 239, 127] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad76K6 : part 76 [] [743, 638, 131, 359, 135, 239, 127] = false := joinFalseParts (c:=76) (p:=[]) (a:=[743, 638, 131]) (b:=[359, 135, 239, 127]) BoardBPad76K6A BoardBPad76K6B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path76 : pathTest 76 [] = false := by
  apply groups_sound (groups:=[[451, 53, 543, 430, 326, 71, 237], [455, 39, 61, 551, 143, 324, 335], [439, 535, 325, 167, 228, 428, 222, 31], [647, 231, 229, 63, 230, 15, 119, 165], [447, 431, 429, 263, 151, 159, 333, 149], [639, 327, 247, 55, 350, 223, 29, 21], [743, 638, 131, 359, 135, 239, 127]]) (hp:=BoardBPad76Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad76K0
  · exact BoardBPad76K1
  · exact BoardBPad76K2
  · exact BoardBPad76K3
  · exact BoardBPad76K4
  · exact BoardBPad76K5
  · exact BoardBPad76K6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state76 : stateTest 76 = false := by rw [←pathRoot]; exact path76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77Cover : replayPath 77 [] ([[260, 534, 335, 245, 367, 343, 175], [555, 20, 535, 47, 139, 439, 39], [261, 559, 332, 37, 437, 29, 79], [429, 430, 551, 22, 71, 647, 151], [252, 69, 334, 532, 463, 327, 135, 15], [333, 269, 431, 847, 655, 341, 143, 127], [533, 454, 229, 428, 221, 326, 167, 173]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K0 : part 77 [] [260, 534, 335, 245, 367, 343, 175] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K1 : part 77 [] [555, 20, 535, 47, 139, 439, 39] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K2 : part 77 [] [261, 559, 332, 37, 437, 29, 79] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K3 : part 77 [] [429, 430, 551, 22, 71, 647, 151] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K4 : part 77 [] [252, 69, 334, 532, 463, 327, 135, 15] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K5 : part 77 [] [333, 269, 431, 847, 655, 341, 143, 127] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad77K6 : part 77 [] [533, 454, 229, 428, 221, 326, 167, 173] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path77 : pathTest 77 [] = false := by
  apply groups_sound (groups:=[[260, 534, 335, 245, 367, 343, 175], [555, 20, 535, 47, 139, 439, 39], [261, 559, 332, 37, 437, 29, 79], [429, 430, 551, 22, 71, 647, 151], [252, 69, 334, 532, 463, 327, 135, 15], [333, 269, 431, 847, 655, 341, 143, 127], [533, 454, 229, 428, 221, 326, 167, 173]]) (hp:=BoardBPad77Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad77K0
  · exact BoardBPad77K1
  · exact BoardBPad77K2
  · exact BoardBPad77K3
  · exact BoardBPad77K4
  · exact BoardBPad77K5
  · exact BoardBPad77K6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state77 : stateTest 77 = false := by rw [←pathRoot]; exact path77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78Cover : replayPath 78 [] ([[638, 327, 326, 350, 559, 21, 22, 127], [459, 655, 428, 28, 237, 223, 151, 149], [325, 431, 230, 543, 20, 30, 135, 14], [229, 463, 228, 63, 333, 31, 79], [639, 348, 39, 131, 55, 335, 175], [53, 429, 751, 247, 29, 239, 143, 159], [447, 430, 349, 324, 129, 271, 173, 157], [439, 61, 231, 535, 222, 367, 15, 119]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K0 : part 78 [] [638, 327, 326, 350, 559, 21, 22, 127] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K1 : part 78 [] [459, 655, 428, 28, 237, 223, 151, 149] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K2 : part 78 [] [325, 431, 230, 543, 20, 30, 135, 14] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K3 : part 78 [] [229, 463, 228, 63, 333, 31, 79] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K4 : part 78 [] [639, 348, 39, 131, 55, 335, 175] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K5 : part 78 [] [53, 429, 751, 247, 29, 239, 143, 159] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K6 : part 78 [] [447, 430, 349, 324, 129, 271, 173, 157] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad78K7 : part 78 [] [439, 61, 231, 535, 222, 367, 15, 119] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path78 : pathTest 78 [] = false := by
  apply groups_sound (groups:=[[638, 327, 326, 350, 559, 21, 22, 127], [459, 655, 428, 28, 237, 223, 151, 149], [325, 431, 230, 543, 20, 30, 135, 14], [229, 463, 228, 63, 333, 31, 79], [639, 348, 39, 131, 55, 335, 175], [53, 429, 751, 247, 29, 239, 143, 159], [447, 430, 349, 324, 129, 271, 173, 157], [439, 61, 231, 535, 222, 367, 15, 119]]) (hp:=BoardBPad78Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad78K0
  · exact BoardBPad78K1
  · exact BoardBPad78K2
  · exact BoardBPad78K3
  · exact BoardBPad78K4
  · exact BoardBPad78K5
  · exact BoardBPad78K6
  · exact BoardBPad78K7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state78 : stateTest 78 = false := by rw [←pathRoot]; exact path78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue16 : W := ⟨0x7ffe0000000000000000001fffbfff0000fffdfffa0da0da0da0da0da0da0da0da0da0da0da0da0da0d84038807100e201c4038807100e201c4038807100e000000ffe000000000000000000000000ffeffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit79 : FirstState := ⟨12,0,54,19078991350395881009,[packedValue0,packedValue16,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching79 : firstState 79 = cellLit79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state79 : stateTest 79 = false := by
  unfold stateTest
  rw [matching79]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 54 0x108c6318c6118c631 cellLit79.v = false
  have test : forceWs cellLit79.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 54 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit79.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101Cover : replayPath 101 [] ([[749, 429, 230, 12, 559, 79, 535], [446, 62, 651, 228, 271, 21, 439, 55], [459, 463, 431, 324, 53, 655, 247, 22], [254, 60, 173, 428, 333, 30, 647], [325, 156, 430, 39, 222, 14, 239, 148], [542, 229, 149, 231, 28, 237, 20]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K0 : part 101 [] [749, 429, 230, 12, 559, 79, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K1 : part 101 [] [446, 62, 651, 228, 271, 21, 439, 55] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K2 : part 101 [] [459, 463, 431, 324, 53, 655, 247, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K3 : part 101 [] [254, 60, 173, 428, 333, 30, 647] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K4 : part 101 [] [325, 156, 430, 39, 222, 14, 239, 148] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad101K5 : part 101 [] [542, 229, 149, 231, 28, 237, 20] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path101 : pathTest 101 [] = false := by
  apply groups_sound (groups:=[[749, 429, 230, 12, 559, 79, 535], [446, 62, 651, 228, 271, 21, 439, 55], [459, 463, 431, 324, 53, 655, 247, 22], [254, 60, 173, 428, 333, 30, 647], [325, 156, 430, 39, 222, 14, 239, 148], [542, 229, 149, 231, 28, 237, 20]]) (hp:=BoardBPad101Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad101K0
  · exact BoardBPad101K1
  · exact BoardBPad101K2
  · exact BoardBPad101K3
  · exact BoardBPad101K4
  · exact BoardBPad101K5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state101 : stateTest 101 = false := by rw [←pathRoot]; exact path101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue17 : W := ⟨0x1fffbfff7ffe000000000e00e00e00e00e00e00e00e00e00e00e00e00e00e01fc03f807f00fe01fc03f807f00fe01fc03f807f0000000000000ffeffeffeffeffeffeffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit103 : FirstState := ⟨12,0,72,20231912819569246736,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue17,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching103 : firstState 103 = cellLit103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state103 : stateTest 103 = false := by
  unfold stateTest
  rw [matching103]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 72 0x118c631842118c210 cellLit103.v = false
  have test : forceWs cellLit103.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 72 0x118c631842118c210 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit103.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue18 : W := ⟨0x3fff7ffefffc0003fff7ffe0000000076076076076076076076076076076076076076076061c0c38187030e061c0c38187030e061c0c381870000000ffeffe000000000000ffeffeffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit111 : FirstState := ⟨12,0,74,20231912853962539568,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue18,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching111 : firstState 111 = cellLit111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state111 : stateTest 111 = false := by
  unfold stateTest
  rw [matching111]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 74 0x118c6318c2318c230 cellLit111.v = false
  have test : forceWs cellLit111.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 74 0x118c6318c2318c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit111.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118Cover : replayPath 118 [] ([[749, 348, 173, 148, 237, 129, 71, 53], [542, 75, 149, 30, 559, 79, 175, 15], [459, 655, 463, 535, 14, 324, 47, 28], [158, 229, 431, 430, 228, 428, 55, 143], [156, 325, 429, 439, 333, 150, 39, 12, 13]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118K0 : part 118 [] [749, 348, 173, 148, 237, 129, 71, 53] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118K1 : part 118 [] [542, 75, 149, 30, 559, 79, 175, 15] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118K2 : part 118 [] [459, 655, 463, 535, 14, 324, 47, 28] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118K3 : part 118 [] [158, 229, 431, 430, 228, 428, 55, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad118K4 : part 118 [] [156, 325, 429, 439, 333, 150, 39, 12, 13] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path118 : pathTest 118 [] = false := by
  apply groups_sound (groups:=[[749, 348, 173, 148, 237, 129, 71, 53], [542, 75, 149, 30, 559, 79, 175, 15], [459, 655, 463, 535, 14, 324, 47, 28], [158, 229, 431, 430, 228, 428, 55, 143], [156, 325, 429, 439, 333, 150, 39, 12, 13]]) (hp:=BoardBPad118Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad118K0
  · exact BoardBPad118K1
  · exact BoardBPad118K2
  · exact BoardBPad118K3
  · exact BoardBPad118K4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state118 : stateTest 118 = false := by rw [←pathRoot]; exact path118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue19 : W := ⟨0x7ffefffdfff8000000000000003fff7ffe0000000386386386386386386386386386386386386386386181c30386070c0e181c30386070c0e181c30386070ffeffe000000000000000000ffeffeffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit119 : FirstState := ⟨12,0,76,20231911754449830448,[packedValue19,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching119 : firstState 119 = cellLit119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state119 : stateTest 119 = false := by
  unfold stateTest
  rw [matching119]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 76 0x118c6308c23084230 cellLit119.v = false
  have test : forceWs cellLit119.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 76 0x118c6308c23084230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit119.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue20 : W := ⟨0x3fff7ffe0001fff8068068068068068068068068068068068068068068a3c147828f051e0a3c147828f051e0a3c147828f0000ffe000ffe000000000ffeffeffeffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit127 : FirstState := ⟨12,0,78,20231912853962539568,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue20,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching127 : firstState 127 = cellLit127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state127 : stateTest 127 = false := by
  unfold stateTest
  rw [matching127]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 78 0x118c6318c2318c230 cellLit127.v = false
  have test : forceWs cellLit127.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 78 0x118c6318c2318c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit127.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue21 : W := ⟨0x1fff80000000fffc0003fff7ffe0000000096096096096096096096096096096096096096096005c80b9017202e405c80b9017202e405c80b90172000000000000000000ffe000ffeffeffe000000ffe,0x1,0x0,0x1,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit132 : FirstState := ⟨12,0,80,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue21,packedValue4,packedValue5,packedValue6,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching132 : firstState 132 = cellLit132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state132 : stateTest 132 = false := by
  unfold stateTest
  rw [matching132]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6318c6318c631 cellLit132.v = false
  have test : forceWs cellLit132.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit132.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit133 : FirstState := ⟨12,0,80,20231877670664193552,[packedValue0,packedValue1,packedValue2,packedValue21,packedValue3,packedValue4,packedValue5,packedValue6,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching133 : firstState 133 = cellLit133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state133 : stateTest 133 = false := by
  unfold stateTest
  rw [matching133]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6118c6318c610 cellLit133.v = false
  have test : forceWs cellLit133.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit133.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit134 : FirstState := ⟨12,0,80,20231912853962539568,[packedValue0,packedValue1,packedValue2,packedValue21,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching134 : firstState 134 = cellLit134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state134 : stateTest 134 = false := by
  unfold stateTest
  rw [matching134]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6318c2318c230 cellLit134.v = false
  have test : forceWs cellLit134.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 80 0x118c6318c2318c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit134.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue22 : W := ⟨0x3fff000000000003fff7ffe0000000046046046046046046046046046046046046046046111e223c447888f111e223c447888f111e223c4478ffe000000000ffe000000000ffeffeffeffe000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit151 : FirstState := ⟨12,0,84,20195884056942527024,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue22,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching151 : firstState 151 = cellLit151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state151 : stateTest 151 = false := by
  unfold stateTest
  rw [matching151]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 84 0x11846318c2308c230 cellLit151.v = false
  have test : forceWs cellLit151.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 84 0x11846318c2308c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit151.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156Cover : replayPath 156 [] ([[451, 163, 151, 429, 228, 223, 21], [455, 131, 127, 119, 135, 15, 29], [647, 39, 53, 159, 430, 71, 335, 30], [439, 535, 263, 167, 230, 55, 237, 149], [231, 431, 229, 551, 239, 428, 222, 333], [327, 247, 325, 359, 143, 13, 28, 31]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K0A : part 156 [] [451, 163, 151] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K0B : part 156 [] [429, 228, 223, 21] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K0 : part 156 [] [451, 163, 151, 429, 228, 223, 21] = false := joinFalseParts (c:=156) (p:=[]) (a:=[451, 163, 151]) (b:=[429, 228, 223, 21]) BoardBPad156K0A BoardBPad156K0B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K1 : part 156 [] [455, 131, 127, 119, 135, 15, 29] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K2 : part 156 [] [647, 39, 53, 159, 430, 71, 335, 30] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K3 : part 156 [] [439, 535, 263, 167, 230, 55, 237, 149] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K4 : part 156 [] [231, 431, 229, 551, 239, 428, 222, 333] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad156K5 : part 156 [] [327, 247, 325, 359, 143, 13, 28, 31] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path156 : pathTest 156 [] = false := by
  apply groups_sound (groups:=[[451, 163, 151, 429, 228, 223, 21], [455, 131, 127, 119, 135, 15, 29], [647, 39, 53, 159, 430, 71, 335, 30], [439, 535, 263, 167, 230, 55, 237, 149], [231, 431, 229, 551, 239, 428, 222, 333], [327, 247, 325, 359, 143, 13, 28, 31]]) (hp:=BoardBPad156Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad156K0
  · exact BoardBPad156K1
  · exact BoardBPad156K2
  · exact BoardBPad156K3
  · exact BoardBPad156K4
  · exact BoardBPad156K5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state156 : stateTest 156 = false := by rw [←pathRoot]; exact path156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue23 : W := ⟨0x7ffe0000000000000000001fffbfff7ffefffc00020f20f20f20f20f20f20f20f20f20f20f20f20f20f041c0838107020e041c0838107020e041c08381070000000ffe000000000000000ffeffeffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit157 : FirstState := ⟨12,0,86,19078991350395881009,[packedValue0,packedValue23,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching157 : firstState 157 = cellLit157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state157 : stateTest 157 = false := by
  unfold stateTest
  rw [matching157]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x108c6318c6118c631 cellLit157.v = false
  have test : forceWs cellLit157.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit157.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit158 : FirstState := ⟨12,0,86,20231912853962539568,[packedValue0,packedValue23,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching158 : firstState 158 = cellLit158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state158 : stateTest 158 = false := by
  unfold stateTest
  rw [matching158]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x118c6318c2318c230 cellLit158.v = false
  have test : forceWs cellLit158.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x118c6318c2318c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit158.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit159 : FirstState := ⟨12,0,86,19078991349322138160,[packedValue0,packedValue23,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching159 : firstState 159 = cellLit159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state159 : stateTest 159 = false := by
  unfold stateTest
  rw [matching159]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x108c6318c2118c230 cellLit159.v = false
  have test : forceWs cellLit159.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 86 0x108c6318c2118c230 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit159.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue24 : W := ⟨0x3fff7ffefffdfff80000000000000007807807807807807807807807807807807807807807e00fc01f803f007e00fc01f803f007e00fc01f80000000ffeffeffeffeffeffe000000000000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit191 : FirstState := ⟨12,0,106,20231912820642989585,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue24,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching191 : firstState 191 = cellLit191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state191 : stateTest 191 = false := by
  unfold stateTest
  rw [matching191]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 106 0x118c631846118c611 cellLit191.v = false
  have test : forceWs cellLit191.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 106 0x118c631846118c611 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit191.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad198Cover : replayPath 198 [] ([[653, 75, 431, 559, 428, 271, 23, 61], [459, 429, 14, 324, 230, 237, 239, 12, 21], [534, 173, 463, 430, 231, 79, 63, 47], [325, 148, 229, 333, 222, 228, 71, 39]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad198K0 : part 198 [] [653, 75, 431, 559, 428, 271, 23, 61] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad198K1 : part 198 [] [459, 429, 14, 324, 230, 237, 239, 12, 21] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad198K2 : part 198 [] [534, 173, 463, 430, 231, 79, 63, 47] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad198K3 : part 198 [] [325, 148, 229, 333, 222, 228, 71, 39] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path198 : pathTest 198 [] = false := by
  apply groups_sound (groups:=[[653, 75, 431, 559, 428, 271, 23, 61], [459, 429, 14, 324, 230, 237, 239, 12, 21], [534, 173, 463, 430, 231, 79, 63, 47], [325, 148, 229, 333, 222, 228, 71, 39]]) (hp:=BoardBPad198Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact BoardBPad198K0
  · exact BoardBPad198K1
  · exact BoardBPad198K2
  · exact BoardBPad198K3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state198 : stateTest 198 = false := by rw [←pathRoot]; exact path198

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue25 : W := ⟨0x7ffefffdfff800000000001fff80000000000000038838838838838838838838838838838838838838819e033c06780cf019e033c06780cf019e033c06780ffeffe000000ffeffeffeffe000000000000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit199 : FirstState := ⟨12,0,108,20231911721130280465,[packedValue25,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching199 : firstState 199 = cellLit199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state199 : stateTest 199 = false := by
  unfold stateTest
  rw [matching199]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 108 0x118c6308461084611 cellLit199.v = false
  have test : forceWs cellLit199.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 108 0x118c6308461084611 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit199.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207Cover : replayPath 207 [] ([[156, 430, 30, 467, 239, 654, 246, 535], [324, 20, 181, 39, 22, 87, 54, 655], [28, 229, 333, 237, 471, 435, 279], [325, 429, 230, 149, 86, 567, 438], [12, 228, 434, 431, 231, 645, 55, 247], [428, 254, 222, 14, 278, 653, 647, 439], [470, 542, 21, 566, 148, 652, 534]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K0 : part 207 [] [156, 430, 30, 467, 239, 654, 246, 535] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K1 : part 207 [] [324, 20, 181, 39, 22, 87, 54, 655] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K2 : part 207 [] [28, 229, 333, 237, 471, 435, 279] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K3 : part 207 [] [325, 429, 230, 149, 86, 567, 438] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K4 : part 207 [] [12, 228, 434, 431, 231, 645, 55, 247] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K5 : part 207 [] [428, 254, 222, 14, 278, 653, 647, 439] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad207K6 : part 207 [] [470, 542, 21, 566, 148, 652, 534] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path207 : pathTest 207 [] = false := by
  apply groups_sound (groups:=[[156, 430, 30, 467, 239, 654, 246, 535], [324, 20, 181, 39, 22, 87, 54, 655], [28, 229, 333, 237, 471, 435, 279], [325, 429, 230, 149, 86, 567, 438], [12, 228, 434, 431, 231, 645, 55, 247], [428, 254, 222, 14, 278, 653, 647, 439], [470, 542, 21, 566, 148, 652, 534]]) (hp:=BoardBPad207Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad207K0
  · exact BoardBPad207K1
  · exact BoardBPad207K2
  · exact BoardBPad207K3
  · exact BoardBPad207K4
  · exact BoardBPad207K5
  · exact BoardBPad207K6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state207 : stateTest 207 = false := by rw [←pathRoot]; exact path207

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue26 : W := ⟨0xfffc00000007ffe0001fff80000000000000012812812812812812812812812812812812812812801e903d207a40f481e903d207a40f481e903d207a4000000000000ffeffeffeffe000ffe000000ffe000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit223 : FirstState := ⟨12,0,114,20230786920736113169,[packedValue0,packedValue1,packedValue26,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching223 : firstState 223 = cellLit223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state223 : stateTest 223 = false := by
  unfold stateTest
  rw [matching223]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 114 0x118c2318461184211 cellLit223.v = false
  have test : forceWs cellLit223.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 114 0x118c2318461184211 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit223.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue27 : W := ⟨0x3fff00000001fff80000000000000004804804804804804804804804804804804804804811f223e447c88f911f223e447c88f911f223e447c8ffe000000000ffeffeffeffeffe000000ffe000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit231 : FirstState := ⟨12,0,116,20195884023622977041,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue27,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching231 : firstState 231 = cellLit231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state231 : stateTest 231 = false := by
  unfold stateTest
  rw [matching231]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 116 0x1184631846108c611 cellLit231.v = false
  have test : forceWs cellLit231.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 116 0x1184631846108c611 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit231.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236Cover : replayPath 236 [] ([[451, 229, 430, 167, 29, 71, 13], [455, 429, 230, 143, 335, 151, 237, 158], [327, 39, 326, 228, 239, 159, 222, 150], [431, 359, 263, 127, 324, 119, 333, 21], [231, 325, 551, 223, 428, 135, 15, 31]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K0 : part 236 [] [451, 229, 430, 167, 29, 71, 13] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K1A : part 236 [] [455, 429, 230, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K1B : part 236 [] [335, 151, 237, 158] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K1 : part 236 [] [455, 429, 230, 143, 335, 151, 237, 158] = false := joinFalseParts (c:=236) (p:=[]) (a:=[455, 429, 230, 143]) (b:=[335, 151, 237, 158]) BoardBPad236K1A BoardBPad236K1B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K2A : part 236 [] [327, 39, 326, 228] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K2B : part 236 [] [239, 159, 222, 150] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K2 : part 236 [] [327, 39, 326, 228, 239, 159, 222, 150] = false := joinFalseParts (c:=236) (p:=[]) (a:=[327, 39, 326, 228]) (b:=[239, 159, 222, 150]) BoardBPad236K2A BoardBPad236K2B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K3A : part 236 [] [431, 359, 263, 127] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K3B : part 236 [] [324, 119, 333, 21] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K3 : part 236 [] [431, 359, 263, 127, 324, 119, 333, 21] = false := joinFalseParts (c:=236) (p:=[]) (a:=[431, 359, 263, 127]) (b:=[324, 119, 333, 21]) BoardBPad236K3A BoardBPad236K3B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K4A : part 236 [] [231, 325, 551, 223] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K4B : part 236 [] [428, 135, 15, 31] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad236K4 : part 236 [] [231, 325, 551, 223, 428, 135, 15, 31] = false := joinFalseParts (c:=236) (p:=[]) (a:=[231, 325, 551, 223]) (b:=[428, 135, 15, 31]) BoardBPad236K4A BoardBPad236K4B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path236 : pathTest 236 [] = false := by
  apply groups_sound (groups:=[[451, 229, 430, 167, 29, 71, 13], [455, 429, 230, 143, 335, 151, 237, 158], [327, 39, 326, 228, 239, 159, 222, 150], [431, 359, 263, 127, 324, 119, 333, 21], [231, 325, 551, 223, 428, 135, 15, 31]]) (hp:=BoardBPad236Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad236K0
  · exact BoardBPad236K1
  · exact BoardBPad236K2
  · exact BoardBPad236K3
  · exact BoardBPad236K4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state236 : stateTest 236 = false := by rw [←pathRoot]; exact path236

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue28 : W := ⟨0x7ffe0000000000000000001fffbfff0000fffc00020d20d20d20d20d20d20d20d20d20d20d20d20d20d05e00bc017802f005e00bc017802f005e00bc01780000000ffe000ffeffeffeffe000000000000000000,0x2000000,0x0,0x2000000,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit237 : FirstState := ⟨12,0,118,19078991350395881009,[packedValue0,packedValue28,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching237 : firstState 237 = cellLit237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state237 : stateTest 237 = false := by
  unfold stateTest
  rw [matching237]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 118 0x108c6318c6118c631 cellLit237.v = false
  have test : forceWs cellLit237.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 118 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit237.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad238Cover : replayPath 238 [] ([[459, 231, 228, 28, 237, 157, 14, 22], [325, 431, 430, 559, 79, 173, 165, 164], [463, 39, 428, 333, 271, 30, 21, 156], [229, 429, 324, 230, 222, 239, 20, 12]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad238K0 : part 238 [] [459, 231, 228, 28, 237, 157, 14, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad238K1 : part 238 [] [325, 431, 430, 559, 79, 173, 165, 164] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad238K2 : part 238 [] [463, 39, 428, 333, 271, 30, 21, 156] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad238K3 : part 238 [] [229, 429, 324, 230, 222, 239, 20, 12] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path238 : pathTest 238 [] = false := by
  apply groups_sound (groups:=[[459, 231, 228, 28, 237, 157, 14, 22], [325, 431, 430, 559, 79, 173, 165, 164], [463, 39, 428, 333, 271, 30, 21, 156], [229, 429, 324, 230, 222, 239, 20, 12]]) (hp:=BoardBPad238Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact BoardBPad238K0
  · exact BoardBPad238K1
  · exact BoardBPad238K2
  · exact BoardBPad238K3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state238 : stateTest 238 = false := by rw [←pathRoot]; exact path238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue29 : W := ⟨0x7ffefffdfffbfff7ffefffc0000000000000000003f03f03f03f03f03f03f03f03f03f03f03f03f03f01e003c007800f001e003c007800f001e003c007800ffeffeffeffe000000000000000000000000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit279 : FirstState := ⟨12,0,140,20231911755523573297,[packedValue29,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching279 : firstState 279 = cellLit279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state279 : stateTest 279 = false := by
  unfold stateTest
  rw [matching279]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 140 0x118c6308c63084631 cellLit279.v = false
  have test : forceWs cellLit279.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 140 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit279.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283Cover : replayPath 283 [] ([[428, 85, 30, 372, 564, 119, 279], [228, 173, 237, 84, 374, 31, 175], [324, 21, 14, 276, 278, 127, 663], [12, 430, 222, 565, 327, 271, 759], [28, 181, 757, 182, 662, 183, 15], [460, 13, 373, 431, 852, 559, 87], [429, 326, 853, 756, 231, 79, 567], [20, 229, 277, 661, 758, 335, 855], [128, 230, 558, 463, 660, 854, 143], [461, 462, 29, 180, 86, 223, 367], [325, 129, 333, 22, 566, 239, 375]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K0 : part 283 [] [428, 85, 30, 372, 564, 119, 279] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K1 : part 283 [] [228, 173, 237, 84, 374, 31, 175] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K2 : part 283 [] [324, 21, 14, 276, 278, 127, 663] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K3 : part 283 [] [12, 430, 222, 565, 327, 271, 759] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K4 : part 283 [] [28, 181, 757, 182, 662, 183, 15] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K5 : part 283 [] [460, 13, 373, 431, 852, 559, 87] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K6 : part 283 [] [429, 326, 853, 756, 231, 79, 567] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K7 : part 283 [] [20, 229, 277, 661, 758, 335, 855] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K8 : part 283 [] [128, 230, 558, 463, 660, 854, 143] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K9 : part 283 [] [461, 462, 29, 180, 86, 223, 367] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad283K10 : part 283 [] [325, 129, 333, 22, 566, 239, 375] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path283 : pathTest 283 [] = false := by
  apply groups_sound (groups:=[[428, 85, 30, 372, 564, 119, 279], [228, 173, 237, 84, 374, 31, 175], [324, 21, 14, 276, 278, 127, 663], [12, 430, 222, 565, 327, 271, 759], [28, 181, 757, 182, 662, 183, 15], [460, 13, 373, 431, 852, 559, 87], [429, 326, 853, 756, 231, 79, 567], [20, 229, 277, 661, 758, 335, 855], [128, 230, 558, 463, 660, 854, 143], [461, 462, 29, 180, 86, 223, 367], [325, 129, 333, 22, 566, 239, 375]]) (hp:=BoardBPad283Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BoardBPad283K0
  · exact BoardBPad283K1
  · exact BoardBPad283K2
  · exact BoardBPad283K3
  · exact BoardBPad283K4
  · exact BoardBPad283K5
  · exact BoardBPad283K6
  · exact BoardBPad283K7
  · exact BoardBPad283K8
  · exact BoardBPad283K9
  · exact BoardBPad283K10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state283 : stateTest 283 = false := by rw [←pathRoot]; exact path283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue30 : W := ⟨0x3fff7ffefffc000000000000001fff8708708708708708708708708708708708708708708e241c4838907120e241c4838907120e241c483890000ffeffeffe000000000ffe000000ffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit287 : FirstState := ⟨12,0,142,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue30,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching287 : firstState 287 = cellLit287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state287 : stateTest 287 = false := by
  unfold stateTest
  rw [matching287]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 142 0x118c6318c6318c631 cellLit287.v = false
  have test : forceWs cellLit287.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 142 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit287.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue31 : W := ⟨0x1fffbfff7ffefffc00000007ffe00000000f20f20f20f20f20f20f20f20f20f20f20f20f20f206408c81190232046408c81190232046408c811902000000ffeffe000000ffe000000000000000000ffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit292 : FirstState := ⟨12,0,144,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue31,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching292 : firstState 292 = cellLit292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state292 : stateTest 292 = false := by
  unfold stateTest
  rw [matching292]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6318c6318c631 cellLit292.v = false
  have test : forceWs cellLit292.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit292.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit293 : FirstState := ⟨12,0,144,20231877670664193552,[packedValue0,packedValue1,packedValue2,packedValue31,packedValue3,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching293 : firstState 293 = cellLit293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state293 : stateTest 293 = false := by
  unfold stateTest
  rw [matching293]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6118c6318c610 cellLit293.v = false
  have test : forceWs cellLit293.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit293.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit294 : FirstState := ⟨12,0,144,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue31,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching294 : firstState 294 = cellLit294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state294 : stateTest 294 = false := by
  unfold stateTest
  rw [matching294]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6318c6318c631 cellLit294.v = false
  have test : forceWs cellLit294.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit294.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit295 : FirstState := ⟨12,0,144,20231877670664193552,[packedValue0,packedValue1,packedValue2,packedValue31,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching295 : firstState 295 = cellLit295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state295 : stateTest 295 = false := by
  unfold stateTest
  rw [matching295]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6118c6318c610 cellLit295.v = false
  have test : forceWs cellLit295.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 144 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit295.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad300Cover : replayPath 300 [] ([[251, 263, 255, 222, 31, 30, 113], [259, 359, 165, 239, 28, 29, 229], [231, 23, 167, 15, 223, 327, 325], [455, 247, 71, 13, 127, 135]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad300K0 : part 300 [] [251, 263, 255, 222, 31, 30, 113] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad300K1 : part 300 [] [259, 359, 165, 239, 28, 29, 229] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad300K2 : part 300 [] [231, 23, 167, 15, 223, 327, 325] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad300K3 : part 300 [] [455, 247, 71, 13, 127, 135] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path300 : pathTest 300 [] = false := by
  apply groups_sound (groups:=[[251, 263, 255, 222, 31, 30, 113], [259, 359, 165, 239, 28, 29, 229], [231, 23, 167, 15, 223, 327, 325], [455, 247, 71, 13, 127, 135]]) (hp:=BoardBPad300Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact BoardBPad300K0
  · exact BoardBPad300K1
  · exact BoardBPad300K2
  · exact BoardBPad300K3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state300 : stateTest 300 = false := by rw [←pathRoot]; exact path300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue32 : W := ⟨0xfffc0003fff7ffefffc00000000000000000017017017017017017017017017017017017017017006890d121a2434486890d121a2434486890d121a24000000ffeffe000ffe000000000ffe000000ffe000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit301 : FirstState := ⟨12,0,146,20230786955129406001,[packedValue0,packedValue1,packedValue32,packedValue2,packedValue3,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching301 : firstState 301 = cellLit301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state301 : stateTest 301 = false := by
  unfold stateTest
  rw [matching301]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c2318c63184231 cellLit301.v = false
  have test : forceWs cellLit301.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit301.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit302 : FirstState := ⟨12,0,146,20231912855036282417,[packedValue0,packedValue1,packedValue32,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching302 : firstState 302 = cellLit302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state302 : stateTest 302 = false := by
  unfold stateTest
  rw [matching302]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c6318c6318c631 cellLit302.v = false
  have test : forceWs cellLit302.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit302.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit303 : FirstState := ⟨12,0,146,20230786955129406001,[packedValue0,packedValue1,packedValue32,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching303 : firstState 303 = cellLit303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state303 : stateTest 303 = false := by
  unfold stateTest
  rw [matching303]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c2318c63184231 cellLit303.v = false
  have test : forceWs cellLit303.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 146 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit303.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad308Cover : replayPath 308 [] ([[451, 167, 439, 325, 327, 119, 129], [443, 447, 165, 31, 12, 14, 22], [71, 359, 263, 229, 15, 30, 222], [455, 39, 431, 231, 13, 127, 223]] : List (List ℕ)).flatten = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad308K0 : part 308 [] [451, 167, 439, 325, 327, 119, 129] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad308K1 : part 308 [] [443, 447, 165, 31, 12, 14, 22] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad308K2 : part 308 [] [71, 359, 263, 229, 15, 30, 222] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem BoardBPad308K3 : part 308 [] [455, 39, 431, 231, 13, 127, 223] = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path308 : pathTest 308 [] = false := by
  apply groups_sound (groups:=[[451, 167, 439, 325, 327, 119, 129], [443, 447, 165, 31, 12, 14, 22], [71, 359, 263, 229, 15, 30, 222], [455, 39, 431, 231, 13, 127, 223]]) (hp:=BoardBPad308Cover)
  intro us hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact BoardBPad308K0
  · exact BoardBPad308K1
  · exact BoardBPad308K2
  · exact BoardBPad308K3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state308 : stateTest 308 = false := by rw [←pathRoot]; exact path308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue33 : W := ⟨0x3fff7ffefffc00000000000000000007007007007007007007007007007007007007007017122e245c48b8917122e245c48b8917122e245c48ffe000ffeffeffe000000000ffe000000ffe000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit309 : FirstState := ⟨12,0,148,20195884058016269873,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue33,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching309 : firstState 309 = cellLit309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state309 : stateTest 309 = false := by
  unfold stateTest
  rw [matching309]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x11846318c6308c631 cellLit309.v = false
  have test : forceWs cellLit309.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit309.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit310 : FirstState := ⟨12,0,148,20231912855036282417,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue33,packedValue4,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching310 : firstState 310 = cellLit310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state310 : stateTest 310 = false := by
  unfold stateTest
  rw [matching310]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x118c6318c6318c631 cellLit310.v = false
  have test : forceWs cellLit310.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit310.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit311 : FirstState := ⟨12,0,148,20195884058016269873,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue33,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching311 : firstState 311 = cellLit311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state311 : stateTest 311 = false := by
  unfold stateTest
  rw [matching311]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x11846318c6308c631 cellLit311.v = false
  have test : forceWs cellLit311.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 148 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit311.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue34 : W := ⟨0x40008001000200040008001000200040008001000000000ffe000000000000000000000000000000000,0x1000000002000000,0x0,0x1000000002000000,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit314 : FirstState := ⟨12,0,149,19078991350395881009,[packedValue0,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10,packedValue34]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching314 : firstState 314 = cellLit314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state314 : stateTest 314 = false := by
  unfold stateTest
  rw [matching314]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 149 0x108c6318c6118c631 cellLit314.v = false
  have test : forceWs cellLit314.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 149 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit314.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue35 : W := ⟨0x7ffefffdfff800000000000000000000000001fffb80b80b80b80b80b80b80b80b80b80b80b80b80b809a2434486890d121a2434486890d121a2434486890ffeffe000ffe000000000ffe000000ffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit367 : FirstState := ⟨12,0,174,20231911755523573297,[packedValue35,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching367 : firstState 367 = cellLit367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state367 : stateTest 367 = false := by
  unfold stateTest
  rw [matching367]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 174 0x118c6308c63084631 cellLit367.v = false
  have test : forceWs cellLit367.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 174 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit367.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue36 : W := ⟨0x7ffefffdfff80000000fffc00000007ffe00000003923923923923923923923923923923923923923921840b0816102c205840b0816102c205840b0816102ffeffe000000000000ffe000000000000000000ffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit372 : FirstState := ⟨12,0,176,20231912855036282417,[packedValue36,packedValue1,packedValue2,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching372 : firstState 372 = cellLit372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state372 : stateTest 372 = false := by
  unfold stateTest
  rw [matching372]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6318c6318c631 cellLit372.v = false
  have test : forceWs cellLit372.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit372.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit373 : FirstState := ⟨12,0,176,20231877670664193552,[packedValue36,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching373 : firstState 373 = cellLit373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state373 : stateTest 373 = false := by
  unfold stateTest
  rw [matching373]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6118c6318c610 cellLit373.v = false
  have test : forceWs cellLit373.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit373.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit374 : FirstState := ⟨12,0,176,20231911755523573297,[packedValue36,packedValue0,packedValue1,packedValue2,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching374 : firstState 374 = cellLit374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state374 : stateTest 374 = false := by
  unfold stateTest
  rw [matching374]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6308c63084631 cellLit374.v = false
  have test : forceWs cellLit374.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit374.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit375 : FirstState := ⟨12,0,176,20231876571151484432,[packedValue36,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching375 : firstState 375 = cellLit375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state375 : stateTest 375 = false := by
  unfold stateTest
  rw [matching375]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6108c63084610 cellLit375.v = false
  have test : forceWs cellLit375.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 176 0x118c6108c63084610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit375.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue37 : W := ⟨0x7ffefffdfff80007ffe00000000000000000000003a03a03a03a03a03a03a03a03a03a03a03a03a03a0188931126224c44988931126224c44988931126224ffeffe000000000ffe000000000ffe000000ffe000,0x8000,0x0,0x8000,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit380 : FirstState := ⟨12,0,178,20231912855036282417,[packedValue37,packedValue1,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching380 : firstState 380 = cellLit380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state380 : stateTest 380 = false := by
  unfold stateTest
  rw [matching380]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c6318c6318c631 cellLit380.v = false
  have test : forceWs cellLit380.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit380.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit381 : FirstState := ⟨12,0,178,20230786955129406001,[packedValue37,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching381 : firstState 381 = cellLit381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state381 : stateTest 381 = false := by
  unfold stateTest
  rw [matching381]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c2318c63184231 cellLit381.v = false
  have test : forceWs cellLit381.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit381.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit382 : FirstState := ⟨12,0,178,20231911755523573297,[packedValue37,packedValue0,packedValue1,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching382 : firstState 382 = cellLit382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state382 : stateTest 382 = false := by
  unfold stateTest
  rw [matching382]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c6308c63084631 cellLit382.v = false
  have test : forceWs cellLit382.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 178 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit382.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue38 : W := ⟨0x7ffefffdfff800000000001fffbfff0000fffc00038d38d38d38d38d38d38d38d38d38d38d38d38d38d1c0038007000e001c0038007000e001c0038007000ffeffeffe000000000000000000000000000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit396 : FirstState := ⟨12,0,182,20231912855036282417,[packedValue38,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching396 : firstState 396 = cellLit396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state396 : stateTest 396 = false := by
  unfold stateTest
  rw [matching396]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x118c6318c6318c631 cellLit396.v = false
  have test : forceWs cellLit396.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit396.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit397 : FirstState := ⟨12,0,182,19078991350395881009,[packedValue38,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching397 : firstState 397 = cellLit397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state397 : stateTest 397 = false := by
  unfold stateTest
  rw [matching397]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x108c6318c6118c631 cellLit397.v = false
  have test : forceWs cellLit397.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit397.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit398 : FirstState := ⟨12,0,182,20231911755523573297,[packedValue38,packedValue0,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching398 : firstState 398 = cellLit398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state398 : stateTest 398 = false := by
  unfold stateTest
  rw [matching398]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x118c6308c63084631 cellLit398.v = false
  have test : forceWs cellLit398.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x118c6308c63084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit398.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit399 : FirstState := ⟨12,0,182,19078990250883171889,[packedValue38,packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching399 : firstState 399 = cellLit399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state399 : stateTest 399 = false := by
  unfold stateTest
  rw [matching399]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x108c6308c61084631 cellLit399.v = false
  have test : forceWs cellLit399.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 182 0x108c6308c61084631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit399.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue39 : W := ⟨0x1fff80000000fffc00000007ffe0001fff8928928928928928928928928928928928928928928a6494c929925324a6494c929925324a6494c92992000ffe000ffe000000ffeffe000000ffe000000ffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit455 : FirstState := ⟨12,0,208,20231877670664193552,[packedValue0,packedValue1,packedValue2,packedValue39,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching455 : firstState 455 = cellLit455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state455 : stateTest 455 = false := by
  unfold stateTest
  rw [matching455]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 208 0x118c6118c6318c610 cellLit455.v = false
  have test : forceWs cellLit455.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 208 0x118c6118c6318c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit455.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue40 : W := ⟨0xfffc00000007ffe0000000000000000001fff9209209209209209209209209209209209209209208aad155a2ab45568aad155a2ab45568aad155a2ab4000ffe000ffe000ffe000ffe000ffeffe000ffe000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit463 : FirstState := ⟨12,0,210,20230786955129406001,[packedValue0,packedValue1,packedValue40,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching463 : firstState 463 = cellLit463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state463 : stateTest 463 = false := by
  unfold stateTest
  rw [matching463]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 210 0x118c2318c63184231 cellLit463.v = false
  have test : forceWs cellLit463.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 210 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit463.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue41 : W := ⟨0x3fff00000000000000000000001fff8408408408408408408408408408408408408408409b36366c6cd8d9b1b36366c6cd8d9b1b36366c6cd8ffeffe000ffeffe000000ffeffe000ffeffe000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit471 : FirstState := ⟨12,0,212,20195884058016269873,[packedValue0,packedValue1,packedValue2,packedValue3,packedValue4,packedValue41,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching471 : firstState 471 = cellLit471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state471 : stateTest 471 = false := by
  unfold stateTest
  rw [matching471]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 212 0x11846318c6308c631 cellLit471.v = false
  have test : forceWs cellLit471.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 212 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit471.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue42 : W := ⟨0x7ffe0000000000000000001fffbfff0000fffdfffa0da0da0da0da0da0da0da0da0da0da0da0da0da0d8e241c4838907120e241c4838907120e241c483890000ffeffeffe000000000ffe000000ffe000000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit478 : FirstState := ⟨12,0,214,20231912855036282417,[packedValue0,packedValue42,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching478 : firstState 478 = cellLit478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state478 : stateTest 478 = false := by
  unfold stateTest
  rw [matching478]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 214 0x118c6318c6318c631 cellLit478.v = false
  have test : forceWs cellLit478.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 214 0x118c6318c6318c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit478.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit479 : FirstState := ⟨12,0,214,19078991350395881009,[packedValue0,packedValue42,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching479 : firstState 479 = cellLit479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state479 : stateTest 479 = false := by
  unfold stateTest
  rw [matching479]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 214 0x108c6318c6118c631 cellLit479.v = false
  have test : forceWs cellLit479.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 214 0x108c6318c6118c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit479.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue43 : W := ⟨0xfffdfff80007ffefffc00000007ffe00000001b21b21b21b21b21b21b21b21b21b21b21b21b21b200c981930326064c0c981930326064c0c981930326000000000000000ffeffe000000ffe000000ffeffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit541 : FirstState := ⟨12,0,242,20230786955129406001,[packedValue0,packedValue1,packedValue43,packedValue2,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching541 : firstState 541 = cellLit541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state541 : stateTest 541 = false := by
  unfold stateTest
  rw [matching541]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 242 0x118c2318c63184231 cellLit541.v = false
  have test : forceWs cellLit541.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 242 0x118c2318c63184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit541.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit543 : FirstState := ⟨12,0,242,20230751770757317136,[packedValue0,packedValue1,packedValue43,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching543 : firstState 543 = cellLit543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state543 : stateTest 543 = false := by
  unfold stateTest
  rw [matching543]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 242 0x118c2118c63184210 cellLit543.v = false
  have test : forceWs cellLit543.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 242 0x118c2118c63184210 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit543.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue44 : W := ⟨0x1fffbfff0000fffc00000007ffe00000000d20d20d20d20d20d20d20d20d20d20d20d20d20d21152a2a5454a8a95152a2a5454a8a95152a2a5454affe000000000ffe000ffe000ffe000000ffe000ffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit549 : FirstState := ⟨12,0,244,20195884058016269873,[packedValue0,packedValue1,packedValue2,packedValue44,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching549 : firstState 549 = cellLit549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state549 : stateTest 549 = false := by
  unfold stateTest
  rw [matching549]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 244 0x11846318c6308c631 cellLit549.v = false
  have test : forceWs cellLit549.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 244 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit549.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit551 : FirstState := ⟨12,0,244,20195848873644181008,[packedValue0,packedValue1,packedValue2,packedValue44,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching551 : firstState 551 = cellLit551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state551 : stateTest 551 = false := by
  unfold stateTest
  rw [matching551]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 244 0x11846118c6308c610 cellLit551.v = false
  have test : forceWs cellLit551.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 244 0x11846118c6308c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit551.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue45 : W := ⟨0x7ffe0001fff80000000fffdfffbfff7ffefffc00029f29f29f29f29f29f29f29f29f29f29f29f29f29f044088811102220444088811102220444088811102000000ffe000000000ffe000000000000000000ffe,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit559 : FirstState := ⟨12,0,246,19078956166023792144,[packedValue0,packedValue45,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching559 : firstState 559 = cellLit559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state559 : stateTest 559 = false := by
  unfold stateTest
  rw [matching559]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 246 0x108c6118c6118c610 cellLit559.v = false
  have test : forceWs cellLit559.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 246 0x108c6118c6118c610 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit559.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue46 : W := ⟨0xfffc0003fff7ffe0000000000000000000000160160160160160160160160160160160160160160119b2336466c8cd919b2336466c8cd919b2336466cffe000000000ffeffe000000ffeffe000ffeffe000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit629 : FirstState := ⟨12,0,276,20195884058016269873,[packedValue0,packedValue1,packedValue46,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching629 : firstState 629 = cellLit629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state629 : stateTest 629 = false := by
  unfold stateTest
  rw [matching629]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 276 0x11846318c6308c631 cellLit629.v = false
  have test : forceWs cellLit629.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 276 0x11846318c6308c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit629.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit631 : FirstState := ⟨12,0,276,20194758158109393457,[packedValue0,packedValue1,packedValue46,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching631 : firstState 631 = cellLit631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state631 : stateTest 631 = false := by
  unfold stateTest
  rw [matching631]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 276 0x11842318c63084231 cellLit631.v = false
  have test : forceWs cellLit631.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 276 0x11842318c63084231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit631.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue47 : W := ⟨0x7ffefffc00000007ffe0001fffbfff0000fffc00032d32d32d32d32d32d32d32d32d32d32d32d32d32d048909121224244848909121224244848909121224000000ffe000000ffe000000000ffe000000ffe000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit639 : FirstState := ⟨12,0,278,19077865450489004593,[packedValue0,packedValue47,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching639 : firstState 639 = cellLit639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state639 : stateTest 639 = false := by
  unfold stateTest
  rw [matching639]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 278 0x108c2318c61184231 cellLit639.v = false
  have test : forceWs cellLit639.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 278 0x108c2318c61184231 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit639.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def packedValue48 : W := ⟨0x7ffe00000003fff00000001fffbfff0000fffc00024d24d24d24d24d24d24d24d24d24d24d24d24d24d15122a245448a8915122a245448a8915122a245448ffe000ffe000ffe000000000ffe000000ffe000000,0x0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cellLit719 : FirstState := ⟨12,0,310,19042962553375868465,[packedValue0,packedValue48,packedValue1,packedValue2,packedValue3,packedValue4,packedValue5,packedValue6,packedValue8,packedValue9,packedValue10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matching719 : firstState 719 = cellLit719 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state719 : stateTest 719 = false := by
  unfold stateTest
  rw [matching719]
  change look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 310 0x10846318c6108c631 cellLit719.v = false
  have test : forceWs cellLit719.v (fun vs => look1 0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbffbffbffbffbffbffbffbffbffbffbffbffbffbff9fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffeffeffeffeffeffeffeffeffeffeffeffeffeffeffe 0x10842108421084210 13 13 12 0 310 0x10846318c6108c631 vs) = false := by decide +kernel
  exact (forceWs_unfold cellLit719.v _).symm.trans test

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_states : ∀c∈fullCodes, stateTest c=false := by
  intro c hc
  simp only [fullCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact state15
  · exact state21
  · exact state23
  · exact state31
  · exact state39
  · exact state44
  · exact state45
  · exact state46
  · exact state47
  · exact state55
  · exact state63
  · exact state71
  · exact state76
  · exact state77
  · exact state78
  · exact state79
  · exact state101
  · exact state103
  · exact state111
  · exact state118
  · exact state119
  · exact state127
  · exact state132
  · exact state133
  · exact state134
  · exact state151
  · exact state156
  · exact state157
  · exact state158
  · exact state159
  · exact state191
  · exact state198
  · exact state199
  · exact state207
  · exact state223
  · exact state231
  · exact state236
  · exact state237
  · exact state238
  · exact state279
  · exact state283
  · exact state287
  · exact state292
  · exact state293
  · exact state294
  · exact state295
  · exact state300
  · exact state301
  · exact state302
  · exact state303
  · exact state308
  · exact state309
  · exact state310
  · exact state311
  · exact state314
  · exact state367
  · exact state372
  · exact state373
  · exact state374
  · exact state375
  · exact state380
  · exact state381
  · exact state382
  · exact state396
  · exact state397
  · exact state398
  · exact state399
  · exact state455
  · exact state463
  · exact state471
  · exact state478
  · exact state479
  · exact state541
  · exact state543
  · exact state549
  · exact state551
  · exact state559
  · exact state629
  · exact state631
  · exact state639
  · exact state719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full14 : Imp [] 0 14 := fromCells fullCodes (all_states ) checkedCover

end PEqualNP.Outside.V_meta_124488__k16.TableB10010030

namespace PEqualNP.Outside.V_meta_124488__k16.V_meta_124290__k13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Word := Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem buildsWeaken {mask : Nat} {small big values : List Word}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact binary ha hb hab hf tail (ih tail)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveZero {k t S} (h : LiveWord mask target k t S) : t = 0 := by
  induction h using LiveWord.ind with
  | stop hp => rfl
  | binary ha hb hab hf _ ih => exact ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Masked (mask word : Nat) : Prop := word &&& mask = word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, b, ha, hb, ea | ea⟩
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact classifyBinary all false ha hb
  · subst out; exact classifyBinary all true ha hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

variable {rows : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · apply add (w := binWord d a b) ?_ h
      exact ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev PointWire (rows : Nat) := Fin rows → Bool

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sBase : List Word := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem promLower (raw : List (BitVec 36)) (goal : BitVec 36) (min : Nat) (A : Fin 6 → Fin 6 → Bool)
    (hRaw : ∀ u v : Fin 6, raw.map (fun w => w.getLsbD (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 6, goal.getLsbD (6 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 36) (raw.map BitVec.toNat) goal.toNat min)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hm
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 6 := ⟨j / 6, by omega⟩
    let v : Fin 6 := ⟨j % 6, by omega⟩
    have e : 6 * u.val + v.val = j := by
      show 6 * (j / 6) + j % 6 = j
      omega
    have hbank := hRaw u v
    rw [e] at hbank
    have hfg := hGoal u v
    rw [e] at hfg
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 36) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length = C.size := rfl
  omega

end PEqualNP.Outside.V_meta_124488__k16.V_meta_124290__k13

namespace PEqualNP.Outside.V_meta_124488__k16.TableB10010030
open PEqualNP.Outside.V_meta_124488__k16.V_meta_124290__k13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scatter : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, w => Nat.bit (w.testBit i) (scatter is w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_zero (is : List Nat) : scatter is 0 = 0 := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.bit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_meet (is : List Nat) (a b : Nat) : scatter is (a &&& b) = scatter is a &&& scatter is b := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.testBit_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_join (is : List Nat) (a b : Nat) : scatter is (a ||| b) = scatter is a ||| scatter is b := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapped_run {m M g : Nat} (f : Nat → Nat) (F0 : f 0=0) (Fm : f m=M)
    (hm : ∀ a b, f (a &&& b) = f a &&& f b) (hj : ∀ a b, f (a ||| b) = f a ||| f b)
    {xs : List Nat} : ∀ {src : List Nat} {S : Set Nat}, WordBuilds m src xs →
      AvailableWord m (xs++src) g → (∀ w∈src, f w∈S) → 0∈S → M∈S → Sol Z0 M (f g) xs.length S := by
  have read {roots : List Nat} {S : Set Nat} {w : Nat} (h : AvailableWord m roots w)
      (s : ∀ w∈roots, f w∈S) (z : 0∈S) (o : M∈S) : f w∈S := by
    rcases h with rfl | rfl | mem
    · simpa only [F0] using z
    · simpa only [Fm] using o
    · exact s _ mem
  induction xs with
  | nil => intro src S _ avail supply z o; exact .done (read avail supply z o)
  | cons v xs ih =>
    intro src S built avail supply z o
    have next : AvailableWord m (xs++v::src) g := by
      rcases avail with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using h))
    have h := ih (S:=insert (f v) S) built.2 next (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (supply _ hw)) (Or.inr z) (Or.inr o)
    obtain ⟨a,b,ha,hb,eq|eq⟩ := built.1
    · subst v
      exact .bi (d:=false) (read ha supply z o) (read hb supply z o) (al0 ..) (by simpa only [hm,op,Bool.cond_false] using h)
    · subst v
      exact .bi (d:=true) (read ha supply z o) (read hb supply z o) (al0 ..) (by simpa only [hj,op,Bool.cond_true] using h)

end PEqualNP.Outside.V_meta_124488__k16.TableB10010030

namespace PEqualNP.Outside.V_meta_124488__k16.TableB10010030
variable {R : ℕ → ℕ}
open PEqualNP.Outside.V_meta_124488__k16.V_meta_124290__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scatterIndices : List Nat := [25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 25, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 25, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 25, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 25, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 25, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 25, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 25, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 25, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 25, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 25, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 15, 19, 20, 23, 25, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 4, 6, 9, 14, 16, 17, 18, 21, 22, 24, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 25, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 25, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 25, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 25, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 25, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 25, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 25, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fpack (Z w : Nat) := scatter scatterIndices w &&& mz Z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_meet (Z a b : Nat) : fpack Z (a &&& b) = fpack Z a &&& fpack Z b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [fpack,scatter_meet,Nat.testBit_and]
  cases (mz Z).testBit i <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_join (Z a b : Nat) : fpack Z (a ||| b) = fpack Z a ||| fpack Z b := by
  simp only [fpack,scatter_join,Nat.and_or_distrib_right]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem from_packed_word {Z cut t bound : Nat} {roots : List Nat}
    (prior : Imp [] Z bound) (top : fpack Z cut = mz Z) (target : fpack Z t = tz Z)
    (supply : ∀ w∈roots, ∃ v∈rawP, fpack Z w = v &&& mz Z) : Lower cut roots t bound := by
  intro vs built hit
  by_contra! small
  apply prior vs.length small
  rw [← target]
  apply mapped_run (fpack Z) (by simp [fpack,scatter_zero]) top (pack_meet Z) (pack_join Z) built hit
  · intro w hw
    obtain ⟨v,hv,eq⟩ := supply _ hw
    exact Or.inl ⟨v,by simpa [rawL] using hv,eq⟩
  · exact Or.inr (Set.mem_insert _ _)
  · exact Or.inr (Set.mem_insert_of_mem _ rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def stockB : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish_word (h : Imp [] 0 14) : Lower 33554431 stockB 10010030 14 := by
  apply from_packed_word h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124488__k16.TableB10010030

namespace PEqualNP.Outside.V_meta_124488__k16.Table124488.Via10010030
open PEqualNP.Outside.V_meta_124488__k16.V_meta_124290__k13
open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def minorBase : List Word := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev minorLower := Lower 33554431 minorBase 10010030 14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cells (i : Fin 36) : Fin 36 := (![18, 6, 24, 12, 0, 19, 7, 25, 13, 1, 20, 8, 26, 14, 2, 22, 10, 28, 16, 4, 21, 9, 27, 15, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : Fin 36 → Fin 36) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def board : Nat := 15694754128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def face : Nat := 0x1f7df7df
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def keep := sBase.map (· &&& face)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem subtable (prior : minorLower) : Lower face keep (board &&& face) 14 := by
  apply lowerRelabelMasked cells prior
  · decide +kernel
  · decide +kernel
  · unfold AvailableWord
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def forced : Finset Nat := {0xfc0000000, 0x820820820}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificates : List (Nat × Nat × Nat) :=
  [(0xfc0000000,31,1), (0x820820820,17,16)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certifies (d : Nat × Nat × Nat) : Bool :=
  board.testBit d.2.1 && !board.testBit d.2.2 &&
    sBase.all (fun a => decide (a.testBit d.2.1 = true → a.testBit d.2.2 = false → a = d.1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem forced_mem {k t S} (run : LiveWord (fullMask 36) board k t S)
    (sources : ∀ w ∈ S,w ∈ sBase) : forced ⊆ S := by
  have z := liveZero run
  subst t
  have yes : certificates.all certifies=true := by decide +kernel
  have coverage : forced = (certificates.map Prod.fst).toFinset := by decide +kernel
  intro w hw
  rw [coverage, List.mem_toFinset,List.mem_map] at hw
  obtain ⟨d,hd,rfl⟩ := hw
  have ok := List.all_eq_true.mp yes d hd
  simp only [certifies, Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨a,ha,ap,an⟩ := liveDirected run ok.1.1 ok.1.2
  have eq := (of_decide_eq_true (List.all_eq_true.mp ok.2 a (sources a ha))) ap an
  exact eq ▸ ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWord (prior : minorLower) : Lower (fullMask 36) sBase board 16 := by
  intro vs made hit
  have proper : properWord (fullMask 36) board := by unfold properWord; decide +kernel
  obtain ⟨k,t,S,limit,run,sub⟩ := extractWordLive (stockMaskedOfCheck (by decide +kernel)) made hit proper
  have every := forced_mem run sub
  have allflat : forced ⊆ flatSet face S := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨every hx,?_⟩
    have flat : ∀ u ∈ forced, maskedFlat face u := by unfold maskedFlat; decide +kernel
    exact flat x hx
  have cards := Finset.card_le_card allflat
  have n3 : forced.card = 2 := by decide +kernel
  rw [n3] at cards
  have nonconstant : ¬maskedFlat face board := by unfold maskedFlat; decide +kernel
  obtain ⟨n, fuel, built⟩ := maskedBuild run face (by decide +kernel) nonconstant
  have available : ∀ v ∈ projectedStock face S, AvailableWord face keep v := by
    intro v hv
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨x,sub _ hx,rfl⟩))
  obtain ⟨ys,length,builds,out⟩ := buildableWords built available
  have hard := subtable prior ys builds out
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower16 (prior : minorLower) (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15694754128 (6*i.val+j.val)) C) : 16 ≤ C.size := by
  let base : List (BitVec 36) := [0x3f,0xfc0,0x3f000,0xfc0000,0x3f000000,0xfc0000000,
    0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
  have fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have spec := hm g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at spec ⊢
    exact ⟨by tauto,spec.2⟩
  exact promLower base (0x3a77af150 : BitVec 36) 16 _ (by decide +kernel) (by decide +kernel) (lowerWord prior) C fan hm hr

end PEqualNP.Outside.V_meta_124488__k16.Table124488.Via10010030

namespace PEqualNP.Outside.V_meta_124488__k16.Table124488Bound16
open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : Circuit :=
  ⟨[⟨.or, [6, 8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [25, 26]⟩], 27⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15694754128 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PEqualNP.Outside.V_meta_124488__k16.Table124488Bound16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124488__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15694754128 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15694754128 (6 * i.val + j.val)) C →
  16 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124488__k16.Table124488Bound16.upper, ?_⟩
  intro C hm _ hr
  exact PEqualNP.Outside.V_meta_124488__k16.Table124488.Via10010030.lower16 (PEqualNP.Outside.V_meta_124488__k16.TableB10010030.finish_word PEqualNP.Outside.V_meta_124488__k16.TableB10010030.full14) C hm hr
