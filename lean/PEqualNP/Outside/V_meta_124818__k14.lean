import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124818__k14_aux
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
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 12) (hb : rb ≤ 12) (ha' : ra' ≤ 12) (hb' : rb' ≤ 12)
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
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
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
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q t (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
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
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht2
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl (by omega) fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht2]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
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
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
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
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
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
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl (by omega) fun x hx => ?_))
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
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q t (C n (Im n S)) := by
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
    · refine ⟨q, ?_, (hu.kill hn hc hs).mono le_rfl (Nat.le_succ t) subset_rfl⟩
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q 0 (C m (S : Set ℕ)))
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
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m (S : Set ℕ)))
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
def NN : Nat := 683
def AA : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffef 60) 0xfffbfffeffffbff) 60) 0xfeffffbfffeffff) 60) 0xbfffeffffbfffef) 60) 0xfffbfffeffffbff) 60) 0xfeffffbfffeffff) 60) 0xbfffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe) 60) 0xffffeffffeffffe)
def HX : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000100001 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100001) 60) 0x10000100000)
def HY : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400010 60) 0x400010000400) 60) 0x10000400010000) 60) 0x400010000400010) 60) 0x400010000400) 60) 0x10000400010000) 60) 0x400000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def badPol (l o : Nat) (w : W) : Bool :=
  (fun u => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def anyBadPol (l o : Nat) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (badPol l o w)) v
def twoBadPol (l o : Nat) (v : List W) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => false)
    (fun w _ ih seen => Bool.rec (motive := fun _ => Bool) (ih seen) (Bool.rec (motive := fun _ => Bool) (ih true) true seen) (badPol l o w)) v
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star))
          (F 1)
          (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst d l v) v false) d))
        false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v []))
      false
      (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst d l v) v) d))
    (Nat.beq n e)) v.length
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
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
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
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
def segsX : List (ℕ × ℕ) := [(0, 20), (20, 40), (40, 60), (60, 80), (80, 100), (100, 120), (120, 140), (140, 160), (160, 180), (180, 200), (200, 220), (220, 240), (240, 260), (260, 280), (280, 300), (300, 320), (320, 340)]
def segsY : List (ℕ × ℕ) := [(340, 358), (358, 376), (376, 394), (394, 412), (412, 430), (430, 448), (448, 466), (466, 484), (484, 502), (502, 520), (520, 538), (538, 556), (556, 574), (574, 592), (592, 610), (610, 628), (628, 646), (646, 664), (664, 682)]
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
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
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
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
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
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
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
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
  have hcl' : Cl P T k t b' S' := by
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
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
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
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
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
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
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
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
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
    (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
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
omit X in
lemma badPol_spec {l o : ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) {w : W} (hw : w ∈ v)
    (ho : o = wst true l v) (hb : badPol l o w = true) :
    ∃ i j, l.testBit i = true ∧ l.testBit j = true ∧ Uq NN true S w.s i ∧ Uq NN true S w.s j ∧ w.s.testBit i ≠ w.s.testBit j := by
  subst ho
  unfold badPol at hb
  dsimp only at hb
  rw [bR, bR] at hb
  generalize hu : Nat.land (sp true l w.s) (wst true l v) = u at hb
  cases h0 : Nat.beq (Nat.land u w.s) 0 with
  | true => rw [h0] at hb; simp at hb
  | false =>
    cases h1 : Nat.beq (Nat.land u w.s) u with
    | true => rw [h0, h1] at hb; simp at hb
    | false =>
      have hne0 : (u &&& w.s) ≠ 0 := fun e => by rw [nl, e] at h0; simp at h0
      have hneu : (u &&& w.s) ≠ u := fun e => by rw [nl, e] at h1; simp at h1
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne0
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      have hne2 : ∃ j, (u &&& w.s).testBit j ≠ u.testBit j := by
        by_contra hc; push Not at hc; exact hneu (Nat.eq_of_testBit_eq hc)
      obtain ⟨j, hj⟩ := hne2
      rw [Nat.testBit_and] at hj
      have huj : u.testBit j = true := by
        cases h : u.testBit j <;> simp [h] at hj ⊢
      have hwj : w.s.testBit j = false := by
        cases h : w.s.testBit j <;> simp [h, huj] at hj ⊢
      subst hu
      obtain ⟨li, ui⟩ := uq_of hr hw hi.1
      obtain ⟨lj, uj⟩ := uq_of hr hw huj
      exact ⟨i, j, li, lj, ui, uj, by rw [hi.2, hwj]; decide⟩
omit X in
lemma anyBadPol_true {l o : ℕ} : ∀ {v : List W}, anyBadPol l o v = true → ∃ w ∈ v, badPol l o w = true
  | [], h => by simp [anyBadPol] at h
  | w :: v, h => by
    change (Bool.rec (motive := fun _ => Bool) (anyBadPol l o v) true (badPol l o w) : Bool) = true at h
    rw [bR] at h
    cases hb : badPol l o w with
    | true => exact ⟨w, by simp, hb⟩
    | false =>
      rw [hb, Bool.cond_false] at h
      obtain ⟨w', hw', h'⟩ := anyBadPol_true h
      exact ⟨w', by simp [hw'], h'⟩
omit X in
lemma twoBadPol_true_aux {l o : ℕ} : ∀ {v : List W} {seen : Bool}, twoBadPol l o v seen = true →
    (seen = true ∧ ∃ w ∈ v, badPol l o w = true) ∨
    (∃ w1 w2, [w1, w2].Sublist v ∧ badPol l o w1 = true ∧ badPol l o w2 = true)
  | [], _, h => by simp [twoBadPol] at h
  | w :: v, seen, h => by
    change (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v seen) (Bool.rec (motive := fun _ => Bool) (twoBadPol l o v true) true seen) (badPol l o w) : Bool) = true at h
    rw [bR, bR] at h
    cases hb : badPol l o w with
    | false =>
      rw [hb, Bool.cond_false] at h
      rcases twoBadPol_true_aux h with ⟨hs, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
      · exact Or.inl ⟨hs, w', by simp [hw'], h'⟩
      · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
    | true =>
      rw [hb, Bool.cond_true] at h
      cases seen with
      | true => exact Or.inl ⟨rfl, w, by simp, hb⟩
      | false =>
        rw [Bool.cond_false] at h
        rcases twoBadPol_true_aux h with ⟨_, w', hw', h'⟩ | ⟨w1, w2, hsub, h1, h2⟩
        · exact Or.inr ⟨w, w', (List.singleton_sublist.2 hw').cons_cons w, hb, h'⟩
        · exact Or.inr ⟨w1, w2, hsub.cons w, h1, h2⟩
lemma anyBadPol_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) (htp : pos' t = true) : anyBadPol l (wst (pos' t) l r) r = false := by
  cases h : anyBadPol l (wst (pos' t) l r) r with
  | false => rfl
  | true =>
    exfalso
    rw [htp] at h
    obtain ⟨w, hw, hbp⟩ := anyBadPol_true h
    obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hr.rep hw rfl hbp
    have hs := hm.size
    have hcard := hr.rep.card
    have htight : S.card + t = k' + 1 := by omega
    exact hne (polar hm.1 hm.2 htight (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w, hw, rfl⟩) ui uj)
lemma nk_pol_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (htp : pos' t = true) (h2 : twoBadPol l (wst (pos' t) l v) v false = true) : NK R m T k' t S := by
  rw [htp] at h2
  have htwo : ∃ w1 w2, [w1, w2].Sublist v ∧ badPol l (wst true l v) w1 = true ∧ badPol l (wst true l v) w2 = true := by
    rcases twoBadPol_true_aux h2 with ⟨hc, _⟩ | h
    · simp at hc
    · exact h
  obtain ⟨w1, w2, hsub, hb1, hb2⟩ := htwo
  have hw1 : w1 ∈ v := hsub.subset (by simp)
  have hw2 : w2 ∈ v := hsub.subset (by simp)
  have hne12 : w1.s ≠ w2.s := by
    have hne : w1 ≠ w2 := by have := hs.rep.nodup.sublist hsub; simpa using this
    exact fun e => hne (hs.rep.inj hw1 hw2 e)
  have av : ∀ a : ℕ, ∃ p ∈ S, p ≠ a ∧ ∃ i j, Lg NN m T i ∧ Lg NN m T j ∧ Uq NN true S p i ∧ Uq NN true S p j ∧ p.testBit i ≠ p.testBit j := by
    intro a
    by_cases h1 : w1.s = a
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw2 rfl hb2
      exact ⟨w2.s, hs.rep.mem.2 ⟨w2, hw2, rfl⟩, fun e => hne12 (h1.trans e.symm), i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
    · obtain ⟨i, j, li, lj, ui, uj, hne⟩ := badPol_spec hs.rep hw1 rfl hb1
      exact ⟨w1.s, hs.rep.mem.2 ⟨w1, hw1, rfl⟩, h1, i, j, (X.lg _ li).1, (X.lg _ lj).1, ui, uj, hne⟩
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    have hmin := hb.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    have htight : (insert (op d a b) U).card + t = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := bi_uq2 (Or.inl rfl) hl li hp (fun e => absurd e hpa) (fun _ => hbU) ui
    have vj := bi_uq2 (Or.inl rfl) hl lj hp (fun e => absurd e hpa) (fun _ => hbU) uj
    have hpol := polar hl hmin.2 htight li lj (phi_mem (g := op d a b) hp) vi vj
    rw [pol_phi hab ui vi, pol_phi hab uj vj] at hpol
    exact hne hpol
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
    have hmin := hu.min hl hm.2
    have hsz1 := hmin.size.1
    rw [Finset.card_insert_of_notMem hf] at hsz1
    rw [eS] at hx
    have htight : (insert (a ^^^ m) U).card + t0 = k0 + 1 := by rw [Finset.card_insert_of_notMem hf]; omega
    obtain ⟨p, hp, hpa, i, j, li, lj, ui, uj, hne⟩ := av a
    have vi := un_uq2 li (fun e => absurd e hpa) hp ui
    have vj := un_uq2 lj (fun e => absurd e hpa) hp uj
    simp only [hpa, if_false] at vi vj
    have mp : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    exact hne (polar hl hmin.2 htight li lj mp vi vj)
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F =
      bif Nat.beq v.length (k + 1 - t) then
        (bif (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) then false else
          (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0))
      else
        (bif Nat.beq (v.length + 1) (k + 1 - t) then
          (bif bip l (wst (pos' t) l v) v [] then false else
            (bif (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) then F 1 else
              (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)))
        else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star))
            (F 1)
            (Bool.rec (motive := fun _ => Bool) false (twoBadPol l (wst (pos' t) l v) v false) (pos' t)))
          false (bip l (wst (pos' t) l v) v []))
        (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v []))
        false
        (Bool.rec (motive := fun _ => Bool) false (anyBadPol l (wst (pos' t) l v) v) (pos' t)))
      (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hbp : (bif pos' t then anyBadPol l (wst (pos' t) l v) v else false) = false := by
      cases htp : pos' t with
      | false => rfl
      | true => simpa [htp] using anyBadPol_ok X hs hm hk (by omega) htp
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hbp, hr]; rfl, Or.inl rfl⟩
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
      cases hp2 : (bif pos' t then twoBadPol l (wst (pos' t) l v) v false else false) with
      | true =>
        have htp : pos' t = true := by
          cases h : pos' t <;> simp [h] at hp2 ⊢
        have h2t : twoBadPol l (wst (pos' t) l v) v false = true := by simpa [htp] using hp2
        exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2]; rfl, Or.inr ⟨rfl, by omega, nk_pol_ok X hs hm (by omega) htp h2t⟩⟩
      | false =>
        cases h3 : flk l (wst (pos' t) l v) v star with
        | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inl rfl⟩
        | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, hp2, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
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
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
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
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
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
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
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
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S' := by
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
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ ((hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol).mono le_rfl (Nat.le_succ t) subset_rfl)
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
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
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
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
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
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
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
  have : Std.Symm (fun a c : V_meta_124818__k14_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (V_meta_124818__k14_aux.X → V_meta_124818__k14_aux.X → Bool) → List V_meta_124818__k14_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_124818__k14_aux.X → V_meta_124818__k14_aux.X → Bool) → List V_meta_124818__k14_aux.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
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
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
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
        have : a.s = c.s := congrArg V_meta_124818__k14_aux.X.s e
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
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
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
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k t Q := hl.sol.mono le_rfl le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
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
      refine hl.toZ0.sol.mono le_rfl (Nat.le_succ t) fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl le_rfl ?_))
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
      refine hl.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_))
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
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun z hz => ?_)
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
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (V_meta_124818__k14_aux.X → V_meta_124818__k14_aux.X → Bool) → List V_meta_124818__k14_aux.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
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
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl le_rfl fun x hx => ?_)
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
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_124818__k14_aux.X.s e))
end sound
def rawP : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xdffff7fffdffff0) 60) 0xf0000f0000f0) 60) 0xf0000f0000f0) 60) 0xf0000f0000f0) 60) 0xf0000f0000f0) 60) 0xf0000f0000f0) 60) 0xf0000f000060) 60) 0x1800060001800) 60) 0x60001800060001) 60) 0x800060001800060) 60) 0x1800060001800) 60) 0x60001800060001) 60) 0x800060000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xffffeffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff0000 60) 0x0) 60) 0x1000010000100) 60) 0x1000010000100) 60) 0x1000010000100) 60) 0x1000010000100) 60) 0x1000010000100) 60) 0x1000010000f80) 60) 0x3e000f8003e000) 60) 0xf8003e000f8003e) 60) 0xf8003e000f80) 60) 0x3e000f8003e000) 60) 0xf8003e000f8003e) 60) 0xf80000000000) 60) 0x0) 60) 0x0) 60) 0xffffe) 60) 0xffffeffffeffffe) 60) 0xffffe0000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffdff 60) 0xff7fffc00000000) 60) 0x0) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0000e00) 60) 0xe0000e0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x7000000000000) 60) 0x0) 60) 0xffffe) 60) 0xffffeffffe00000) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdffff7 60) 0xfffdffff0000000) 60) 0x0) 60) 0x0) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f0001f000) 60) 0x1f0001f00008000) 60) 0x200008000200008) 60) 0x200008000200) 60) 0x8000200008000) 60) 0x200008000200008) 60) 0x200008000200) 60) 0x8000000000000) 60) 0x0) 60) 0xffffe00000) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fff 60) 0xc00000000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x600006000060000) 60) 0x600006000060000) 60) 0x600006000060000) 60) 0x600006000060000) 60) 0x600006000060000) 60) 0x6000060000f0003) 60) 0xc000f0003c000f0) 60) 0x3c000f0003c00) 60) 0xf0003c000f0003) 60) 0xc000f0003c000f0) 60) 0x3c000f0003c00) 60) 0xf0000000000000) 60) 0xffffeffffeffffe) 60) 0xffffe0000000000) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff7fffdff 60) 0xff7fffc00000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x7) 60) 0x800078000780007) 60) 0x800078000780007) 60) 0x800078000780007) 60) 0x800078000780007) 60) 0x800078000780007) 60) 0x80007800030000c) 60) 0x30000c000300) 60) 0xc00030000c000) 60) 0x30000c00030000c) 60) 0x30000c000300) 60) 0xc00030000c000) 60) 0x30000ffffeffffe) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc00000000 60) 0x0) 60) 0x1ffff0000000) 60) 0x1ffff0000) 60) 0x0) 60) 0x811008110081100) 60) 0x811008110081100) 60) 0x811008110081100) 60) 0x811008110081100) 60) 0x811008110081100) 60) 0x811008110011020) 60) 0x440811020440811) 60) 0x20440811020440) 60) 0x811020440811020) 60) 0x440811020440811) 60) 0x20440811020440) 60) 0x811020000000000) 60) 0x0) 60) 0xffffe0000000000) 60) 0xffffe00000) 60) 0x0) 60) 0xffffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7 60) 0xfffc00000000000) 60) 0x7fffc00000000) 60) 0x1ffff0) 60) 0x22100221002210) 60) 0x22100221002210) 60) 0x22100221002210) 60) 0x22100221002210) 60) 0x22100221002210) 60) 0x22100221120084) 60) 0x802120084802120) 60) 0x84802120084802) 60) 0x120084802120084) 60) 0x802120084802120) 60) 0x84802120084802) 60) 0x1200800000ffffe) 60) 0xffffe) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0xffffe0000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xc000000001ffff0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x240002400024000) 60) 0x240002400024000) 60) 0x240002400024000) 60) 0x240002400024000) 60) 0x240002400024000) 60) 0x240002400202148) 60) 0x85202148085202) 60) 0x148085202148085) 60) 0x202148085202148) 60) 0x85202148085202) 60) 0x148085202148085) 60) 0x20214ffffe00000) 60) 0x0) 60) 0x0) 60) 0xffffe0000000000) 60) 0xffffe) 60) 0xffffe00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff 60) 0xff0000000000000) 60) 0x7fffc00000) 60) 0x1ff) 60) 0xff0000000000000) 60) 0x7fffc00001) 60) 0x84210842108421) 60) 0x84210842108421) 60) 0x84210842108421) 60) 0x84210842108421) 60) 0x84210842108421) 60) 0x84210842040201) 60) 0x8040201008040) 60) 0x201008040201008) 60) 0x40201008040201) 60) 0x8040201008040) 60) 0x201008040201008) 60) 0x40200000000000) 60) 0xffffe00000) 60) 0x0) 60) 0x0) 60) 0xffffe00000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc00 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1ffff0000000002) 60) 0x420004200042) 60) 0x420004200042) 60) 0x420004200042) 60) 0x420004200042) 60) 0x420004200042) 60) 0x42000408c402) 60) 0x31008c40231008c) 60) 0x40231008c402310) 60) 0x8c40231008c402) 60) 0x31008c40231008c) 60) 0x40231008c402310) 60) 0x8c400000000000) 60) 0xffffe0000000000) 60) 0xffffeffffe) 60) 0x0) 60) 0xffffe0000000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff0000000 60) 0x1ffff0000) 60) 0x1ffff0000000000) 60) 0x7fffc00) 60) 0x7fff) 60) 0xc00000000000004) 60) 0x508845088450884) 60) 0x508845088450884) 60) 0x508845088450884) 60) 0x508845088450884) 60) 0x508845088450884) 60) 0x508845088000800) 60) 0x20000800020000) 60) 0x800020000800020) 60) 0x800020000800) 60) 0x20000800020000) 60) 0x800020000800020) 60) 0x800000000000) 60) 0x0) 60) 0x0) 60) 0xffffe) 60) 0x0) 60) 0x0)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
def kz (Z : ℕ) : ℕ := (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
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
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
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
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 12 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 12 := rfl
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
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 181
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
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
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 12) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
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
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl le_rfl (C_mono Set.subset_union_right))⟩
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
    have : Std.Symm (fun a b : V_meta_124818__k14_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_124818__k14_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q 1 (C (mz Z) (WZ E Z))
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
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < min L 2, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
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
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q 1 (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, ht1, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl ht1 hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl ht1 hCS)⟩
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
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl ht1 (C_mono (Im_WZ h3 hSW)))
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
      refine hraw k (by omega) (hl.sol.mono le_rfl ht1 ?_)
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
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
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
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ht1 ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 16 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range (min e.2 2)))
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
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range (min L 2)).all (fun t => mFull (selT M t))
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
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def ncL (gs : List Gate) : ℕ := (gs.filter fun g => isNotOp g.op).length
lemma ncL_eq (C : Circuit) : ncL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold ncL PEqualNP.NotBracket.notCount
  congr 1; apply List.filter_congr; intro g _; cases g.op <;> rfl
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (ncL gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length (ncL (g :: gs)) S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) (by unfold ncL; simp only [List.filter_cons]; split_ifs <;> simp) subset_rfl
    have go : Sol Z0 m T gs.length (ncL gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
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
      | i :: j :: r =>
        have : ncL ({ op := GateOp.and, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: r =>
        have : ncL ({ op := GateOp.or, inputs := i :: j :: r } :: gs) = ncL gs := rfl
        rw [this]; exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: r =>
        have : ncL ({ op := GateOp.not, inputs := i :: r } :: gs) = ncL gs + 1 := rfl
        rw [this]; exact .un (rd i) go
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

def inputs : List ℕ := rawP.map (· &&& mz 0)
def question (i j : Fin 6) : List Bool := PEqualNP.Represents.oneEach i j
def answer (i j : Fin 6) : Bool := (6899720069 : ℕ).testBit (6 * i.val + j.val)
def pairedRows : ℕ := 0x238e38e38e38e38e38e38e38e30228a28a28a28a28a28a28a28a202186186186186186186186186101e79e79e79e79e79e79e79e79e01d75d75d75d75d75d75d75d75d01a69a69a69a69a69a69a69a69a0175d75d75d75d75d75d75d75d70155555555555555555555555550145145145145145145145145140134d34d34d34d34d34d34d34d301249249249249249249249249201145145145145145145145145100f3cf3cf3cf3cf3cf3cf3cf3cf00d34d34d34d34d34d34d34d34d0061861861861861861861861860051451451451451451451451450041041041041041041041041040030c30c30c30c30c30c30c30c30010410410410410410410410410238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c10238a179d6975544d244f3461440c100081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c200081f71b65859038c2ca2481c20008208208208208208208208208208007df7df7df7df7df7df7df7df7df7c071c71c71c71c71c71c71c71c71c7006db6db6db6db6db6db6db6db6db6c065965965965965965965965965964061861861861861861861861861860059659659659659659659659659658041041041041041041041041041040038e38e38e38e38e38e38e38e38e38030c30c30c30c30c30c30c30c30c3002cb2cb2cb2cb2cb2cb2cb2cb2cb2c028a28a28a28a28a28a28a28a28a2802492492492492492492492492492402082082082082082082082082082001c71c71c71c71c71c71c71c71c71c0082082082082082082082082082080000000000000000000000000000000
def chosenPair (k : ℕ) : Fin 6 × Fin 6 :=
  let code := (pairedRows >>> (6 * k)) % 64
  (⟨(code / 6) % 6, Nat.mod_lt _ (by decide)⟩, ⟨code % 6, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows : ∀ k : Fin 1366, (mz 0).testBit k.val = true →
    inputs.map (fun x => x.testBit k.val) = question (chosenPair k.val).1 (chosenPair k.val).2 ∧
      answer (chosenPair k.val).1 (chosenPair k.val).2 = (tz 0).testBit k.val := by decide +kernel

lemma onRows (D : Circuit) (fan : FanInTwo D) (hnot : PEqualNP.NotBracket.notCount D ≤ 1)
    (right : ∀ (i j : Fin 6), D.eval (question i j) = answer i j) :
    Sol Z0 (mz 0) (tz 0) D.size 1 (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gs, out⟩ := D
  have sub : ∀ x ∈ inputs, x &&& mz 0 = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [Nat.and_assoc, Nat.and_self]
  have initial : ∀ x ∈ inputs, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, by simpa [rawL] using hw, rfl⟩
  refine (ex_sol (mz 0) gs inputs _ initial (Or.inr (Set.mem_insert _ _))
    (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨out, ?_⟩).mono le_rfl (by simpa [ncL_eq ⟨gs, out⟩] using hnot) subset_rfl
  have outSub := getD_mem (S := {x | x &&& mz 0 = x}) (ex_sub (mz 0) sub (gs := gs))
    (by simp) out
  have targetSub : tz 0 &&& mz 0 = tz 0 := by simp [tz, nl, Nat.and_assoc]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases active : (mz 0).testBit k = true
  · have within : k < 1366 := by
      by_contra! large
      have small : mz 0 < 2 ^ 1366 := by decide +kernel
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))
      simp [active] at off
    obtain ⟨hq, ha⟩ := rows ⟨k, within⟩ active
    rw [← getD_map, ex_bit (mz 0) active gs inputs fan, hq]
    exact (right (chosenPair k).1 (chosenPair k).2).trans ha
  · have off := Bool.eq_false_iff.mpr active
    have left := congrArg (fun n : ℕ => n.testBit k) outSub
    have rhs := congrArg (fun n : ℕ => n.testBit k) targetSub
    simp only [Nat.testBit_and, off, Bool.and_false] at left rhs
    exact left.symm.trans rhs

def refs583 : List (Nat × Nat) := []
theorem refs583ok : ∀ e∈refs583, Imp [] e.1 e.2 := by
  simp [refs583]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res583 : Imp [] 583 7 := imp_okE (e:=(583,7)) (E:=[]) (Q:=refs583) (Or.inl rfl) (by decide +kernel) refs583ok
def refs587 : List (Nat × Nat) := []
theorem refs587ok : ∀ e∈refs587, Imp [] e.1 e.2 := by
  simp [refs587]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res587 : Imp [] 587 7 := imp_okE (e:=(587,7)) (E:=[]) (Q:=refs587) (Or.inl rfl) (by decide +kernel) refs587ok
def refs519 : List (Nat × Nat) := [(583, 7)]
theorem refs519ok : ∀ e∈refs519, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs519,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res583
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res519 : Imp [] 519 8 := imp_okE (e:=(519,8)) (E:=[]) (Q:=refs519) (Or.inl rfl) (by decide +kernel) refs519ok
def refs595 : List (Nat × Nat) := []
theorem refs595ok : ∀ e∈refs595, Imp [] e.1 e.2 := by
  simp [refs595]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res595 : Imp [] 595 7 := imp_okE (e:=(595,7)) (E:=[]) (Q:=refs595) (Or.inl rfl) (by decide +kernel) refs595ok
def refs531 : List (Nat × Nat) := [(595, 7)]
theorem refs531ok : ∀ e∈refs531, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs531,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res595
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res531 : Imp [] 531 8 := imp_okE (e:=(531,8)) (E:=[]) (Q:=refs531) (Or.inl rfl) (by decide +kernel) refs531ok
def refs579 : List (Nat × Nat) := [(583, 7), (587, 7)]
theorem refs579ok : ∀ e∈refs579, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs579,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res583
  · exact res587
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res579 : Imp [] 579 8 := imp_okE (e:=(579,8)) (E:=[]) (Q:=refs579) (Or.inl rfl) (by decide +kernel) refs579ok
def refs2691 : List (Nat × Nat) := []
theorem refs2691ok : ∀ e∈refs2691, Imp [] e.1 e.2 := by
  simp [refs2691]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2691 : Imp [] 2691 7 := imp_okE (e:=(2691,7)) (E:=[]) (Q:=refs2691) (Or.inl rfl) (by decide +kernel) refs2691ok
def refs643 : List (Nat × Nat) := [(2691, 7)]
theorem refs643ok : ∀ e∈refs643, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs643,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2691
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res643 : Imp [] 643 8 := imp_okE (e:=(643,8)) (E:=[]) (Q:=refs643) (Or.inl rfl) (by decide +kernel) refs643ok
def refs2819 : List (Nat × Nat) := []
theorem refs2819ok : ∀ e∈refs2819, Imp [] e.1 e.2 := by
  simp [refs2819]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2819 : Imp [] 2819 7 := imp_okE (e:=(2819,7)) (E:=[]) (Q:=refs2819) (Or.inl rfl) (by decide +kernel) refs2819ok
def refs771 : List (Nat × Nat) := [(2819, 7)]
theorem refs771ok : ∀ e∈refs771, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs771,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2819
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res771 : Imp [] 771 8 := imp_okE (e:=(771,8)) (E:=[]) (Q:=refs771) (Or.inl rfl) (by decide +kernel) refs771ok
def refs2567 : List (Nat × Nat) := []
theorem refs2567ok : ∀ e∈refs2567, Imp [] e.1 e.2 := by
  simp [refs2567]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2567 : Imp [] 2567 7 := imp_okE (e:=(2567,7)) (E:=[]) (Q:=refs2567) (Or.inl rfl) (by decide +kernel) refs2567ok
def refs2579 : List (Nat × Nat) := []
theorem refs2579ok : ∀ e∈refs2579, Imp [] e.1 e.2 := by
  simp [refs2579]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2579 : Imp [] 2579 7 := imp_okE (e:=(2579,7)) (E:=[]) (Q:=refs2579) (Or.inl rfl) (by decide +kernel) refs2579ok
def refs2627 : List (Nat × Nat) := []
theorem refs2627ok : ∀ e∈refs2627, Imp [] e.1 e.2 := by
  simp [refs2627]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2627 : Imp [] 2627 7 := imp_okE (e:=(2627,7)) (E:=[]) (Q:=refs2627) (Or.inl rfl) (by decide +kernel) refs2627ok
def refs2563 : List (Nat × Nat) := [(2567, 7), (2579, 7), (2627, 7), (2691, 7)]
theorem refs2563ok : ∀ e∈refs2563, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2563,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2567
  · exact res2579
  · exact res2627
  · exact res2691
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2563 : Imp [] 2563 9 := imp_okE (e:=(2563,9)) (E:=[]) (Q:=refs2563) (Or.inl rfl) (by decide +kernel) refs2563ok
def refs515 : List (Nat × Nat) := [(583, 7), (587, 7), (519, 8), (531, 8), (579, 8), (643, 8), (771, 8), (2563, 9)]
theorem refs515ok : ∀ e∈refs515, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs515,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res583
  · exact res587
  · exact res519
  · exact res531
  · exact res579
  · exact res643
  · exact res771
  · exact res2563
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res515 : Imp [] 515 10 := imp_okE (e:=(515,10)) (E:=[]) (Q:=refs515) (Or.inl rfl) (by decide +kernel) refs515ok
def refs2131 : List (Nat × Nat) := []
theorem refs2131ok : ∀ e∈refs2131, Imp [] e.1 e.2 := by
  simp [refs2131]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2131 : Imp [] 2131 7 := imp_okE (e:=(2131,7)) (E:=[]) (Q:=refs2131) (Or.inl rfl) (by decide +kernel) refs2131ok
def refs2067 : List (Nat × Nat) := [(2131, 7), (2579, 7)]
theorem refs2067ok : ∀ e∈refs2067, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2067,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2131
  · exact res2579
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2067 : Imp [] 2067 8 := imp_okE (e:=(2067,8)) (E:=[]) (Q:=refs2067) (Or.inl rfl) (by decide +kernel) refs2067ok
def refs2115 : List (Nat × Nat) := []
theorem refs2115ok : ∀ e∈refs2115, Imp [] e.1 e.2 := by
  simp [refs2115]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2115 : Imp [] 2115 8 := imp_okE (e:=(2115,8)) (E:=[]) (Q:=refs2115) (Or.inl rfl) (by decide +kernel) refs2115ok
def refs2243 : List (Nat × Nat) := []
theorem refs2243ok : ∀ e∈refs2243, Imp [] e.1 e.2 := by
  simp [refs2243]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2243 : Imp [] 2243 7 := imp_okE (e:=(2243,7)) (E:=[]) (Q:=refs2243) (Or.inl rfl) (by decide +kernel) refs2243ok
def refs2179 : List (Nat × Nat) := [(2243, 7), (2691, 7)]
theorem refs2179ok : ∀ e∈refs2179, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2179,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2243
  · exact res2691
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2179 : Imp [] 2179 8 := imp_okE (e:=(2179,8)) (E:=[]) (Q:=refs2179) (Or.inl rfl) (by decide +kernel) refs2179ok
def refs2051 : List (Nat × Nat) := [(2067, 8), (2115, 8), (2179, 8), (2563, 9)]
theorem refs2051ok : ∀ e∈refs2051, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2051,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2067
  · exact res2115
  · exact res2179
  · exact res2563
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2051 : Imp [] 2051 10 := imp_okE (e:=(2051,10)) (E:=[]) (Q:=refs2051) (Or.inl rfl) (by decide +kernel) refs2051ok
def refs3 : List (Nat × Nat) := [(515, 10), (2051, 10)]
theorem refs3ok : ∀ e∈refs3, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res515
  · exact res2051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3 : Imp [] 3 11 := imp_okE (e:=(3,11)) (E:=[]) (Q:=refs3) (Or.inl rfl) (by decide +kernel) refs3ok
def refs71 : List (Nat × Nat) := [(583, 7)]
theorem refs71ok : ∀ e∈refs71, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs71,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res583
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res71 : Imp [] 71 8 := imp_okE (e:=(71,8)) (E:=[]) (Q:=refs71) (Or.inl rfl) (by decide +kernel) refs71ok
def refs203 : List (Nat × Nat) := []
theorem refs203ok : ∀ e∈refs203, Imp [] e.1 e.2 := by
  simp [refs203]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res203 : Imp [] 203 6 := imp_okE (e:=(203,6)) (E:=[]) (Q:=refs203) (Or.inl rfl) (by decide +kernel) refs203ok
def refs75 : List (Nat × Nat) := [(203, 6), (587, 7)]
theorem refs75ok : ∀ e∈refs75, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs75,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res203
  · exact res587
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res75 : Imp [] 75 8 := imp_okE (e:=(75,8)) (E:=[]) (Q:=refs75) (Or.inl rfl) (by decide +kernel) refs75ok
def refs67 : List (Nat × Nat) := [(71, 8), (75, 8), (579, 8), (2115, 8)]
theorem refs67ok : ∀ e∈refs67, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs67,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res71
  · exact res75
  · exact res579
  · exact res2115
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res67 : Imp [] 67 9 := imp_okE (e:=(67,9)) (E:=[]) (Q:=refs67) (Or.inl rfl) (by decide +kernel) refs67ok
def refs581 : List (Nat × Nat) := [(583, 7)]
theorem refs581ok : ∀ e∈refs581, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs581,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res583
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res581 : Imp [] 581 8 := imp_okE (e:=(581,8)) (E:=[]) (Q:=refs581) (Or.inl rfl) (by decide +kernel) refs581ok
def refs69 : List (Nat × Nat) := [(71, 8), (581, 8)]
theorem refs69ok : ∀ e∈refs69, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs69,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res71
  · exact res581
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res69 : Imp [] 69 9 := imp_okE (e:=(69,9)) (E:=[]) (Q:=refs69) (Or.inl rfl) (by decide +kernel) refs69ok
def refs65 : List (Nat × Nat) := [(67, 9), (69, 9)]
theorem refs65ok : ∀ e∈refs65, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs65,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res67
  · exact res69
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res65 : Imp [] 65 10 := imp_okE (e:=(65,10)) (E:=[]) (Q:=refs65) (Or.inl rfl) (by decide +kernel) refs65ok
def refs74 : List (Nat × Nat) := [(75, 8)]
theorem refs74ok : ∀ e∈refs74, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs74,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res75
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res74 : Imp [] 74 9 := imp_okE (e:=(74,9)) (E:=[]) (Q:=refs74) (Or.inl rfl) (by decide +kernel) refs74ok
def refs66 : List (Nat × Nat) := [(67, 9), (74, 9)]
theorem refs66ok : ∀ e∈refs66, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs66,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res67
  · exact res74
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res66 : Imp [] 66 10 := imp_okE (e:=(66,10)) (E:=[]) (Q:=refs66) (Or.inl rfl) (by decide +kernel) refs66ok
def refs64 : List (Nat × Nat) := [(65, 10), (66, 10)]
theorem refs64ok : ∀ e∈refs64, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs64,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res65
  · exact res66
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res64 : Imp [] 64 11 := imp_okE (e:=(64,11)) (E:=[]) (Q:=refs64) (Or.inl rfl) (by decide +kernel) refs64ok
def refs425 : List (Nat × Nat) := []
theorem refs425ok : ∀ e∈refs425, Imp [] e.1 e.2 := by
  simp [refs425]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res425 : Imp [] 425 7 := imp_okE (e:=(425,7)) (E:=[]) (Q:=refs425) (Or.inl rfl) (by decide +kernel) refs425ok
def refs393 : List (Nat × Nat) := [(425, 7)]
theorem refs393ok : ∀ e∈refs393, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs393,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res425
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res393 : Imp [] 393 8 := imp_okE (e:=(393,8)) (E:=[]) (Q:=refs393) (Or.inl rfl) (by decide +kernel) refs393ok
def refs265 : List (Nat × Nat) := [(393, 8)]
theorem refs265ok : ∀ e∈refs265, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs265,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res393
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res265 : Imp [] 265 8 := imp_okE (e:=(265,8)) (E:=[]) (Q:=refs265) (Or.inl rfl) (by decide +kernel) refs265ok
def refs780 : List (Nat × Nat) := []
theorem refs780ok : ∀ e∈refs780, Imp [] e.1 e.2 := by
  simp [refs780]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res780 : Imp [] 780 7 := imp_okE (e:=(780,7)) (E:=[]) (Q:=refs780) (Or.inl rfl) (by decide +kernel) refs780ok
def refs268 : List (Nat × Nat) := [(780, 7)]
theorem refs268ok : ∀ e∈refs268, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs268,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res780
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res268 : Imp [] 268 8 := imp_okE (e:=(268,8)) (E:=[]) (Q:=refs268) (Or.inl rfl) (by decide +kernel) refs268ok
def refs420 : List (Nat × Nat) := []
theorem refs420ok : ∀ e∈refs420, Imp [] e.1 e.2 := by
  simp [refs420]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res420 : Imp [] 420 7 := imp_okE (e:=(420,7)) (E:=[]) (Q:=refs420) (Or.inl rfl) (by decide +kernel) refs420ok
def refs292 : List (Nat × Nat) := [(420, 7)]
theorem refs292ok : ∀ e∈refs292, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs292,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res420
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res292 : Imp [] 292 8 := imp_okE (e:=(292,8)) (E:=[]) (Q:=refs292) (Or.inl rfl) (by decide +kernel) refs292ok
def refs417 : List (Nat × Nat) := [(425, 7)]
theorem refs417ok : ∀ e∈refs417, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs417,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res425
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res417 : Imp [] 417 8 := imp_okE (e:=(417,8)) (E:=[]) (Q:=refs417) (Or.inl rfl) (by decide +kernel) refs417ok
def refs385 : List (Nat × Nat) := [(393, 8), (417, 8)]
theorem refs385ok : ∀ e∈refs385, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs385,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res393
  · exact res417
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res385 : Imp [] 385 9 := imp_okE (e:=(385,9)) (E:=[]) (Q:=refs385) (Or.inl rfl) (by decide +kernel) refs385ok
def refs386 : List (Nat × Nat) := []
theorem refs386ok : ∀ e∈refs386, Imp [] e.1 e.2 := by
  simp [refs386]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res386 : Imp [] 386 7 := imp_okE (e:=(386,7)) (E:=[]) (Q:=refs386) (Or.inl rfl) (by decide +kernel) refs386ok
def refs770 : List (Nat × Nat) := [(771, 8)]
theorem refs770ok : ∀ e∈refs770, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs770,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res771
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res770 : Imp [] 770 8 := imp_okE (e:=(770,8)) (E:=[]) (Q:=refs770) (Or.inl rfl) (by decide +kernel) refs770ok
def refs258 : List (Nat × Nat) := [(386, 7), (770, 8)]
theorem refs258ok : ∀ e∈refs258, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs258,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res386
  · exact res770
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res258 : Imp [] 258 9 := imp_okE (e:=(258,9)) (E:=[]) (Q:=refs258) (Or.inl rfl) (by decide +kernel) refs258ok
def refs416 : List (Nat × Nat) := [(420, 7), (417, 8)]
theorem refs416ok : ∀ e∈refs416, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs416,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res420
  · exact res417
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res416 : Imp [] 416 8 := imp_okE (e:=(416,8)) (E:=[]) (Q:=refs416) (Or.inl rfl) (by decide +kernel) refs416ok
def refs801 : List (Nat × Nat) := []
theorem refs801ok : ∀ e∈refs801, Imp [] e.1 e.2 := by
  simp [refs801]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res801 : Imp [] 801 6 := imp_okE (e:=(801,6)) (E:=[]) (Q:=refs801) (Or.inl rfl) (by decide +kernel) refs801ok
def refs800 : List (Nat × Nat) := [(801, 6)]
theorem refs800ok : ∀ e∈refs800, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs800,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res801
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res800 : Imp [] 800 8 := imp_okE (e:=(800,8)) (E:=[]) (Q:=refs800) (Or.inl rfl) (by decide +kernel) refs800ok
def refs288 : List (Nat × Nat) := [(292, 8), (416, 8), (417, 8), (800, 8)]
theorem refs288ok : ∀ e∈refs288, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs288,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res292
  · exact res416
  · exact res417
  · exact res800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res288 : Imp [] 288 9 := imp_okE (e:=(288,9)) (E:=[]) (Q:=refs288) (Or.inl rfl) (by decide +kernel) refs288ok
def refs384 : List (Nat × Nat) := [(385, 9)]
theorem refs384ok : ∀ e∈refs384, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs384,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res385
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res384 : Imp [] 384 9 := imp_okE (e:=(384,9)) (E:=[]) (Q:=refs384) (Or.inl rfl) (by decide +kernel) refs384ok
def refs775 : List (Nat × Nat) := []
theorem refs775ok : ∀ e∈refs775, Imp [] e.1 e.2 := by
  simp [refs775]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res775 : Imp [] 775 5 := imp_okE (e:=(775,5)) (E:=[]) (Q:=refs775) (Or.inl rfl) (by decide +kernel) refs775ok
def refs779 : List (Nat × Nat) := []
theorem refs779ok : ∀ e∈refs779, Imp [] e.1 e.2 := by
  simp [refs779]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res779 : Imp [] 779 5 := imp_okE (e:=(779,5)) (E:=[]) (Q:=refs779) (Or.inl rfl) (by decide +kernel) refs779ok
def refs793 : List (Nat × Nat) := []
theorem refs793ok : ∀ e∈refs793, Imp [] e.1 e.2 := by
  simp [refs793]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res793 : Imp [] 793 7 := imp_okE (e:=(793,7)) (E:=[]) (Q:=refs793) (Or.inl rfl) (by decide +kernel) refs793ok
def refs809 : List (Nat × Nat) := []
theorem refs809ok : ∀ e∈refs809, Imp [] e.1 e.2 := by
  simp [refs809]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res809 : Imp [] 809 6 := imp_okE (e:=(809,6)) (E:=[]) (Q:=refs809) (Or.inl rfl) (by decide +kernel) refs809ok
def refs897 : List (Nat × Nat) := []
theorem refs897ok : ∀ e∈refs897, Imp [] e.1 e.2 := by
  simp [refs897]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res897 : Imp [] 897 6 := imp_okE (e:=(897,6)) (E:=[]) (Q:=refs897) (Or.inl rfl) (by decide +kernel) refs897ok
def refs1801 : List (Nat × Nat) := []
theorem refs1801ok : ∀ e∈refs1801, Imp [] e.1 e.2 := by
  simp [refs1801]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1801 : Imp [] 1801 7 := imp_okE (e:=(1801,7)) (E:=[]) (Q:=refs1801) (Or.inl rfl) (by decide +kernel) refs1801ok
def refs1825 : List (Nat × Nat) := []
theorem refs1825ok : ∀ e∈refs1825, Imp [] e.1 e.2 := by
  simp [refs1825]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1825 : Imp [] 1825 7 := imp_okE (e:=(1825,7)) (E:=[]) (Q:=refs1825) (Or.inl rfl) (by decide +kernel) refs1825ok
def refs2825 : List (Nat × Nat) := []
theorem refs2825ok : ∀ e∈refs2825, Imp [] e.1 e.2 := by
  simp [refs2825]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2825 : Imp [] 2825 7 := imp_okE (e:=(2825,7)) (E:=[]) (Q:=refs2825) (Or.inl rfl) (by decide +kernel) refs2825ok
def refs2833 : List (Nat × Nat) := []
theorem refs2833ok : ∀ e∈refs2833, Imp [] e.1 e.2 := by
  simp [refs2833]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2833 : Imp [] 2833 6 := imp_okE (e:=(2833,6)) (E:=[]) (Q:=refs2833) (Or.inl rfl) (by decide +kernel) refs2833ok
def refs777 : List (Nat × Nat) := [(809, 6), (793, 7), (1801, 7), (2825, 7)]
theorem refs777ok : ∀ e∈refs777, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs777,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res809
  · exact res793
  · exact res1801
  · exact res2825
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res777 : Imp [] 777 8 := imp_okE (e:=(777,8)) (E:=[]) (Q:=refs777) (Or.inl rfl) (by decide +kernel) refs777ok
def refs1793 : List (Nat × Nat) := [(1801, 7), (1825, 7)]
theorem refs1793ok : ∀ e∈refs1793, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1793,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1801
  · exact res1825
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1793 : Imp [] 1793 8 := imp_okE (e:=(1793,8)) (E:=[]) (Q:=refs1793) (Or.inl rfl) (by decide +kernel) refs1793ok
def refs2817 : List (Nat × Nat) := [(2819, 7), (2825, 7)]
theorem refs2817ok : ∀ e∈refs2817, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2817,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2819
  · exact res2825
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2817 : Imp [] 2817 8 := imp_okE (e:=(2817,8)) (E:=[]) (Q:=refs2817) (Or.inl rfl) (by decide +kernel) refs2817ok
def refs769 : List (Nat × Nat) := [(775, 5), (779, 5), (801, 6), (809, 6), (897, 6), (2833, 6), (793, 7), (1801, 7), (1825, 7), (2819, 7), (2825, 7), (771, 8), (777, 8), (1793, 8), (2817, 8)]
theorem refs769ok : ∀ e∈refs769, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs769,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res775
  · exact res779
  · exact res801
  · exact res809
  · exact res897
  · exact res2833
  · exact res793
  · exact res1801
  · exact res1825
  · exact res2819
  · exact res2825
  · exact res771
  · exact res777
  · exact res1793
  · exact res2817
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res769 : Imp [] 769 9 := imp_okE (e:=(769,9)) (E:=[]) (Q:=refs769) (Or.inl rfl) (by decide +kernel) refs769ok
def refs908 : List (Nat × Nat) := []
theorem refs908ok : ∀ e∈refs908, Imp [] e.1 e.2 := by
  simp [refs908]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res908 : Imp [] 908 7 := imp_okE (e:=(908,7)) (E:=[]) (Q:=refs908) (Or.inl rfl) (by decide +kernel) refs908ok
def refs932 : List (Nat × Nat) := []
theorem refs932ok : ∀ e∈refs932, Imp [] e.1 e.2 := by
  simp [refs932]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res932 : Imp [] 932 7 := imp_okE (e:=(932,7)) (E:=[]) (Q:=refs932) (Or.inl rfl) (by decide +kernel) refs932ok
def refs1804 : List (Nat × Nat) := []
theorem refs1804ok : ∀ e∈refs1804, Imp [] e.1 e.2 := by
  simp [refs1804]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1804 : Imp [] 1804 7 := imp_okE (e:=(1804,7)) (E:=[]) (Q:=refs1804) (Or.inl rfl) (by decide +kernel) refs1804ok
def refs1828 : List (Nat × Nat) := []
theorem refs1828ok : ∀ e∈refs1828, Imp [] e.1 e.2 := by
  simp [refs1828]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1828 : Imp [] 1828 7 := imp_okE (e:=(1828,7)) (E:=[]) (Q:=refs1828) (Or.inl rfl) (by decide +kernel) refs1828ok
def refs2828 : List (Nat × Nat) := []
theorem refs2828ok : ∀ e∈refs2828, Imp [] e.1 e.2 := by
  simp [refs2828]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2828 : Imp [] 2828 7 := imp_okE (e:=(2828,7)) (E:=[]) (Q:=refs2828) (Or.inl rfl) (by decide +kernel) refs2828ok
def refs2836 : List (Nat × Nat) := []
theorem refs2836ok : ∀ e∈refs2836, Imp [] e.1 e.2 := by
  simp [refs2836]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2836 : Imp [] 2836 7 := imp_okE (e:=(2836,7)) (E:=[]) (Q:=refs2836) (Or.inl rfl) (by decide +kernel) refs2836ok
def refs2852 : List (Nat × Nat) := []
theorem refs2852ok : ∀ e∈refs2852, Imp [] e.1 e.2 := by
  simp [refs2852]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2852 : Imp [] 2852 7 := imp_okE (e:=(2852,7)) (E:=[]) (Q:=refs2852) (Or.inl rfl) (by decide +kernel) refs2852ok
def refs774 : List (Nat × Nat) := [(775, 5)]
theorem refs774ok : ∀ e∈refs774, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs774,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res775
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res774 : Imp [] 774 8 := imp_okE (e:=(774,8)) (E:=[]) (Q:=refs774) (Or.inl rfl) (by decide +kernel) refs774ok
def refs788 : List (Nat × Nat) := [(2836, 7)]
theorem refs788ok : ∀ e∈refs788, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs788,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2836
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res788 : Imp [] 788 8 := imp_okE (e:=(788,8)) (E:=[]) (Q:=refs788) (Or.inl rfl) (by decide +kernel) refs788ok
def refs804 : List (Nat × Nat) := [(932, 7), (1828, 7)]
theorem refs804ok : ∀ e∈refs804, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs804,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res932
  · exact res1828
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res804 : Imp [] 804 8 := imp_okE (e:=(804,8)) (E:=[]) (Q:=refs804) (Or.inl rfl) (by decide +kernel) refs804ok
def refs900 : List (Nat × Nat) := [(908, 7), (932, 7)]
theorem refs900ok : ∀ e∈refs900, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs900,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res908
  · exact res932
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res900 : Imp [] 900 8 := imp_okE (e:=(900,8)) (E:=[]) (Q:=refs900) (Or.inl rfl) (by decide +kernel) refs900ok
def refs1796 : List (Nat × Nat) := [(1804, 7), (1828, 7)]
theorem refs1796ok : ∀ e∈refs1796, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1796,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1804
  · exact res1828
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1796 : Imp [] 1796 8 := imp_okE (e:=(1796,8)) (E:=[]) (Q:=refs1796) (Or.inl rfl) (by decide +kernel) refs1796ok
def refs2820 : List (Nat × Nat) := [(2828, 7), (2836, 7)]
theorem refs2820ok : ∀ e∈refs2820, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2820,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2828
  · exact res2836
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2820 : Imp [] 2820 8 := imp_okE (e:=(2820,8)) (E:=[]) (Q:=refs2820) (Or.inl rfl) (by decide +kernel) refs2820ok
def refs772 : List (Nat × Nat) := [(775, 5), (780, 7), (908, 7), (932, 7), (1804, 7), (1828, 7), (2828, 7), (2836, 7), (2852, 7), (774, 8), (788, 8), (804, 8), (900, 8), (1796, 8), (2820, 8)]
theorem refs772ok : ∀ e∈refs772, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs772,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res775
  · exact res780
  · exact res908
  · exact res932
  · exact res1804
  · exact res1828
  · exact res2828
  · exact res2836
  · exact res2852
  · exact res774
  · exact res788
  · exact res804
  · exact res900
  · exact res1796
  · exact res2820
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res772 : Imp [] 772 10 := imp_okE (e:=(772,10)) (E:=[]) (Q:=refs772) (Or.inl rfl) (by decide +kernel) refs772ok
def refs2826 : List (Nat × Nat) := []
theorem refs2826ok : ∀ e∈refs2826, Imp [] e.1 e.2 := by
  simp [refs2826]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2826 : Imp [] 2826 7 := imp_okE (e:=(2826,7)) (E:=[]) (Q:=refs2826) (Or.inl rfl) (by decide +kernel) refs2826ok
def refs778 : List (Nat × Nat) := [(779, 5), (2826, 7)]
theorem refs778ok : ∀ e∈refs778, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs778,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res779
  · exact res2826
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res778 : Imp [] 778 8 := imp_okE (e:=(778,8)) (E:=[]) (Q:=refs778) (Or.inl rfl) (by decide +kernel) refs778ok
def refs2840 : List (Nat × Nat) := []
theorem refs2840ok : ∀ e∈refs2840, Imp [] e.1 e.2 := by
  simp [refs2840]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2840 : Imp [] 2840 8 := imp_okE (e:=(2840,8)) (E:=[]) (Q:=refs2840) (Or.inl rfl) (by decide +kernel) refs2840ok
def refs792 : List (Nat × Nat) := [(793, 7), (2840, 8)]
theorem refs792ok : ∀ e∈refs792, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs792,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res793
  · exact res2840
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res792 : Imp [] 792 9 := imp_okE (e:=(792,9)) (E:=[]) (Q:=refs792) (Or.inl rfl) (by decide +kernel) refs792ok
def refs2824 : List (Nat × Nat) := [(2825, 7), (2826, 7), (2828, 7), (2840, 8)]
theorem refs2824ok : ∀ e∈refs2824, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2824,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2825
  · exact res2826
  · exact res2828
  · exact res2840
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2824 : Imp [] 2824 9 := imp_okE (e:=(2824,9)) (E:=[]) (Q:=refs2824) (Or.inl rfl) (by decide +kernel) refs2824ok
def refs776 : List (Nat × Nat) := [(777, 8), (778, 8), (792, 9), (2824, 9)]
theorem refs776ok : ∀ e∈refs776, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs776,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res777
  · exact res778
  · exact res792
  · exact res2824
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res776 : Imp [] 776 10 := imp_okE (e:=(776,10)) (E:=[]) (Q:=refs776) (Or.inl rfl) (by decide +kernel) refs776ok
def refs1289 : List (Nat × Nat) := []
theorem refs1289ok : ∀ e∈refs1289, Imp [] e.1 e.2 := by
  simp [refs1289]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1289 : Imp [] 1289 7 := imp_okE (e:=(1289,7)) (E:=[]) (Q:=refs1289) (Or.inl rfl) (by decide +kernel) refs1289ok
def refs1281 : List (Nat × Nat) := [(1289, 7), (1793, 8)]
theorem refs1281ok : ∀ e∈refs1281, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1281,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1289
  · exact res1793
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1281 : Imp [] 1281 9 := imp_okE (e:=(1281,9)) (E:=[]) (Q:=refs1281) (Or.inl rfl) (by decide +kernel) refs1281ok
def refs1292 : List (Nat × Nat) := []
theorem refs1292ok : ∀ e∈refs1292, Imp [] e.1 e.2 := by
  simp [refs1292]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1292 : Imp [] 1292 7 := imp_okE (e:=(1292,7)) (E:=[]) (Q:=refs1292) (Or.inl rfl) (by decide +kernel) refs1292ok
def refs1284 : List (Nat × Nat) := [(1292, 7), (1796, 8)]
theorem refs1284ok : ∀ e∈refs1284, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1284,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1292
  · exact res1796
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1284 : Imp [] 1284 8 := imp_okE (e:=(1284,8)) (E:=[]) (Q:=refs1284) (Or.inl rfl) (by decide +kernel) refs1284ok
def refs1800 : List (Nat × Nat) := [(1801, 7), (1804, 7)]
theorem refs1800ok : ∀ e∈refs1800, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1800,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1801
  · exact res1804
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1800 : Imp [] 1800 8 := imp_okE (e:=(1800,8)) (E:=[]) (Q:=refs1800) (Or.inl rfl) (by decide +kernel) refs1800ok
def refs3337 : List (Nat × Nat) := []
theorem refs3337ok : ∀ e∈refs3337, Imp [] e.1 e.2 := by
  simp [refs3337]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3337 : Imp [] 3337 7 := imp_okE (e:=(3337,7)) (E:=[]) (Q:=refs3337) (Or.inl rfl) (by decide +kernel) refs3337ok
def refs3336 : List (Nat × Nat) := [(3337, 7)]
theorem refs3336ok : ∀ e∈refs3336, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3336,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3337
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3336 : Imp [] 3336 7 := imp_okE (e:=(3336,7)) (E:=[]) (Q:=refs3336) (Or.inl rfl) (by decide +kernel) refs3336ok
def refs1288 : List (Nat × Nat) := [(1289, 7), (1292, 7), (3336, 7), (1800, 8)]
theorem refs1288ok : ∀ e∈refs1288, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1288,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1289
  · exact res1292
  · exact res3336
  · exact res1800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1288 : Imp [] 1288 9 := imp_okE (e:=(1288,9)) (E:=[]) (Q:=refs1288) (Or.inl rfl) (by decide +kernel) refs1288ok
def refs1792 : List (Nat × Nat) := [(1801, 7), (1793, 8), (1796, 8), (1800, 8)]
theorem refs1792ok : ∀ e∈refs1792, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1792,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1801
  · exact res1793
  · exact res1796
  · exact res1800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1792 : Imp [] 1792 9 := imp_okE (e:=(1792,9)) (E:=[]) (Q:=refs1792) (Or.inl rfl) (by decide +kernel) refs1792ok
def refs1280 : List (Nat × Nat) := [(1284, 8), (1281, 9), (1288, 9), (1792, 9)]
theorem refs1280ok : ∀ e∈refs1280, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1280,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1284
  · exact res1281
  · exact res1288
  · exact res1792
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1280 : Imp [] 1280 10 := imp_okE (e:=(1280,10)) (E:=[]) (Q:=refs1280) (Or.inl rfl) (by decide +kernel) refs1280ok
def refs2329 : List (Nat × Nat) := []
theorem refs2329ok : ∀ e∈refs2329, Imp [] e.1 e.2 := by
  simp [refs2329]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2329 : Imp [] 2329 7 := imp_okE (e:=(2329,7)) (E:=[]) (Q:=refs2329) (Or.inl rfl) (by decide +kernel) refs2329ok
def refs2313 : List (Nat × Nat) := [(2329, 7), (2825, 7)]
theorem refs2313ok : ∀ e∈refs2313, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2313,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2329
  · exact res2825
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2313 : Imp [] 2313 8 := imp_okE (e:=(2313,8)) (E:=[]) (Q:=refs2313) (Or.inl rfl) (by decide +kernel) refs2313ok
def refs2456 : List (Nat × Nat) := []
theorem refs2456ok : ∀ e∈refs2456, Imp [] e.1 e.2 := by
  simp [refs2456]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2456 : Imp [] 2456 6 := imp_okE (e:=(2456,6)) (E:=[]) (Q:=refs2456) (Or.inl rfl) (by decide +kernel) refs2456ok
def refs2440 : List (Nat × Nat) := [(2456, 6)]
theorem refs2440ok : ∀ e∈refs2440, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2440,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2456
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2440 : Imp [] 2440 7 := imp_okE (e:=(2440,7)) (E:=[]) (Q:=refs2440) (Or.inl rfl) (by decide +kernel) refs2440ok
def refs3352 : List (Nat × Nat) := []
theorem refs3352ok : ∀ e∈refs3352, Imp [] e.1 e.2 := by
  simp [refs3352]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3352 : Imp [] 3352 7 := imp_okE (e:=(3352,7)) (E:=[]) (Q:=refs3352) (Or.inl rfl) (by decide +kernel) refs3352ok
def refs2328 : List (Nat × Nat) := [(2456, 6), (2329, 7), (3352, 7), (2840, 8)]
theorem refs2328ok : ∀ e∈refs2328, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2328,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2456
  · exact res2329
  · exact res3352
  · exact res2840
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2328 : Imp [] 2328 9 := imp_okE (e:=(2328,9)) (E:=[]) (Q:=refs2328) (Or.inl rfl) (by decide +kernel) refs2328ok
def refs2312 : List (Nat × Nat) := [(2440, 7), (2313, 8), (2328, 9), (2824, 9)]
theorem refs2312ok : ∀ e∈refs2312, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2312,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2440
  · exact res2313
  · exact res2328
  · exact res2824
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2312 : Imp [] 2312 10 := imp_okE (e:=(2312,10)) (E:=[]) (Q:=refs2312) (Or.inl rfl) (by decide +kernel) refs2312ok
def refs264 : List (Nat × Nat) := [(265, 8), (268, 8), (776, 10), (2312, 10)]
theorem refs264ok : ∀ e∈refs264, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs264,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res265
  · exact res268
  · exact res776
  · exact res2312
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res264 : Imp [] 264 11 := imp_okE (e:=(264,11)) (E:=[]) (Q:=refs264) (Or.inl rfl) (by decide +kernel) refs264ok
def refs768 : List (Nat × Nat) := [(801, 6), (780, 7), (770, 8), (771, 8), (774, 8), (777, 8), (778, 8), (788, 8), (800, 8), (769, 9), (792, 9), (1792, 9), (2824, 9), (772, 10), (776, 10)]
theorem refs768ok : ∀ e∈refs768, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs768,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res801
  · exact res780
  · exact res770
  · exact res771
  · exact res774
  · exact res777
  · exact res778
  · exact res788
  · exact res800
  · exact res769
  · exact res792
  · exact res1792
  · exact res2824
  · exact res772
  · exact res776
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res768 : Imp [] 768 11 := imp_okE (e:=(768,11)) (E:=[]) (Q:=refs768) (Or.inl rfl) (by decide +kernel) refs768ok
def refs256 : List (Nat × Nat) := [(265, 8), (268, 8), (292, 8), (258, 9), (288, 9), (384, 9), (385, 9), (769, 9), (772, 10), (776, 10), (1280, 10), (2312, 10), (264, 11), (768, 11)]
theorem refs256ok : ∀ e∈refs256, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs256,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res265
  · exact res268
  · exact res292
  · exact res258
  · exact res288
  · exact res384
  · exact res385
  · exact res769
  · exact res772
  · exact res776
  · exact res1280
  · exact res2312
  · exact res264
  · exact res768
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res256 : Imp [] 256 11 := imp_okE (e:=(256,11)) (E:=[]) (Q:=refs256) (Or.inl rfl) (by decide +kernel) refs256ok
def refs532 : List (Nat × Nat) := [(788, 8)]
theorem refs532ok : ∀ e∈refs532, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs532,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res788
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res532 : Imp [] 532 9 := imp_okE (e:=(532,9)) (E:=[]) (Q:=refs532) (Or.inl rfl) (by decide +kernel) refs532ok
def refs1549 : List (Nat × Nat) := []
theorem refs1549ok : ∀ e∈refs1549, Imp [] e.1 e.2 := by
  simp [refs1549]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1549 : Imp [] 1549 7 := imp_okE (e:=(1549,7)) (E:=[]) (Q:=refs1549) (Or.inl rfl) (by decide +kernel) refs1549ok
def refs1550 : List (Nat × Nat) := []
theorem refs1550ok : ∀ e∈refs1550, Imp [] e.1 e.2 := by
  simp [refs1550]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1550 : Imp [] 1550 7 := imp_okE (e:=(1550,7)) (E:=[]) (Q:=refs1550) (Or.inl rfl) (by decide +kernel) refs1550ok
def refs1564 : List (Nat × Nat) := []
theorem refs1564ok : ∀ e∈refs1564, Imp [] e.1 e.2 := by
  simp [refs1564]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1564 : Imp [] 1564 7 := imp_okE (e:=(1564,7)) (E:=[]) (Q:=refs1564) (Or.inl rfl) (by decide +kernel) refs1564ok
def refs1580 : List (Nat × Nat) := []
theorem refs1580ok : ∀ e∈refs1580, Imp [] e.1 e.2 := by
  simp [refs1580]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1580 : Imp [] 1580 7 := imp_okE (e:=(1580,7)) (E:=[]) (Q:=refs1580) (Or.inl rfl) (by decide +kernel) refs1580ok
def refs1548 : List (Nat × Nat) := [(1549, 7), (1550, 7), (1564, 7), (1580, 7)]
theorem refs1548ok : ∀ e∈refs1548, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1548,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1549
  · exact res1550
  · exact res1564
  · exact res1580
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1548 : Imp [] 1548 9 := imp_okE (e:=(1548,9)) (E:=[]) (Q:=refs1548) (Or.inl rfl) (by decide +kernel) refs1548ok
def refs2630 : List (Nat × Nat) := []
theorem refs2630ok : ∀ e∈refs2630, Imp [] e.1 e.2 := by
  simp [refs2630]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2630 : Imp [] 2630 8 := imp_okE (e:=(2630,8)) (E:=[]) (Q:=refs2630) (Or.inl rfl) (by decide +kernel) refs2630ok
def refs2566 : List (Nat × Nat) := [(2630, 8)]
theorem refs2566ok : ∀ e∈refs2566, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2566,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2630
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2566 : Imp [] 2566 9 := imp_okE (e:=(2566,9)) (E:=[]) (Q:=refs2566) (Or.inl rfl) (by decide +kernel) refs2566ok
def refs2638 : List (Nat × Nat) := []
theorem refs2638ok : ∀ e∈refs2638, Imp [] e.1 e.2 := by
  simp [refs2638]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2638 : Imp [] 2638 6 := imp_okE (e:=(2638,6)) (E:=[]) (Q:=refs2638) (Or.inl rfl) (by decide +kernel) refs2638ok
def refs2701 : List (Nat × Nat) := []
theorem refs2701ok : ∀ e∈refs2701, Imp [] e.1 e.2 := by
  simp [refs2701]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2701 : Imp [] 2701 6 := imp_okE (e:=(2701,6)) (E:=[]) (Q:=refs2701) (Or.inl rfl) (by decide +kernel) refs2701ok
def refs2573 : List (Nat × Nat) := [(2701, 6)]
theorem refs2573ok : ∀ e∈refs2573, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2573,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2573 : Imp [] 2573 7 := imp_okE (e:=(2573,7)) (E:=[]) (Q:=refs2573) (Or.inl rfl) (by decide +kernel) refs2573ok
def refs2574 : List (Nat × Nat) := [(2638, 6)]
theorem refs2574ok : ∀ e∈refs2574, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2574,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2638
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2574 : Imp [] 2574 7 := imp_okE (e:=(2574,7)) (E:=[]) (Q:=refs2574) (Or.inl rfl) (by decide +kernel) refs2574ok
def refs2588 : List (Nat × Nat) := []
theorem refs2588ok : ∀ e∈refs2588, Imp [] e.1 e.2 := by
  simp [refs2588]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2588 : Imp [] 2588 7 := imp_okE (e:=(2588,7)) (E:=[]) (Q:=refs2588) (Or.inl rfl) (by decide +kernel) refs2588ok
def refs2636 : List (Nat × Nat) := [(2638, 6)]
theorem refs2636ok : ∀ e∈refs2636, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2636,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2638
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2636 : Imp [] 2636 7 := imp_okE (e:=(2636,7)) (E:=[]) (Q:=refs2636) (Or.inl rfl) (by decide +kernel) refs2636ok
def refs2700 : List (Nat × Nat) := [(2701, 6)]
theorem refs2700ok : ∀ e∈refs2700, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2700,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2700 : Imp [] 2700 7 := imp_okE (e:=(2700,7)) (E:=[]) (Q:=refs2700) (Or.inl rfl) (by decide +kernel) refs2700ok
def refs2572 : List (Nat × Nat) := [(2638, 6), (2701, 6), (2573, 7), (2574, 7), (2588, 7), (2636, 7), (2700, 7), (2828, 7)]
theorem refs2572ok : ∀ e∈refs2572, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2572,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2638
  · exact res2701
  · exact res2573
  · exact res2574
  · exact res2588
  · exact res2636
  · exact res2700
  · exact res2828
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2572 : Imp [] 2572 9 := imp_okE (e:=(2572,9)) (E:=[]) (Q:=refs2572) (Or.inl rfl) (by decide +kernel) refs2572ok
def refs2598 : List (Nat × Nat) := []
theorem refs2598ok : ∀ e∈refs2598, Imp [] e.1 e.2 := by
  simp [refs2598]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2598 : Imp [] 2598 7 := imp_okE (e:=(2598,7)) (E:=[]) (Q:=refs2598) (Or.inl rfl) (by decide +kernel) refs2598ok
def refs2612 : List (Nat × Nat) := []
theorem refs2612ok : ∀ e∈refs2612, Imp [] e.1 e.2 := by
  simp [refs2612]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2612 : Imp [] 2612 7 := imp_okE (e:=(2612,7)) (E:=[]) (Q:=refs2612) (Or.inl rfl) (by decide +kernel) refs2612ok
def refs2596 : List (Nat × Nat) := [(2598, 7), (2612, 7)]
theorem refs2596ok : ∀ e∈refs2596, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2596,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2598
  · exact res2612
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2596 : Imp [] 2596 9 := imp_okE (e:=(2596,9)) (E:=[]) (Q:=refs2596) (Or.inl rfl) (by decide +kernel) refs2596ok
def refs2629 : List (Nat × Nat) := []
theorem refs2629ok : ∀ e∈refs2629, Imp [] e.1 e.2 := by
  simp [refs2629]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2629 : Imp [] 2629 7 := imp_okE (e:=(2629,7)) (E:=[]) (Q:=refs2629) (Or.inl rfl) (by decide +kernel) refs2629ok
def refs2644 : List (Nat × Nat) := []
theorem refs2644ok : ∀ e∈refs2644, Imp [] e.1 e.2 := by
  simp [refs2644]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2644 : Imp [] 2644 7 := imp_okE (e:=(2644,7)) (E:=[]) (Q:=refs2644) (Or.inl rfl) (by decide +kernel) refs2644ok
def refs2628 : List (Nat × Nat) := [(2629, 7), (2636, 7), (2644, 7), (2630, 8)]
theorem refs2628ok : ∀ e∈refs2628, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2628,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2629
  · exact res2636
  · exact res2644
  · exact res2630
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2628 : Imp [] 2628 9 := imp_okE (e:=(2628,9)) (E:=[]) (Q:=refs2628) (Or.inl rfl) (by decide +kernel) refs2628ok
def refs661 : List (Nat × Nat) := []
theorem refs661ok : ∀ e∈refs661, Imp [] e.1 e.2 := by
  simp [refs661]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res661 : Imp [] 661 6 := imp_okE (e:=(661,6)) (E:=[]) (Q:=refs661) (Or.inl rfl) (by decide +kernel) refs661ok
def refs533 : List (Nat × Nat) := [(661, 6)]
theorem refs533ok : ∀ e∈refs533, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs533,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res661
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res533 : Imp [] 533 7 := imp_okE (e:=(533,7)) (E:=[]) (Q:=refs533) (Or.inl rfl) (by decide +kernel) refs533ok
def refs653 : List (Nat × Nat) := []
theorem refs653ok : ∀ e∈refs653, Imp [] e.1 e.2 := by
  simp [refs653]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res653 : Imp [] 653 7 := imp_okE (e:=(653,7)) (E:=[]) (Q:=refs653) (Or.inl rfl) (by decide +kernel) refs653ok
def refs2693 : List (Nat × Nat) := []
theorem refs2693ok : ∀ e∈refs2693, Imp [] e.1 e.2 := by
  simp [refs2693]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2693 : Imp [] 2693 7 := imp_okE (e:=(2693,7)) (E:=[]) (Q:=refs2693) (Or.inl rfl) (by decide +kernel) refs2693ok
def refs525 : List (Nat × Nat) := [(653, 7), (1549, 7)]
theorem refs525ok : ∀ e∈refs525, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs525,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res653
  · exact res1549
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res525 : Imp [] 525 8 := imp_okE (e:=(525,8)) (E:=[]) (Q:=refs525) (Or.inl rfl) (by decide +kernel) refs525ok
def refs1541 : List (Nat × Nat) := [(1549, 7)]
theorem refs1541ok : ∀ e∈refs1541, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1541,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1549
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1541 : Imp [] 1541 8 := imp_okE (e:=(1541,8)) (E:=[]) (Q:=refs1541) (Or.inl rfl) (by decide +kernel) refs1541ok
def refs2565 : List (Nat × Nat) := [(2567, 7), (2573, 7), (2629, 7), (2693, 7)]
theorem refs2565ok : ∀ e∈refs2565, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2565,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2567
  · exact res2573
  · exact res2629
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2565 : Imp [] 2565 8 := imp_okE (e:=(2565,8)) (E:=[]) (Q:=refs2565) (Or.inl rfl) (by decide +kernel) refs2565ok
def refs517 : List (Nat × Nat) := [(775, 5), (661, 6), (533, 7), (583, 7), (653, 7), (1549, 7), (2567, 7), (2573, 7), (2629, 7), (2693, 7), (519, 8), (525, 8), (581, 8), (1541, 8), (2565, 8)]
theorem refs517ok : ∀ e∈refs517, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs517,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res775
  · exact res661
  · exact res533
  · exact res583
  · exact res653
  · exact res1549
  · exact res2567
  · exact res2573
  · exact res2629
  · exact res2693
  · exact res519
  · exact res525
  · exact res581
  · exact res1541
  · exact res2565
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res517 : Imp [] 517 10 := imp_okE (e:=(517,10)) (E:=[]) (Q:=refs517) (Or.inl rfl) (by decide +kernel) refs517ok
def refs590 : List (Nat × Nat) := [(2638, 6)]
theorem refs590ok : ∀ e∈refs590, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs590,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2638
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res590 : Imp [] 590 7 := imp_okE (e:=(590,7)) (E:=[]) (Q:=refs590) (Or.inl rfl) (by decide +kernel) refs590ok
def refs526 : List (Nat × Nat) := [(590, 7)]
theorem refs526ok : ∀ e∈refs526, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs526,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res590
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res526 : Imp [] 526 8 := imp_okE (e:=(526,8)) (E:=[]) (Q:=refs526) (Or.inl rfl) (by decide +kernel) refs526ok
def refs678 : List (Nat × Nat) := []
theorem refs678ok : ∀ e∈refs678, Imp [] e.1 e.2 := by
  simp [refs678]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res678 : Imp [] 678 7 := imp_okE (e:=(678,7)) (E:=[]) (Q:=refs678) (Or.inl rfl) (by decide +kernel) refs678ok
def refs550 : List (Nat × Nat) := [(678, 7), (2598, 7)]
theorem refs550ok : ∀ e∈refs550, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs550,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res678
  · exact res2598
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res550 : Imp [] 550 8 := imp_okE (e:=(550,8)) (E:=[]) (Q:=refs550) (Or.inl rfl) (by decide +kernel) refs550ok
def refs518 : List (Nat × Nat) := [(519, 8), (526, 8), (550, 8), (2566, 9)]
theorem refs518ok : ∀ e∈refs518, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs518,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res519
  · exact res526
  · exact res550
  · exact res2566
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res518 : Imp [] 518 10 := imp_okE (e:=(518,10)) (E:=[]) (Q:=refs518) (Or.inl rfl) (by decide +kernel) refs518ok
def refs684 : List (Nat × Nat) := []
theorem refs684ok : ∀ e∈refs684, Imp [] e.1 e.2 := by
  simp [refs684]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res684 : Imp [] 684 7 := imp_okE (e:=(684,7)) (E:=[]) (Q:=refs684) (Or.inl rfl) (by decide +kernel) refs684ok
def refs692 : List (Nat × Nat) := []
theorem refs692ok : ∀ e∈refs692, Imp [] e.1 e.2 := by
  simp [refs692]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res692 : Imp [] 692 7 := imp_okE (e:=(692,7)) (E:=[]) (Q:=refs692) (Or.inl rfl) (by decide +kernel) refs692ok
def refs676 : List (Nat × Nat) := [(678, 7), (684, 7), (692, 7), (932, 7)]
theorem refs676ok : ∀ e∈refs676, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs676,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res678
  · exact res684
  · exact res692
  · exact res932
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res676 : Imp [] 676 8 := imp_okE (e:=(676,8)) (E:=[]) (Q:=refs676) (Or.inl rfl) (by decide +kernel) refs676ok
def refs1572 : List (Nat × Nat) := [(1580, 7)]
theorem refs1572ok : ∀ e∈refs1572, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1572,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1580
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1572 : Imp [] 1572 8 := imp_okE (e:=(1572,8)) (E:=[]) (Q:=refs1572) (Or.inl rfl) (by decide +kernel) refs1572ok
def refs548 : List (Nat × Nat) := [(678, 7), (684, 7), (692, 7), (550, 8), (676, 8), (804, 8), (1572, 8), (2596, 9)]
theorem refs548ok : ∀ e∈refs548, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs548,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res678
  · exact res684
  · exact res692
  · exact res550
  · exact res676
  · exact res804
  · exact res1572
  · exact res2596
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res548 : Imp [] 548 10 := imp_okE (e:=(548,10)) (E:=[]) (Q:=refs548) (Or.inl rfl) (by decide +kernel) refs548ok
def refs654 : List (Nat × Nat) := []
theorem refs654ok : ∀ e∈refs654, Imp [] e.1 e.2 := by
  simp [refs654]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res654 : Imp [] 654 6 := imp_okE (e:=(654,6)) (E:=[]) (Q:=refs654) (Or.inl rfl) (by decide +kernel) refs654ok
def refs652 : List (Nat × Nat) := [(654, 6), (653, 7), (684, 7), (908, 7)]
theorem refs652ok : ∀ e∈refs652, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs652,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res654
  · exact res653
  · exact res684
  · exact res908
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res652 : Imp [] 652 8 := imp_okE (e:=(652,8)) (E:=[]) (Q:=refs652) (Or.inl rfl) (by decide +kernel) refs652ok
def refs1668 : List (Nat × Nat) := []
theorem refs1668ok : ∀ e∈refs1668, Imp [] e.1 e.2 := by
  simp [refs1668]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1668 : Imp [] 1668 7 := imp_okE (e:=(1668,7)) (E:=[]) (Q:=refs1668) (Or.inl rfl) (by decide +kernel) refs1668ok
def refs2694 : List (Nat × Nat) := []
theorem refs2694ok : ∀ e∈refs2694, Imp [] e.1 e.2 := by
  simp [refs2694]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2694 : Imp [] 2694 8 := imp_okE (e:=(2694,8)) (E:=[]) (Q:=refs2694) (Or.inl rfl) (by decide +kernel) refs2694ok
def refs644 : List (Nat × Nat) := [(654, 6), (653, 7), (678, 7), (1668, 7), (652, 8), (676, 8), (900, 8), (2694, 8)]
theorem refs644ok : ∀ e∈refs644, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs644,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res654
  · exact res653
  · exact res678
  · exact res1668
  · exact res652
  · exact res676
  · exact res900
  · exact res2694
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res644 : Imp [] 644 10 := imp_okE (e:=(644,10)) (E:=[]) (Q:=refs644) (Or.inl rfl) (by decide +kernel) refs644ok
def refs1676 : List (Nat × Nat) := []
theorem refs1676ok : ∀ e∈refs1676, Imp [] e.1 e.2 := by
  simp [refs1676]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1676 : Imp [] 1676 6 := imp_okE (e:=(1676,6)) (E:=[]) (Q:=refs1676) (Or.inl rfl) (by decide +kernel) refs1676ok
def refs1700 : List (Nat × Nat) := []
theorem refs1700ok : ∀ e∈refs1700, Imp [] e.1 e.2 := by
  simp [refs1700]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1700 : Imp [] 1700 7 := imp_okE (e:=(1700,7)) (E:=[]) (Q:=refs1700) (Or.inl rfl) (by decide +kernel) refs1700ok
def refs3590 : List (Nat × Nat) := []
theorem refs3590ok : ∀ e∈refs3590, Imp [] e.1 e.2 := by
  simp [refs3590]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3590 : Imp [] 3590 7 := imp_okE (e:=(3590,7)) (E:=[]) (Q:=refs3590) (Or.inl rfl) (by decide +kernel) refs3590ok
def refs3620 : List (Nat × Nat) := []
theorem refs3620ok : ∀ e∈refs3620, Imp [] e.1 e.2 := by
  simp [refs3620]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3620 : Imp [] 3620 6 := imp_okE (e:=(3620,6)) (E:=[]) (Q:=refs3620) (Or.inl rfl) (by decide +kernel) refs3620ok
def refs1556 : List (Nat × Nat) := [(1564, 7)]
theorem refs1556ok : ∀ e∈refs1556, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1556,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1564
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1556 : Imp [] 1556 8 := imp_okE (e:=(1556,8)) (E:=[]) (Q:=refs1556) (Or.inl rfl) (by decide +kernel) refs1556ok
def refs1540 : List (Nat × Nat) := [(1676, 6), (3620, 6), (1549, 7), (1550, 7), (1564, 7), (1580, 7), (1668, 7), (1700, 7), (1804, 7), (1828, 7), (3590, 7), (1541, 8), (1556, 8), (1572, 8), (1796, 8), (1548, 9)]
theorem refs1540ok : ∀ e∈refs1540, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1540,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1676
  · exact res3620
  · exact res1549
  · exact res1550
  · exact res1564
  · exact res1580
  · exact res1668
  · exact res1700
  · exact res1804
  · exact res1828
  · exact res3590
  · exact res1541
  · exact res1556
  · exact res1572
  · exact res1796
  · exact res1548
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1540 : Imp [] 1540 10 := imp_okE (e:=(1540,10)) (E:=[]) (Q:=refs1540) (Or.inl rfl) (by decide +kernel) refs1540ok
def refs2564 : List (Nat × Nat) := [(2566, 9), (2572, 9), (2596, 9), (2628, 9)]
theorem refs2564ok : ∀ e∈refs2564, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2564,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2566
  · exact res2572
  · exact res2596
  · exact res2628
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2564 : Imp [] 2564 10 := imp_okE (e:=(2564,10)) (E:=[]) (Q:=refs2564) (Or.inl rfl) (by decide +kernel) refs2564ok
def refs516 : List (Nat × Nat) := [(519, 8), (532, 9), (1548, 9), (2566, 9), (2572, 9), (2596, 9), (2628, 9), (517, 10), (518, 10), (548, 10), (644, 10), (772, 10), (1540, 10), (2564, 10)]
theorem refs516ok : ∀ e∈refs516, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs516,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res519
  · exact res532
  · exact res1548
  · exact res2566
  · exact res2572
  · exact res2596
  · exact res2628
  · exact res517
  · exact res518
  · exact res548
  · exact res644
  · exact res772
  · exact res1540
  · exact res2564
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p0 : okS refs516 516 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p1 : okS refs516 516 11 (1,0x1fffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p2 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x3f 60) 0xfffe00000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p3 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0xc0 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p4 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x1ff00 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p5 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x1ffe0000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p6 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x3fe0000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p7 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x1c000000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p8 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft 0x7fffe0000000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p9 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0x800000000000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p10 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffe000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516_p11 : okS refs516 516 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffc00000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516 : Imp [] 516 12 := by
  apply imp_run [(0,FF,1),(1,0x1fffffffffff,1),(1,(Nat.lor (Nat.shiftLeft 0x3f 60) 0xfffe00000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xc0 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1ff00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1ffe0000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3fe0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1c000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffe0000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0x800000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffe000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffc00000000) 60) 0x0) 60) 0x0),0)] refs516ok (by decide +kernel)
  change ([(0,FF,1),(1,0x1fffffffffff,1),(1,(Nat.lor (Nat.shiftLeft 0x3f 60) 0xfffe00000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xc0 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1ff00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1ffe0000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3fe0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1c000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffe0000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0x800000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffe000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffc00000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs516 516 11) = true
  simp only [List.all_cons,List.all_nil,res516_p0,res516_p1,res516_p2,res516_p3,res516_p4,res516_p5,res516_p6,res516_p7,res516_p8,res516_p9,res516_p10,res516_p11] <;> rfl
def refs2119 : List (Nat × Nat) := []
theorem refs2119ok : ∀ e∈refs2119, Imp [] e.1 e.2 := by
  simp [refs2119]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2119 : Imp [] 2119 7 := imp_okE (e:=(2119,7)) (E:=[]) (Q:=refs2119) (Or.inl rfl) (by decide +kernel) refs2119ok
def refs2117 : List (Nat × Nat) := [(2119, 7)]
theorem refs2117ok : ∀ e∈refs2117, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2117,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2119
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2117 : Imp [] 2117 8 := imp_okE (e:=(2117,8)) (E:=[]) (Q:=refs2117) (Or.inl rfl) (by decide +kernel) refs2117ok
def refs2053 : List (Nat × Nat) := [(2117, 8)]
theorem refs2053ok : ∀ e∈refs2053, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2053,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2117
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2053 : Imp [] 2053 9 := imp_okE (e:=(2053,9)) (E:=[]) (Q:=refs2053) (Or.inl rfl) (by decide +kernel) refs2053ok
def refs2324 : List (Nat × Nat) := [(2836, 7)]
theorem refs2324ok : ∀ e∈refs2324, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2324,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2836
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2324 : Imp [] 2324 8 := imp_okE (e:=(2324,8)) (E:=[]) (Q:=refs2324) (Or.inl rfl) (by decide +kernel) refs2324ok
def refs2068 : List (Nat × Nat) := [(2324, 8)]
theorem refs2068ok : ∀ e∈refs2068, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2068,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2324
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2068 : Imp [] 2068 9 := imp_okE (e:=(2068,9)) (E:=[]) (Q:=refs2068) (Or.inl rfl) (by decide +kernel) refs2068ok
def refs2118 : List (Nat × Nat) := [(2119, 7), (2630, 8)]
theorem refs2118ok : ∀ e∈refs2118, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2118,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2119
  · exact res2630
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2118 : Imp [] 2118 9 := imp_okE (e:=(2118,9)) (E:=[]) (Q:=refs2118) (Or.inl rfl) (by decide +kernel) refs2118ok
def refs2182 : List (Nat × Nat) := [(2694, 8)]
theorem refs2182ok : ∀ e∈refs2182, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2182,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2694
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2182 : Imp [] 2182 9 := imp_okE (e:=(2182,9)) (E:=[]) (Q:=refs2182) (Or.inl rfl) (by decide +kernel) refs2182ok
def refs2214 : List (Nat × Nat) := []
theorem refs2214ok : ∀ e∈refs2214, Imp [] e.1 e.2 := by
  simp [refs2214]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2214 : Imp [] 2214 7 := imp_okE (e:=(2214,7)) (E:=[]) (Q:=refs2214) (Or.inl rfl) (by decide +kernel) refs2214ok
def refs2228 : List (Nat × Nat) := []
theorem refs2228ok : ∀ e∈refs2228, Imp [] e.1 e.2 := by
  simp [refs2228]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2228 : Imp [] 2228 7 := imp_okE (e:=(2228,7)) (E:=[]) (Q:=refs2228) (Or.inl rfl) (by decide +kernel) refs2228ok
def refs2212 : List (Nat × Nat) := [(2214, 7), (2228, 7)]
theorem refs2212ok : ∀ e∈refs2212, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2212,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2214
  · exact res2228
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2212 : Imp [] 2212 9 := imp_okE (e:=(2212,9)) (E:=[]) (Q:=refs2212) (Or.inl rfl) (by decide +kernel) refs2212ok
def refs2308 : List (Nat × Nat) := [(2324, 8), (2820, 8)]
theorem refs2308ok : ∀ e∈refs2308, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2308,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2324
  · exact res2820
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2308 : Imp [] 2308 9 := imp_okE (e:=(2308,9)) (E:=[]) (Q:=refs2308) (Or.inl rfl) (by decide +kernel) refs2308ok
def refs3085 : List (Nat × Nat) := []
theorem refs3085ok : ∀ e∈refs3085, Imp [] e.1 e.2 := by
  simp [refs3085]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3085 : Imp [] 3085 7 := imp_okE (e:=(3085,7)) (E:=[]) (Q:=refs3085) (Or.inl rfl) (by decide +kernel) refs3085ok
def refs3086 : List (Nat × Nat) := []
theorem refs3086ok : ∀ e∈refs3086, Imp [] e.1 e.2 := by
  simp [refs3086]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3086 : Imp [] 3086 7 := imp_okE (e:=(3086,7)) (E:=[]) (Q:=refs3086) (Or.inl rfl) (by decide +kernel) refs3086ok
def refs3100 : List (Nat × Nat) := []
theorem refs3100ok : ∀ e∈refs3100, Imp [] e.1 e.2 := by
  simp [refs3100]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3100 : Imp [] 3100 7 := imp_okE (e:=(3100,7)) (E:=[]) (Q:=refs3100) (Or.inl rfl) (by decide +kernel) refs3100ok
def refs3148 : List (Nat × Nat) := []
theorem refs3148ok : ∀ e∈refs3148, Imp [] e.1 e.2 := by
  simp [refs3148]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3148 : Imp [] 3148 7 := imp_okE (e:=(3148,7)) (E:=[]) (Q:=refs3148) (Or.inl rfl) (by decide +kernel) refs3148ok
def refs3084 : List (Nat × Nat) := [(3085, 7), (3086, 7), (3100, 7), (3148, 7)]
theorem refs3084ok : ∀ e∈refs3084, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3084,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res3085
  · exact res3086
  · exact res3100
  · exact res3148
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3084 : Imp [] 3084 9 := imp_okE (e:=(3084,9)) (E:=[]) (Q:=refs3084) (Or.inl rfl) (by decide +kernel) refs3084ok
def refs2054 : List (Nat × Nat) := [(2118, 9), (2182, 9)]
theorem refs2054ok : ∀ e∈refs2054, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2054,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2118
  · exact res2182
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2054 : Imp [] 2054 10 := imp_okE (e:=(2054,10)) (E:=[]) (Q:=refs2054) (Or.inl rfl) (by decide +kernel) refs2054ok
def refs2245 : List (Nat × Nat) := []
theorem refs2245ok : ∀ e∈refs2245, Imp [] e.1 e.2 := by
  simp [refs2245]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2245 : Imp [] 2245 7 := imp_okE (e:=(2245,7)) (E:=[]) (Q:=refs2245) (Or.inl rfl) (by decide +kernel) refs2245ok
def refs2246 : List (Nat × Nat) := []
theorem refs2246ok : ∀ e∈refs2246, Imp [] e.1 e.2 := by
  simp [refs2246]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2246 : Imp [] 2246 7 := imp_okE (e:=(2246,7)) (E:=[]) (Q:=refs2246) (Or.inl rfl) (by decide +kernel) refs2246ok
def refs2244 : List (Nat × Nat) := [(2245, 7), (2246, 7)]
theorem refs2244ok : ∀ e∈refs2244, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2244,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2245
  · exact res2246
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2244 : Imp [] 2244 8 := imp_okE (e:=(2244,8)) (E:=[]) (Q:=refs2244) (Or.inl rfl) (by decide +kernel) refs2244ok
def refs2116 : List (Nat × Nat) := [(2117, 8), (2244, 8), (2118, 9), (2628, 9)]
theorem refs2116ok : ∀ e∈refs2116, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2116,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2117
  · exact res2244
  · exact res2118
  · exact res2628
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2116 : Imp [] 2116 10 := imp_okE (e:=(2116,10)) (E:=[]) (Q:=refs2116) (Or.inl rfl) (by decide +kernel) refs2116ok
def refs3077 : List (Nat × Nat) := [(3085, 7)]
theorem refs3077ok : ∀ e∈refs3077, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3077,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3085
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3077 : Imp [] 3077 8 := imp_okE (e:=(3077,8)) (E:=[]) (Q:=refs3077) (Or.inl rfl) (by decide +kernel) refs3077ok
def refs3078 : List (Nat × Nat) := [(3086, 7)]
theorem refs3078ok : ∀ e∈refs3078, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3078,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3086
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3078 : Imp [] 3078 8 := imp_okE (e:=(3078,8)) (E:=[]) (Q:=refs3078) (Or.inl rfl) (by decide +kernel) refs3078ok
def refs3092 : List (Nat × Nat) := [(3100, 7)]
theorem refs3092ok : ∀ e∈refs3092, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3092,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3100
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3092 : Imp [] 3092 8 := imp_okE (e:=(3092,8)) (E:=[]) (Q:=refs3092) (Or.inl rfl) (by decide +kernel) refs3092ok
def refs3142 : List (Nat × Nat) := []
theorem refs3142ok : ∀ e∈refs3142, Imp [] e.1 e.2 := by
  simp [refs3142]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3142 : Imp [] 3142 6 := imp_okE (e:=(3142,6)) (E:=[]) (Q:=refs3142) (Or.inl rfl) (by decide +kernel) refs3142ok
def refs3140 : List (Nat × Nat) := [(3142, 6), (3148, 7)]
theorem refs3140ok : ∀ e∈refs3140, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3140,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3142
  · exact res3148
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3140 : Imp [] 3140 8 := imp_okE (e:=(3140,8)) (E:=[]) (Q:=refs3140) (Or.inl rfl) (by decide +kernel) refs3140ok
def refs3204 : List (Nat × Nat) := []
theorem refs3204ok : ∀ e∈refs3204, Imp [] e.1 e.2 := by
  simp [refs3204]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3204 : Imp [] 3204 7 := imp_okE (e:=(3204,7)) (E:=[]) (Q:=refs3204) (Or.inl rfl) (by decide +kernel) refs3204ok
def refs3076 : List (Nat × Nat) := [(3085, 7), (3086, 7), (3204, 7), (3077, 8), (3078, 8), (3092, 8), (3140, 8), (3084, 9)]
theorem refs3076ok : ∀ e∈refs3076, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3076,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3085
  · exact res3086
  · exact res3204
  · exact res3077
  · exact res3078
  · exact res3092
  · exact res3140
  · exact res3084
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3076 : Imp [] 3076 10 := imp_okE (e:=(3076,10)) (E:=[]) (Q:=refs3076) (Or.inl rfl) (by decide +kernel) refs3076ok
def refs2052 : List (Nat × Nat) := [(2053, 9), (2068, 9), (2118, 9), (2182, 9), (2212, 9), (2308, 9), (2566, 9), (2572, 9), (2596, 9), (2628, 9), (3084, 9), (2054, 10), (2116, 10), (2564, 10), (3076, 10)]
theorem refs2052ok : ∀ e∈refs2052, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2052,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2053
  · exact res2068
  · exact res2118
  · exact res2182
  · exact res2212
  · exact res2308
  · exact res2566
  · exact res2572
  · exact res2596
  · exact res2628
  · exact res3084
  · exact res2054
  · exact res2116
  · exact res2564
  · exact res3076
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p0 : okS refs2052 2052 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p1 : okS refs2052 2052 11 (1,0x7ffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p2 : okS refs2052 2052 11 (1,0xf80000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p3 : okS refs2052 2052 11 (1,0x1000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p4 : okS refs2052 2052 11 (1,0xfe000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p5 : okS refs2052 2052 11 (1,0x100000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p6 : okS refs2052 2052 11 (1,0x3ffe00000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p7 : okS refs2052 2052 11 (1,0x400000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p8 : okS refs2052 2052 11 (1,0x800000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p9 : okS refs2052 2052 11 (1,0x7ff000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p10 : okS refs2052 2052 11 (1,0x800000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p11 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft 0xff 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p12 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft 0x100 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p13 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft 0x7fffe00 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p14 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft 0x8000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p15 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft 0x7fffffff0000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p16 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0x800000000000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p17 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p18 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff8 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p19 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p20 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffc00000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p21 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p22 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff00000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p23 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052_p24 : okS refs2052 2052 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2052 : Imp [] 2052 12 := by
  apply imp_run [(0,FF,1),(1,0x7ffff,1),(1,0xf80000,0),(1,0x1000000,0),(1,0xfe000000,0),(1,0x100000000,0),(1,0x3ffe00000000,0),(1,0x400000000000,0),(1,0x800000000000,0),(1,0x7ff000000000000,0),(1,0x800000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0xff 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x100 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffe00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x8000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffffff0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0x800000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff8 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffc00000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0)] refs2052ok (by decide +kernel)
  change ([(0,FF,1),(1,0x7ffff,1),(1,0xf80000,0),(1,0x1000000,0),(1,0xfe000000,0),(1,0x100000000,0),(1,0x3ffe00000000,0),(1,0x400000000000,0),(1,0x800000000000,0),(1,0x7ff000000000000,0),(1,0x800000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0xff 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x100 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffe00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x8000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffffff0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0x800000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff8 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffc00000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs2052 2052 11) = true
  simp only [List.all_cons,List.all_nil,res2052_p0,res2052_p1,res2052_p2,res2052_p3,res2052_p4,res2052_p5,res2052_p6,res2052_p7,res2052_p8,res2052_p9,res2052_p10,res2052_p11,res2052_p12,res2052_p13,res2052_p14,res2052_p15,res2052_p16,res2052_p17,res2052_p18,res2052_p19,res2052_p20,res2052_p21,res2052_p22,res2052_p23,res2052_p24] <;> rfl
def refs4 : List (Nat × Nat) := [(516, 12), (2052, 12)]
theorem refs4ok : ∀ e∈refs4, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res516
  · exact res2052
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res4 : Imp [] 4 13 := imp_okE (e:=(4,13)) (E:=[]) (Q:=refs4) (Or.inl rfl) (by decide +kernel) refs4ok
def refs618 : List (Nat × Nat) := []
theorem refs618ok : ∀ e∈refs618, Imp [] e.1 e.2 := by
  simp [refs618]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res618 : Imp [] 618 7 := imp_okE (e:=(618,7)) (E:=[]) (Q:=refs618) (Or.inl rfl) (by decide +kernel) refs618ok
def refs554 : List (Nat × Nat) := [(618, 7)]
theorem refs554ok : ∀ e∈refs554, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs554,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res618
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res554 : Imp [] 554 8 := imp_okE (e:=(554,8)) (E:=[]) (Q:=refs554) (Or.inl rfl) (by decide +kernel) refs554ok
def refs586 : List (Nat × Nat) := [(587, 7), (590, 7)]
theorem refs586ok : ∀ e∈refs586, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs586,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res587
  · exact res590
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res586 : Imp [] 586 8 := imp_okE (e:=(586,8)) (E:=[]) (Q:=refs586) (Or.inl rfl) (by decide +kernel) refs586ok
def refs2698 : List (Nat × Nat) := []
theorem refs2698ok : ∀ e∈refs2698, Imp [] e.1 e.2 := by
  simp [refs2698]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2698 : Imp [] 2698 7 := imp_okE (e:=(2698,7)) (E:=[]) (Q:=refs2698) (Or.inl rfl) (by decide +kernel) refs2698ok
def refs650 : List (Nat × Nat) := [(654, 6), (2698, 7)]
theorem refs650ok : ∀ e∈refs650, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs650,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res654
  · exact res2698
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res650 : Imp [] 650 8 := imp_okE (e:=(650,8)) (E:=[]) (Q:=refs650) (Or.inl rfl) (by decide +kernel) refs650ok
def refs2635 : List (Nat × Nat) := []
theorem refs2635ok : ∀ e∈refs2635, Imp [] e.1 e.2 := by
  simp [refs2635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2635 : Imp [] 2635 6 := imp_okE (e:=(2635,6)) (E:=[]) (Q:=refs2635) (Or.inl rfl) (by decide +kernel) refs2635ok
def refs2586 : List (Nat × Nat) := []
theorem refs2586ok : ∀ e∈refs2586, Imp [] e.1 e.2 := by
  simp [refs2586]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2586 : Imp [] 2586 7 := imp_okE (e:=(2586,7)) (E:=[]) (Q:=refs2586) (Or.inl rfl) (by decide +kernel) refs2586ok
def refs2602 : List (Nat × Nat) := []
theorem refs2602ok : ∀ e∈refs2602, Imp [] e.1 e.2 := by
  simp [refs2602]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2602 : Imp [] 2602 7 := imp_okE (e:=(2602,7)) (E:=[]) (Q:=refs2602) (Or.inl rfl) (by decide +kernel) refs2602ok
def refs2634 : List (Nat × Nat) := [(2635, 6), (2638, 6)]
theorem refs2634ok : ∀ e∈refs2634, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2634,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2635
  · exact res2638
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2634 : Imp [] 2634 7 := imp_okE (e:=(2634,7)) (E:=[]) (Q:=refs2634) (Or.inl rfl) (by decide +kernel) refs2634ok
def refs2570 : List (Nat × Nat) := [(2635, 6), (2638, 6), (2574, 7), (2586, 7), (2602, 7), (2634, 7), (2698, 7), (2826, 7)]
theorem refs2570ok : ∀ e∈refs2570, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2570,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2635
  · exact res2638
  · exact res2574
  · exact res2586
  · exact res2602
  · exact res2634
  · exact res2698
  · exact res2826
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2570 : Imp [] 2570 9 := imp_okE (e:=(2570,9)) (E:=[]) (Q:=refs2570) (Or.inl rfl) (by decide +kernel) refs2570ok
def refs522 : List (Nat × Nat) := [(587, 7), (590, 7), (526, 8), (554, 8), (586, 8), (650, 8), (778, 8), (2570, 9)]
theorem refs522ok : ∀ e∈refs522, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs522,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res587
  · exact res590
  · exact res526
  · exact res554
  · exact res586
  · exact res650
  · exact res778
  · exact res2570
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res522 : Imp [] 522 10 := imp_okE (e:=(522,10)) (E:=[]) (Q:=refs522) (Or.inl rfl) (by decide +kernel) refs522ok
def refs577 : List (Nat × Nat) := [(579, 8), (581, 8)]
theorem refs577ok : ∀ e∈refs577, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs577,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res579
  · exact res581
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res577 : Imp [] 577 9 := imp_okE (e:=(577,9)) (E:=[]) (Q:=refs577) (Or.inl rfl) (by decide +kernel) refs577ok
def refs576 : List (Nat × Nat) := [(577, 9)]
theorem refs576ok : ∀ e∈refs576, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs576,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res576 : Imp [] 576 10 := imp_okE (e:=(576,10)) (E:=[]) (Q:=refs576) (Or.inl rfl) (by decide +kernel) refs576ok
def refs659 : List (Nat × Nat) := []
theorem refs659ok : ∀ e∈refs659, Imp [] e.1 e.2 := by
  simp [refs659]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res659 : Imp [] 659 5 := imp_okE (e:=(659,5)) (E:=[]) (Q:=refs659) (Or.inl rfl) (by decide +kernel) refs659ok
def refs1561 : List (Nat × Nat) := []
theorem refs1561ok : ∀ e∈refs1561, Imp [] e.1 e.2 := by
  simp [refs1561]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1561 : Imp [] 1561 7 := imp_okE (e:=(1561,7)) (E:=[]) (Q:=refs1561) (Or.inl rfl) (by decide +kernel) refs1561ok
def refs2585 : List (Nat × Nat) := []
theorem refs2585ok : ∀ e∈refs2585, Imp [] e.1 e.2 := by
  simp [refs2585]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2585 : Imp [] 2585 7 := imp_okE (e:=(2585,7)) (E:=[]) (Q:=refs2585) (Or.inl rfl) (by decide +kernel) refs2585ok
def refs2641 : List (Nat × Nat) := []
theorem refs2641ok : ∀ e∈refs2641, Imp [] e.1 e.2 := by
  simp [refs2641]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2641 : Imp [] 2641 7 := imp_okE (e:=(2641,7)) (E:=[]) (Q:=refs2641) (Or.inl rfl) (by decide +kernel) refs2641ok
def refs537 : List (Nat × Nat) := [(793, 7)]
theorem refs537ok : ∀ e∈refs537, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs537,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res793
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res537 : Imp [] 537 7 := imp_okE (e:=(537,7)) (E:=[]) (Q:=refs537) (Or.inl rfl) (by decide +kernel) refs537ok
def refs593 : List (Nat × Nat) := [(595, 7), (2641, 7)]
theorem refs593ok : ∀ e∈refs593, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs593,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res595
  · exact res2641
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res593 : Imp [] 593 7 := imp_okE (e:=(593,7)) (E:=[]) (Q:=refs593) (Or.inl rfl) (by decide +kernel) refs593ok
def refs1553 : List (Nat × Nat) := [(1561, 7)]
theorem refs1553ok : ∀ e∈refs1553, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1553,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1561
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1553 : Imp [] 1553 7 := imp_okE (e:=(1553,7)) (E:=[]) (Q:=refs1553) (Or.inl rfl) (by decide +kernel) refs1553ok
def refs2577 : List (Nat × Nat) := [(2833, 6), (2579, 7), (2585, 7), (2641, 7)]
theorem refs2577ok : ∀ e∈refs2577, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2577,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2833
  · exact res2579
  · exact res2585
  · exact res2641
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2577 : Imp [] 2577 8 := imp_okE (e:=(2577,8)) (E:=[]) (Q:=refs2577) (Or.inl rfl) (by decide +kernel) refs2577ok
def refs529 : List (Nat × Nat) := [(659, 5), (661, 6), (2833, 6), (533, 7), (537, 7), (593, 7), (595, 7), (793, 7), (1553, 7), (1561, 7), (2579, 7), (2585, 7), (2641, 7), (531, 8), (2577, 8)]
theorem refs529ok : ∀ e∈refs529, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs529,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res659
  · exact res661
  · exact res2833
  · exact res533
  · exact res537
  · exact res593
  · exact res595
  · exact res793
  · exact res1553
  · exact res1561
  · exact res2579
  · exact res2585
  · exact res2641
  · exact res531
  · exact res2577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res529 : Imp [] 529 9 := imp_okE (e:=(529,9)) (E:=[]) (Q:=refs529) (Or.inl rfl) (by decide +kernel) refs529ok
def refs2584 : List (Nat × Nat) := [(2585, 7), (2586, 7), (2588, 7), (2840, 8)]
theorem refs2584ok : ∀ e∈refs2584, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2584,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2585
  · exact res2586
  · exact res2588
  · exact res2840
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2584 : Imp [] 2584 9 := imp_okE (e:=(2584,9)) (E:=[]) (Q:=refs2584) (Or.inl rfl) (by decide +kernel) refs2584ok
def refs536 : List (Nat × Nat) := [(792, 9), (2584, 9)]
theorem refs536ok : ∀ e∈refs536, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs536,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res792
  · exact res2584
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res536 : Imp [] 536 10 := imp_okE (e:=(536,10)) (E:=[]) (Q:=refs536) (Or.inl rfl) (by decide +kernel) refs536ok
def refs528 : List (Nat × Nat) := [(529, 9), (536, 10)]
theorem refs528ok : ∀ e∈refs528, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs528,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res529
  · exact res536
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res528 : Imp [] 528 11 := imp_okE (e:=(528,11)) (E:=[]) (Q:=refs528) (Or.inl rfl) (by decide +kernel) refs528ok
def refs681 : List (Nat × Nat) := []
theorem refs681ok : ∀ e∈refs681, Imp [] e.1 e.2 := by
  simp [refs681]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res681 : Imp [] 681 7 := imp_okE (e:=(681,7)) (E:=[]) (Q:=refs681) (Or.inl rfl) (by decide +kernel) refs681ok
def refs553 : List (Nat × Nat) := [(809, 6), (681, 7)]
theorem refs553ok : ∀ e∈refs553, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs553,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res809
  · exact res681
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res553 : Imp [] 553 7 := imp_okE (e:=(553,7)) (E:=[]) (Q:=refs553) (Or.inl rfl) (by decide +kernel) refs553ok
def refs673 : List (Nat × Nat) := [(681, 7)]
theorem refs673ok : ∀ e∈refs673, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs673,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res681
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res673 : Imp [] 673 8 := imp_okE (e:=(673,8)) (E:=[]) (Q:=refs673) (Or.inl rfl) (by decide +kernel) refs673ok
def refs545 : List (Nat × Nat) := [(553, 7), (673, 8)]
theorem refs545ok : ∀ e∈refs545, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs545,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res553
  · exact res673
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res545 : Imp [] 545 8 := imp_okE (e:=(545,8)) (E:=[]) (Q:=refs545) (Or.inl rfl) (by decide +kernel) refs545ok
def refs2722 : List (Nat × Nat) := []
theorem refs2722ok : ∀ e∈refs2722, Imp [] e.1 e.2 := by
  simp [refs2722]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2722 : Imp [] 2722 7 := imp_okE (e:=(2722,7)) (E:=[]) (Q:=refs2722) (Or.inl rfl) (by decide +kernel) refs2722ok
def refs674 : List (Nat × Nat) := [(678, 7), (2722, 7)]
theorem refs674ok : ∀ e∈refs674, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs674,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res678
  · exact res2722
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res674 : Imp [] 674 7 := imp_okE (e:=(674,7)) (E:=[]) (Q:=refs674) (Or.inl rfl) (by decide +kernel) refs674ok
def refs688 : List (Nat × Nat) := [(692, 7)]
theorem refs688ok : ∀ e∈refs688, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs688,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res692
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res688 : Imp [] 688 8 := imp_okE (e:=(688,8)) (E:=[]) (Q:=refs688) (Or.inl rfl) (by decide +kernel) refs688ok
def refs2720 : List (Nat × Nat) := [(2722, 7)]
theorem refs2720ok : ∀ e∈refs2720, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2720,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2722
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2720 : Imp [] 2720 8 := imp_okE (e:=(2720,8)) (E:=[]) (Q:=refs2720) (Or.inl rfl) (by decide +kernel) refs2720ok
def refs744 : List (Nat × Nat) := []
theorem refs744ok : ∀ e∈refs744, Imp [] e.1 e.2 := by
  simp [refs744]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res744 : Imp [] 744 6 := imp_okE (e:=(744,6)) (E:=[]) (Q:=refs744) (Or.inl rfl) (by decide +kernel) refs744ok
def refs696 : List (Nat × Nat) := []
theorem refs696ok : ∀ e∈refs696, Imp [] e.1 e.2 := by
  simp [refs696]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res696 : Imp [] 696 7 := imp_okE (e:=(696,7)) (E:=[]) (Q:=refs696) (Or.inl rfl) (by decide +kernel) refs696ok
def refs680 : List (Nat × Nat) := [(744, 6), (681, 7), (684, 7), (696, 7)]
theorem refs680ok : ∀ e∈refs680, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs680,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res744
  · exact res681
  · exact res684
  · exact res696
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res680 : Imp [] 680 9 := imp_okE (e:=(680,9)) (E:=[]) (Q:=refs680) (Or.inl rfl) (by decide +kernel) refs680ok
def refs672 : List (Nat × Nat) := [(674, 7), (678, 7), (681, 7), (673, 8), (676, 8), (688, 8), (2720, 8), (680, 9)]
theorem refs672ok : ∀ e∈refs672, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs672,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res674
  · exact res678
  · exact res681
  · exact res673
  · exact res676
  · exact res688
  · exact res2720
  · exact res680
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res672 : Imp [] 672 10 := imp_okE (e:=(672,10)) (E:=[]) (Q:=refs672) (Or.inl rfl) (by decide +kernel) refs672ok
def refs3617 : List (Nat × Nat) := []
theorem refs3617ok : ∀ e∈refs3617, Imp [] e.1 e.2 := by
  simp [refs3617]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3617 : Imp [] 3617 7 := imp_okE (e:=(3617,7)) (E:=[]) (Q:=refs3617) (Or.inl rfl) (by decide +kernel) refs3617ok
def refs2593 : List (Nat × Nat) := [(3617, 7)]
theorem refs2593ok : ∀ e∈refs2593, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2593,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3617
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2593 : Imp [] 2593 8 := imp_okE (e:=(2593,8)) (E:=[]) (Q:=refs2593) (Or.inl rfl) (by decide +kernel) refs2593ok
def refs2594 : List (Nat × Nat) := [(2598, 7), (2602, 7)]
theorem refs2594ok : ∀ e∈refs2594, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2594,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2598
  · exact res2602
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2594 : Imp [] 2594 8 := imp_okE (e:=(2594,8)) (E:=[]) (Q:=refs2594) (Or.inl rfl) (by decide +kernel) refs2594ok
def refs2600 : List (Nat × Nat) := [(2602, 7)]
theorem refs2600ok : ∀ e∈refs2600, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2600,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2602
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2600 : Imp [] 2600 8 := imp_okE (e:=(2600,8)) (E:=[]) (Q:=refs2600) (Or.inl rfl) (by decide +kernel) refs2600ok
def refs2608 : List (Nat × Nat) := [(2612, 7)]
theorem refs2608ok : ∀ e∈refs2608, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2608,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2612
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2608 : Imp [] 2608 8 := imp_okE (e:=(2608,8)) (E:=[]) (Q:=refs2608) (Or.inl rfl) (by decide +kernel) refs2608ok
def refs2656 : List (Nat × Nat) := []
theorem refs2656ok : ∀ e∈refs2656, Imp [] e.1 e.2 := by
  simp [refs2656]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2656 : Imp [] 2656 7 := imp_okE (e:=(2656,7)) (E:=[]) (Q:=refs2656) (Or.inl rfl) (by decide +kernel) refs2656ok
def refs2848 : List (Nat × Nat) := [(2852, 7)]
theorem refs2848ok : ∀ e∈refs2848, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2848,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2852
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2848 : Imp [] 2848 8 := imp_okE (e:=(2848,8)) (E:=[]) (Q:=refs2848) (Or.inl rfl) (by decide +kernel) refs2848ok
def refs2592 : List (Nat × Nat) := [(2656, 7), (2593, 8), (2594, 8), (2600, 8), (2608, 8), (2720, 8), (2848, 8), (2596, 9)]
theorem refs2592ok : ∀ e∈refs2592, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2592,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2656
  · exact res2593
  · exact res2594
  · exact res2600
  · exact res2608
  · exact res2720
  · exact res2848
  · exact res2596
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2592 : Imp [] 2592 10 := imp_okE (e:=(2592,10)) (E:=[]) (Q:=refs2592) (Or.inl rfl) (by decide +kernel) refs2592ok
def refs544 : List (Nat × Nat) := [(545, 8), (548, 10), (672, 10), (2592, 10)]
theorem refs544ok : ∀ e∈refs544, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs544,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res545
  · exact res548
  · exact res672
  · exact res2592
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544 : Imp [] 544 11 := imp_okE (e:=(544,11)) (E:=[]) (Q:=refs544) (Or.inl rfl) (by decide +kernel) refs544ok
def refs1680 : List (Nat × Nat) := []
theorem refs1680ok : ∀ e∈refs1680, Imp [] e.1 e.2 := by
  simp [refs1680]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1680 : Imp [] 1680 6 := imp_okE (e:=(1680,6)) (E:=[]) (Q:=refs1680) (Or.inl rfl) (by decide +kernel) refs1680ok
def refs1560 : List (Nat × Nat) := [(1561, 7), (1564, 7)]
theorem refs1560ok : ∀ e∈refs1560, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1560,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1561
  · exact res1564
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1560 : Imp [] 1560 8 := imp_okE (e:=(1560,8)) (E:=[]) (Q:=refs1560) (Or.inl rfl) (by decide +kernel) refs1560ok
def refs1552 : List (Nat × Nat) := [(1680, 6), (1553, 7), (1556, 8), (1560, 8)]
theorem refs1552ok : ∀ e∈refs1552, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1552,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1680
  · exact res1553
  · exact res1556
  · exact res1560
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1552 : Imp [] 1552 9 := imp_okE (e:=(1552,9)) (E:=[]) (Q:=refs1552) (Or.inl rfl) (by decide +kernel) refs1552ok
def refs1547 : List (Nat × Nat) := []
theorem refs1547ok : ∀ e∈refs1547, Imp [] e.1 e.2 := by
  simp [refs1547]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1547 : Imp [] 1547 7 := imp_okE (e:=(1547,7)) (E:=[]) (Q:=refs1547) (Or.inl rfl) (by decide +kernel) refs1547ok
def refs1577 : List (Nat × Nat) := []
theorem refs1577ok : ∀ e∈refs1577, Imp [] e.1 e.2 := by
  simp [refs1577]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1577 : Imp [] 1577 7 := imp_okE (e:=(1577,7)) (E:=[]) (Q:=refs1577) (Or.inl rfl) (by decide +kernel) refs1577ok
def refs1673 : List (Nat × Nat) := []
theorem refs1673ok : ∀ e∈refs1673, Imp [] e.1 e.2 := by
  simp [refs1673]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1673 : Imp [] 1673 7 := imp_okE (e:=(1673,7)) (E:=[]) (Q:=refs1673) (Or.inl rfl) (by decide +kernel) refs1673ok
def refs1697 : List (Nat × Nat) := []
theorem refs1697ok : ∀ e∈refs1697, Imp [] e.1 e.2 := by
  simp [refs1697]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1697 : Imp [] 1697 7 := imp_okE (e:=(1697,7)) (E:=[]) (Q:=refs1697) (Or.inl rfl) (by decide +kernel) refs1697ok
def refs3587 : List (Nat × Nat) := []
theorem refs3587ok : ∀ e∈refs3587, Imp [] e.1 e.2 := by
  simp [refs3587]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3587 : Imp [] 3587 6 := imp_okE (e:=(3587,6)) (E:=[]) (Q:=refs3587) (Or.inl rfl) (by decide +kernel) refs3587ok
def refs1569 : List (Nat × Nat) := [(1577, 7), (1697, 7), (1825, 7), (3617, 7)]
theorem refs1569ok : ∀ e∈refs1569, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1569,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1577
  · exact res1697
  · exact res1825
  · exact res3617
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1569 : Imp [] 1569 8 := imp_okE (e:=(1569,8)) (E:=[]) (Q:=refs1569) (Or.inl rfl) (by decide +kernel) refs1569ok
def refs1665 : List (Nat × Nat) := [(1673, 7), (1697, 7)]
theorem refs1665ok : ∀ e∈refs1665, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1665,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1673
  · exact res1697
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1665 : Imp [] 1665 8 := imp_okE (e:=(1665,8)) (E:=[]) (Q:=refs1665) (Or.inl rfl) (by decide +kernel) refs1665ok
def refs1545 : List (Nat × Nat) := [(1547, 7), (1549, 7), (1561, 7), (1577, 7)]
theorem refs1545ok : ∀ e∈refs1545, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1545,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1547
  · exact res1549
  · exact res1561
  · exact res1577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1545 : Imp [] 1545 9 := imp_okE (e:=(1545,9)) (E:=[]) (Q:=refs1545) (Or.inl rfl) (by decide +kernel) refs1545ok
def refs1537 : List (Nat × Nat) := [(3587, 6), (1547, 7), (1549, 7), (1553, 7), (1561, 7), (1577, 7), (1673, 7), (1697, 7), (1801, 7), (1825, 7), (3617, 7), (1541, 8), (1569, 8), (1665, 8), (1793, 8), (1545, 9)]
theorem refs1537ok : ∀ e∈refs1537, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1537,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3587
  · exact res1547
  · exact res1549
  · exact res1553
  · exact res1561
  · exact res1577
  · exact res1673
  · exact res1697
  · exact res1801
  · exact res1825
  · exact res3617
  · exact res1541
  · exact res1569
  · exact res1665
  · exact res1793
  · exact res1545
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1537 : Imp [] 1537 9 := imp_okE (e:=(1537,9)) (E:=[]) (Q:=refs1537) (Or.inl rfl) (by decide +kernel) refs1537ok
def refs3592 : List (Nat × Nat) := []
theorem refs3592ok : ∀ e∈refs3592, Imp [] e.1 e.2 := by
  simp [refs3592]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3592 : Imp [] 3592 7 := imp_okE (e:=(3592,7)) (E:=[]) (Q:=refs3592) (Or.inl rfl) (by decide +kernel) refs3592ok
def refs1544 : List (Nat × Nat) := [(1676, 6), (1547, 7), (1549, 7), (1550, 7), (1561, 7), (1564, 7), (1577, 7), (1580, 7), (1673, 7), (1801, 7), (1804, 7), (3592, 7), (1560, 8), (1800, 8), (1545, 9), (1548, 9)]
theorem refs1544ok : ∀ e∈refs1544, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1544,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1676
  · exact res1547
  · exact res1549
  · exact res1550
  · exact res1561
  · exact res1564
  · exact res1577
  · exact res1580
  · exact res1673
  · exact res1801
  · exact res1804
  · exact res3592
  · exact res1560
  · exact res1800
  · exact res1545
  · exact res1548
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1544 : Imp [] 1544 10 := imp_okE (e:=(1544,10)) (E:=[]) (Q:=refs1544) (Or.inl rfl) (by decide +kernel) refs1544ok
def refs1536 : List (Nat × Nat) := [(1537, 9), (1552, 9), (1540, 10), (1544, 10)]
theorem refs1536ok : ∀ e∈refs1536, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1536,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1537
  · exact res1552
  · exact res1540
  · exact res1544
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1536 : Imp [] 1536 11 := imp_okE (e:=(1536,11)) (E:=[]) (Q:=refs1536) (Or.inl rfl) (by decide +kernel) refs1536ok
def refs2706 : List (Nat × Nat) := []
theorem refs2706ok : ∀ e∈refs2706, Imp [] e.1 e.2 := by
  simp [refs2706]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2706 : Imp [] 2706 7 := imp_okE (e:=(2706,7)) (E:=[]) (Q:=refs2706) (Or.inl rfl) (by decide +kernel) refs2706ok
def refs2690 : List (Nat × Nat) := [(2691, 7), (2698, 7), (2706, 7), (2694, 8)]
theorem refs2690ok : ∀ e∈refs2690, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2690,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2691
  · exact res2698
  · exact res2706
  · exact res2694
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2690 : Imp [] 2690 9 := imp_okE (e:=(2690,9)) (E:=[]) (Q:=refs2690) (Or.inl rfl) (by decide +kernel) refs2690ok
def refs2569 : List (Nat × Nat) := [(2573, 7)]
theorem refs2569ok : ∀ e∈refs2569, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2569,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2573
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2569 : Imp [] 2569 7 := imp_okE (e:=(2569,7)) (E:=[]) (Q:=refs2569) (Or.inl rfl) (by decide +kernel) refs2569ok
def refs2625 : List (Nat × Nat) := [(2627, 7), (2629, 7)]
theorem refs2625ok : ∀ e∈refs2625, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2625,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2627
  · exact res2629
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2625 : Imp [] 2625 8 := imp_okE (e:=(2625,8)) (E:=[]) (Q:=refs2625) (Or.inl rfl) (by decide +kernel) refs2625ok
def refs2689 : List (Nat × Nat) := [(2691, 7), (2693, 7)]
theorem refs2689ok : ∀ e∈refs2689, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2689,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2691
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2689 : Imp [] 2689 8 := imp_okE (e:=(2689,8)) (E:=[]) (Q:=refs2689) (Or.inl rfl) (by decide +kernel) refs2689ok
def refs2561 : List (Nat × Nat) := [(2567, 7), (2569, 7), (2573, 7), (2579, 7), (2585, 7), (2627, 7), (2629, 7), (2641, 7), (2691, 7), (2565, 8), (2577, 8), (2593, 8), (2625, 8), (2689, 8), (2817, 8), (2563, 9)]
theorem refs2561ok : ∀ e∈refs2561, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2561,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2567
  · exact res2569
  · exact res2573
  · exact res2579
  · exact res2585
  · exact res2627
  · exact res2629
  · exact res2641
  · exact res2691
  · exact res2565
  · exact res2577
  · exact res2593
  · exact res2625
  · exact res2689
  · exact res2817
  · exact res2563
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2561 : Imp [] 2561 10 := imp_okE (e:=(2561,10)) (E:=[]) (Q:=refs2561) (Or.inl rfl) (by decide +kernel) refs2561ok
def refs2578 : List (Nat × Nat) := [(2579, 7)]
theorem refs2578ok : ∀ e∈refs2578, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2578,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2579
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2578 : Imp [] 2578 8 := imp_okE (e:=(2578,8)) (E:=[]) (Q:=refs2578) (Or.inl rfl) (by decide +kernel) refs2578ok
def refs2582 : List (Nat × Nat) := []
theorem refs2582ok : ∀ e∈refs2582, Imp [] e.1 e.2 := by
  simp [refs2582]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2582 : Imp [] 2582 6 := imp_okE (e:=(2582,6)) (E:=[]) (Q:=refs2582) (Or.inl rfl) (by decide +kernel) refs2582ok
def refs2580 : List (Nat × Nat) := [(2582, 6), (2588, 7), (2612, 7), (2644, 7)]
theorem refs2580ok : ∀ e∈refs2580, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2580,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2582
  · exact res2588
  · exact res2612
  · exact res2644
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2580 : Imp [] 2580 8 := imp_okE (e:=(2580,8)) (E:=[]) (Q:=refs2580) (Or.inl rfl) (by decide +kernel) refs2580ok
def refs2640 : List (Nat × Nat) := [(2641, 7)]
theorem refs2640ok : ∀ e∈refs2640, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2640,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2641
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2640 : Imp [] 2640 8 := imp_okE (e:=(2640,8)) (E:=[]) (Q:=refs2640) (Or.inl rfl) (by decide +kernel) refs2640ok
def refs2704 : List (Nat × Nat) := [(2706, 7)]
theorem refs2704ok : ∀ e∈refs2704, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2704,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2706
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2704 : Imp [] 2704 8 := imp_okE (e:=(2704,8)) (E:=[]) (Q:=refs2704) (Or.inl rfl) (by decide +kernel) refs2704ok
def refs2576 : List (Nat × Nat) := [(2577, 8), (2578, 8), (2580, 8), (2608, 8), (2640, 8), (2704, 8), (2840, 8), (2584, 9)]
theorem refs2576ok : ∀ e∈refs2576, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2576,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2577
  · exact res2578
  · exact res2580
  · exact res2608
  · exact res2640
  · exact res2704
  · exact res2840
  · exact res2584
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2576 : Imp [] 2576 10 := imp_okE (e:=(2576,10)) (E:=[]) (Q:=refs2576) (Or.inl rfl) (by decide +kernel) refs2576ok
def refs2560 : List (Nat × Nat) := [(2563, 9), (2566, 9), (2570, 9), (2572, 9), (2584, 9), (2596, 9), (2628, 9), (2690, 9), (2824, 9), (2561, 10), (2564, 10), (2576, 10), (2592, 10)]
theorem refs2560ok : ∀ e∈refs2560, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2560,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2563
  · exact res2566
  · exact res2570
  · exact res2572
  · exact res2584
  · exact res2596
  · exact res2628
  · exact res2690
  · exact res2824
  · exact res2561
  · exact res2564
  · exact res2576
  · exact res2592
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p0 : okS refs2560 2560 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p1 : okS refs2560 2560 11 (1,0x1fffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p2 : okS refs2560 2560 11 (1,0x600000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p3 : okS refs2560 2560 11 (1,0xfffffff800000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p4 : okS refs2560 2560 11 (1,0x10000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p5 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft 0xff 60) 0xfe0000000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p6 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft 0x7ff00 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p7 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft 0x3fff80000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p8 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xffffffc00000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p9 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p10 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffc000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560_p11 : okS refs2560 2560 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560 : Imp [] 2560 12 := by
  apply imp_run [(0,FF,1),(1,0x1fffff,1),(1,0x600000,0),(1,0xfffffff800000,0),(1,0x10000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0xff 60) 0xfe0000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x7ff00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3fff80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xffffffc00000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffc000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0)] refs2560ok (by decide +kernel)
  change ([(0,FF,1),(1,0x1fffff,1),(1,0x600000,0),(1,0xfffffff800000,0),(1,0x10000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0xff 60) 0xfe0000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x7ff00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3fff80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xffffffc00000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffc000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs2560 2560 11) = true
  simp only [List.all_cons,List.all_nil,res2560_p0,res2560_p1,res2560_p2,res2560_p3,res2560_p4,res2560_p5,res2560_p6,res2560_p7,res2560_p8,res2560_p9,res2560_p10,res2560_p11] <;> rfl
def refs512 : List (Nat × Nat) := [(515, 10), (517, 10), (518, 10), (522, 10), (576, 10), (528, 11), (544, 11), (768, 11), (1536, 11), (516, 12), (2560, 12)]
theorem refs512ok : ∀ e∈refs512, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs512,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res515
  · exact res517
  · exact res518
  · exact res522
  · exact res576
  · exact res528
  · exact res544
  · exact res768
  · exact res1536
  · exact res516
  · exact res2560
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512 : Imp [] 512 13 := imp_okE (e:=(512,13)) (E:=[]) (Q:=refs512) (Or.inl rfl) (by decide +kernel) refs512ok
def refs2089 : List (Nat × Nat) := []
theorem refs2089ok : ∀ e∈refs2089, Imp [] e.1 e.2 := by
  simp [refs2089]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2089 : Imp [] 2089 6 := imp_okE (e:=(2089,6)) (E:=[]) (Q:=refs2089) (Or.inl rfl) (by decide +kernel) refs2089ok
def refs2123 : List (Nat × Nat) := []
theorem refs2123ok : ∀ e∈refs2123, Imp [] e.1 e.2 := by
  simp [refs2123]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2123 : Imp [] 2123 7 := imp_okE (e:=(2123,7)) (E:=[]) (Q:=refs2123) (Or.inl rfl) (by decide +kernel) refs2123ok
def refs2249 : List (Nat × Nat) := []
theorem refs2249ok : ∀ e∈refs2249, Imp [] e.1 e.2 := by
  simp [refs2249]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2249 : Imp [] 2249 7 := imp_okE (e:=(2249,7)) (E:=[]) (Q:=refs2249) (Or.inl rfl) (by decide +kernel) refs2249ok
def refs2697 : List (Nat × Nat) := [(2701, 6)]
theorem refs2697ok : ∀ e∈refs2697, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2697,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2701
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2697 : Imp [] 2697 7 := imp_okE (e:=(2697,7)) (E:=[]) (Q:=refs2697) (Or.inl rfl) (by decide +kernel) refs2697ok
def refs3083 : List (Nat × Nat) := []
theorem refs3083ok : ∀ e∈refs3083, Imp [] e.1 e.2 := by
  simp [refs3083]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3083 : Imp [] 3083 6 := imp_okE (e:=(3083,6)) (E:=[]) (Q:=refs3083) (Or.inl rfl) (by decide +kernel) refs3083ok
def refs2073 : List (Nat × Nat) := [(2329, 7), (2585, 7)]
theorem refs2073ok : ∀ e∈refs2073, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2073,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2329
  · exact res2585
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2073 : Imp [] 2073 8 := imp_okE (e:=(2073,8)) (E:=[]) (Q:=refs2073) (Or.inl rfl) (by decide +kernel) refs2073ok
def refs2121 : List (Nat × Nat) := [(2123, 7), (2249, 7)]
theorem refs2121ok : ∀ e∈refs2121, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2123
  · exact res2249
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2121 : Imp [] 2121 7 := imp_okE (e:=(2121,7)) (E:=[]) (Q:=refs2121) (Or.inl rfl) (by decide +kernel) refs2121ok
def refs3147 : List (Nat × Nat) := []
theorem refs3147ok : ∀ e∈refs3147, Imp [] e.1 e.2 := by
  simp [refs3147]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3147 : Imp [] 3147 6 := imp_okE (e:=(3147,6)) (E:=[]) (Q:=refs3147) (Or.inl rfl) (by decide +kernel) refs3147ok
def refs3211 : List (Nat × Nat) := []
theorem refs3211ok : ∀ e∈refs3211, Imp [] e.1 e.2 := by
  simp [refs3211]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3211 : Imp [] 3211 6 := imp_okE (e:=(3211,6)) (E:=[]) (Q:=refs3211) (Or.inl rfl) (by decide +kernel) refs3211ok
def refs3097 : List (Nat × Nat) := []
theorem refs3097ok : ∀ e∈refs3097, Imp [] e.1 e.2 := by
  simp [refs3097]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3097 : Imp [] 3097 7 := imp_okE (e:=(3097,7)) (E:=[]) (Q:=refs3097) (Or.inl rfl) (by decide +kernel) refs3097ok
def refs3145 : List (Nat × Nat) := [(3147, 6)]
theorem refs3145ok : ∀ e∈refs3145, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3145,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3147
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3145 : Imp [] 3145 6 := imp_okE (e:=(3145,6)) (E:=[]) (Q:=refs3145) (Or.inl rfl) (by decide +kernel) refs3145ok
def refs3209 : List (Nat × Nat) := [(3211, 6)]
theorem refs3209ok : ∀ e∈refs3209, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3209,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3211
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3209 : Imp [] 3209 7 := imp_okE (e:=(3209,7)) (E:=[]) (Q:=refs3209) (Or.inl rfl) (by decide +kernel) refs3209ok
def refs3081 : List (Nat × Nat) := [(3083, 6), (3145, 6), (3147, 6), (3211, 6), (3085, 7), (3097, 7), (3209, 7), (3337, 7)]
theorem refs3081ok : ∀ e∈refs3081, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3081,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3083
  · exact res3145
  · exact res3147
  · exact res3211
  · exact res3085
  · exact res3097
  · exact res3209
  · exact res3337
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3081 : Imp [] 3081 9 := imp_okE (e:=(3081,9)) (E:=[]) (Q:=refs3081) (Or.inl rfl) (by decide +kernel) refs3081ok
def refs2057 : List (Nat × Nat) := [(2089, 6), (3083, 6), (2121, 7), (2123, 7), (2249, 7), (2329, 7), (2569, 7), (2573, 7), (2585, 7), (2697, 7), (2825, 7), (3085, 7), (2073, 8), (2313, 8), (3081, 9)]
theorem refs2057ok : ∀ e∈refs2057, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2057,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2089
  · exact res3083
  · exact res2121
  · exact res2123
  · exact res2249
  · exact res2329
  · exact res2569
  · exact res2573
  · exact res2585
  · exact res2697
  · exact res2825
  · exact res3085
  · exact res2073
  · exact res2313
  · exact res3081
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2057 : Imp [] 2057 10 := imp_okE (e:=(2057,10)) (E:=[]) (Q:=refs2057) (Or.inl rfl) (by decide +kernel) refs2057ok
def refs2218 : List (Nat × Nat) := []
theorem refs2218ok : ∀ e∈refs2218, Imp [] e.1 e.2 := by
  simp [refs2218]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2218 : Imp [] 2218 6 := imp_okE (e:=(2218,6)) (E:=[]) (Q:=refs2218) (Or.inl rfl) (by decide +kernel) refs2218ok
def refs2062 : List (Nat × Nat) := [(2574, 7), (3086, 7)]
theorem refs2062ok : ∀ e∈refs2062, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2062,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2574
  · exact res3086
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2062 : Imp [] 2062 7 := imp_okE (e:=(2062,7)) (E:=[]) (Q:=refs2062) (Or.inl rfl) (by decide +kernel) refs2062ok
def refs2122 : List (Nat × Nat) := [(2123, 7), (2634, 7)]
theorem refs2122ok : ∀ e∈refs2122, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2122,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2123
  · exact res2634
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2122 : Imp [] 2122 7 := imp_okE (e:=(2122,7)) (E:=[]) (Q:=refs2122) (Or.inl rfl) (by decide +kernel) refs2122ok
def refs2186 : List (Nat × Nat) := [(2218, 6), (2698, 7)]
theorem refs2186ok : ∀ e∈refs2186, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2186,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2218
  · exact res2698
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2186 : Imp [] 2186 8 := imp_okE (e:=(2186,8)) (E:=[]) (Q:=refs2186) (Or.inl rfl) (by decide +kernel) refs2186ok
def refs2058 : List (Nat × Nat) := [(2218, 6), (2062, 7), (2122, 7), (2123, 7), (2574, 7), (2586, 7), (2186, 8), (2570, 9)]
theorem refs2058ok : ∀ e∈refs2058, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2058,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2218
  · exact res2062
  · exact res2122
  · exact res2123
  · exact res2574
  · exact res2586
  · exact res2186
  · exact res2570
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2058 : Imp [] 2058 9 := imp_okE (e:=(2058,9)) (E:=[]) (Q:=refs2058) (Or.inl rfl) (by decide +kernel) refs2058ok
def refs2195 : List (Nat × Nat) := []
theorem refs2195ok : ∀ e∈refs2195, Imp [] e.1 e.2 := by
  simp [refs2195]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2195 : Imp [] 2195 5 := imp_okE (e:=(2195,5)) (E:=[]) (Q:=refs2195) (Or.inl rfl) (by decide +kernel) refs2195ok
def refs2197 : List (Nat × Nat) := []
theorem refs2197ok : ∀ e∈refs2197, Imp [] e.1 e.2 := by
  simp [refs2197]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2197 : Imp [] 2197 5 := imp_okE (e:=(2197,5)) (E:=[]) (Q:=refs2197) (Or.inl rfl) (by decide +kernel) refs2197ok
def refs2069 : List (Nat × Nat) := [(2197, 5)]
theorem refs2069ok : ∀ e∈refs2069, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2069,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2197
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2069 : Imp [] 2069 6 := imp_okE (e:=(2069,6)) (E:=[]) (Q:=refs2069) (Or.inl rfl) (by decide +kernel) refs2069ok
def refs2129 : List (Nat × Nat) := [(2131, 7), (2641, 7)]
theorem refs2129ok : ∀ e∈refs2129, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2129,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2131
  · exact res2641
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2129 : Imp [] 2129 7 := imp_okE (e:=(2129,7)) (E:=[]) (Q:=refs2129) (Or.inl rfl) (by decide +kernel) refs2129ok
def refs3089 : List (Nat × Nat) := [(3097, 7)]
theorem refs3089ok : ∀ e∈refs3089, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3089,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3097
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3089 : Imp [] 3089 7 := imp_okE (e:=(3089,7)) (E:=[]) (Q:=refs3089) (Or.inl rfl) (by decide +kernel) refs3089ok
def refs2065 : List (Nat × Nat) := [(2195, 5), (2197, 5), (2069, 6), (2833, 6), (2129, 7), (2131, 7), (2329, 7), (2579, 7), (2585, 7), (2641, 7), (3089, 7), (3097, 7), (2067, 8), (2073, 8), (2577, 8)]
theorem refs2065ok : ∀ e∈refs2065, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2065,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2195
  · exact res2197
  · exact res2069
  · exact res2833
  · exact res2129
  · exact res2131
  · exact res2329
  · exact res2579
  · exact res2585
  · exact res2641
  · exact res3089
  · exact res3097
  · exact res2067
  · exact res2073
  · exact res2577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2065 : Imp [] 2065 9 := imp_okE (e:=(2065,9)) (E:=[]) (Q:=refs2065) (Or.inl rfl) (by decide +kernel) refs2065ok
def refs2072 : List (Nat × Nat) := [(2328, 9), (2584, 9)]
theorem refs2072ok : ∀ e∈refs2072, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2072,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2328
  · exact res2584
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2072 : Imp [] 2072 10 := imp_okE (e:=(2072,10)) (E:=[]) (Q:=refs2072) (Or.inl rfl) (by decide +kernel) refs2072ok
def refs2433 : List (Nat × Nat) := []
theorem refs2433ok : ∀ e∈refs2433, Imp [] e.1 e.2 := by
  simp [refs2433]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2433 : Imp [] 2433 6 := imp_okE (e:=(2433,6)) (E:=[]) (Q:=refs2433) (Or.inl rfl) (by decide +kernel) refs2433ok
def refs3203 : List (Nat × Nat) := [(3211, 6)]
theorem refs3203ok : ∀ e∈refs3203, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3203,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3211
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3203 : Imp [] 3203 7 := imp_okE (e:=(3203,7)) (E:=[]) (Q:=refs3203) (Or.inl rfl) (by decide +kernel) refs3203ok
def refs2181 : List (Nat × Nat) := [(2245, 7), (2693, 7)]
theorem refs2181ok : ∀ e∈refs2181, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2181,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2245
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2181 : Imp [] 2181 8 := imp_okE (e:=(2181,8)) (E:=[]) (Q:=refs2181) (Or.inl rfl) (by decide +kernel) refs2181ok
def refs3233 : List (Nat × Nat) := []
theorem refs3233ok : ∀ e∈refs3233, Imp [] e.1 e.2 := by
  simp [refs3233]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3233 : Imp [] 3233 7 := imp_okE (e:=(3233,7)) (E:=[]) (Q:=refs3233) (Or.inl rfl) (by decide +kernel) refs3233ok
def refs2209 : List (Nat × Nat) := [(3233, 7)]
theorem refs2209ok : ∀ e∈refs2209, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2209,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2209 : Imp [] 2209 8 := imp_okE (e:=(2209,8)) (E:=[]) (Q:=refs2209) (Or.inl rfl) (by decide +kernel) refs2209ok
def refs2241 : List (Nat × Nat) := [(2243, 7), (2245, 7)]
theorem refs2241ok : ∀ e∈refs2241, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2241,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2243
  · exact res2245
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2241 : Imp [] 2241 8 := imp_okE (e:=(2241,8)) (E:=[]) (Q:=refs2241) (Or.inl rfl) (by decide +kernel) refs2241ok
def refs3201 : List (Nat × Nat) := [(3203, 7)]
theorem refs3201ok : ∀ e∈refs3201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3203
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3201 : Imp [] 3201 7 := imp_okE (e:=(3201,7)) (E:=[]) (Q:=refs3201) (Or.inl rfl) (by decide +kernel) refs3201ok
def refs2201 : List (Nat × Nat) := []
theorem refs2201ok : ∀ e∈refs2201, Imp [] e.1 e.2 := by
  simp [refs2201]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2201 : Imp [] 2201 6 := imp_okE (e:=(2201,6)) (E:=[]) (Q:=refs2201) (Or.inl rfl) (by decide +kernel) refs2201ok
def refs2251 : List (Nat × Nat) := []
theorem refs2251ok : ∀ e∈refs2251, Imp [] e.1 e.2 := by
  simp [refs2251]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2251 : Imp [] 2251 6 := imp_okE (e:=(2251,6)) (E:=[]) (Q:=refs2251) (Or.inl rfl) (by decide +kernel) refs2251ok
def refs3213 : List (Nat × Nat) := []
theorem refs3213ok : ∀ e∈refs3213, Imp [] e.1 e.2 := by
  simp [refs3213]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3213 : Imp [] 3213 6 := imp_okE (e:=(3213,6)) (E:=[]) (Q:=refs3213) (Or.inl rfl) (by decide +kernel) refs3213ok
def refs2185 : List (Nat × Nat) := [(2201, 6), (2251, 6), (2701, 6), (3211, 6), (3213, 6), (2249, 7), (2697, 7), (3209, 7)]
theorem refs2185ok : ∀ e∈refs2185, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2185,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2201
  · exact res2251
  · exact res2701
  · exact res3211
  · exact res3213
  · exact res2249
  · exact res2697
  · exact res3209
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2185 : Imp [] 2185 9 := imp_okE (e:=(2185,9)) (E:=[]) (Q:=refs2185) (Or.inl rfl) (by decide +kernel) refs2185ok
def refs2177 : List (Nat × Nat) := [(2433, 6), (2243, 7), (2245, 7), (2249, 7), (2691, 7), (2693, 7), (2697, 7), (3201, 7), (3203, 7), (2179, 8), (2181, 8), (2209, 8), (2241, 8), (2689, 8), (2185, 9)]
theorem refs2177ok : ∀ e∈refs2177, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2177,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2433
  · exact res2243
  · exact res2245
  · exact res2249
  · exact res2691
  · exact res2693
  · exact res2697
  · exact res3201
  · exact res3203
  · exact res2179
  · exact res2181
  · exact res2209
  · exact res2241
  · exact res2689
  · exact res2185
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2177 : Imp [] 2177 10 := imp_okE (e:=(2177,10)) (E:=[]) (Q:=refs2177) (Or.inl rfl) (by decide +kernel) refs2177ok
def refs2178 : List (Nat × Nat) := [(2179, 8), (2186, 8), (2182, 9), (2690, 9)]
theorem refs2178ok : ∀ e∈refs2178, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2178,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2179
  · exact res2186
  · exact res2182
  · exact res2690
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2178 : Imp [] 2178 10 := imp_okE (e:=(2178,10)) (E:=[]) (Q:=refs2178) (Or.inl rfl) (by decide +kernel) refs2178ok
def refs2048 : List (Nat × Nat) := [(2058, 9), (2065, 9), (2051, 10), (2054, 10), (2057, 10), (2072, 10), (2116, 10), (2177, 10), (2178, 10), (2052, 12), (2560, 12)]
theorem refs2048ok : ∀ e∈refs2048, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2058
  · exact res2065
  · exact res2051
  · exact res2054
  · exact res2057
  · exact res2072
  · exact res2116
  · exact res2177
  · exact res2178
  · exact res2052
  · exact res2560
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p0 : okS refs2048 2048 12 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p1 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft 0x3fffff 60) 0xfffffffffffffff),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p2 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0xfffffffffc00000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p3 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffc 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p4 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p5 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffc00000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048_p6 : okS refs2048 2048 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048 : Imp [] 2048 13 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft 0x3fffff 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0xfffffffffc00000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffc 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffc00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0)] refs2048ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft 0x3fffff 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0xfffffffffc00000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffc 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffc00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x0) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs2048 2048 12) = true
  simp only [List.all_cons,List.all_nil,res2048_p0,res2048_p1,res2048_p2,res2048_p3,res2048_p4,res2048_p5,res2048_p6] <;> rfl
def refs0 : List (Nat × Nat) := [(3, 11), (64, 11), (256, 11), (4, 13), (512, 13), (2048, 13)]
theorem refs0ok : ∀ e∈refs0, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact res3
  · exact res64
  · exact res256
  · exact res4
  · exact res512
  · exact res2048
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0 : Imp [] 0 14 := imp_okE (e:=(0,14)) (E:=[]) (Q:=refs0) (Or.inl rfl) (by decide +kernel) refs0ok
def C0 : Circuit := ⟨[⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [15, 20]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.or, [24, 23]⟩], 25⟩
theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem engine_credit_artemkolmykov_V_meta_124867_k14 : True := trivial
end PEqualNP.Outside.V_meta_124818__k14_aux
open PEqualNP.Outside.V_meta_124818__k14_aux in
theorem PEqualNP.Outside.V_meta_124818__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6899720069 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6899720069 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨C0, ok0, by decide +kernel, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro D fan _ hnot right
  by_contra hlt
  exact res0 D.size (by omega) (onRows D fan hnot right)
