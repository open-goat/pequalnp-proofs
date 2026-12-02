import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125151__k14_aux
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
def AA : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffb 60) 0xffffbffffbffffb) 60) 0xffffbffffbffffb) 60) 0xffffbffffbffffb) 60) 0xffffbffffbffffb) 60) 0xffffbffffbffffb) 60) 0xffffbfffeffffbf) 60) 0xffeffffbfffefff) 60) 0xfbfffeffffbfffe) 60) 0xffffbfffeffffbf) 60) 0xffeffffbfffefff) 60) 0xfbfffeffffbfffe)
def HX : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40001000040 60) 0x1000040001000) 60) 0x40001000040001) 60) 0x40001000040) 60) 0x1000040001000) 60) 0x40001000040000)
def HY : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400004 60) 0x40000400004) 60) 0x40000400004) 60) 0x40000400004) 60) 0x40000400004) 60) 0x40000400004) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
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
def segsX : List (ℕ × ℕ) := [(0, 18), (18, 36), (36, 54), (54, 72), (72, 90), (90, 108), (108, 126), (126, 144), (144, 162), (162, 180), (180, 198), (198, 216), (216, 234), (234, 252), (252, 270), (270, 288), (288, 306), (306, 324), (324, 342)]
def segsY : List (ℕ × ℕ) := [(342, 362), (362, 382), (382, 402), (402, 422), (422, 442), (442, 462), (462, 482), (482, 502), (502, 522), (522, 542), (542, 562), (562, 582), (582, 602), (602, 622), (622, 642), (642, 662), (662, 682)]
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
  have : Std.Symm (fun a c : V_meta_125151__k14_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (V_meta_125151__k14_aux.X → V_meta_125151__k14_aux.X → Bool) → List V_meta_125151__k14_aux.X → Bool}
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
    {go : (V_meta_125151__k14_aux.X → V_meta_125151__k14_aux.X → Bool) → List V_meta_125151__k14_aux.X → Bool}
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
        have : a.s = c.s := congrArg V_meta_125151__k14_aux.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (V_meta_125151__k14_aux.X → V_meta_125151__k14_aux.X → Bool) → List V_meta_125151__k14_aux.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_125151__k14_aux.X.s e))
end sound
def rawP : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f 60) 0xfffdffffdffffc0) 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c0007000038) 60) 0x380003800038) 60) 0x380003800038) 60) 0x380003800038) 60) 0x380003800038) 60) 0x380003800038) 60) 0x380000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x3fffeffffbfffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffdf 60) 0xfffdffffdffffc0) 60) 0x0) 60) 0x78001e00078001) 60) 0xe00078001e00078) 60) 0x1e00078001e00) 60) 0x78001e00078001) 60) 0xe00078001e00078) 60) 0x1e000780000c0) 60) 0xc0000c0000c0) 60) 0xc0000c0000c0) 60) 0xc0000c0000c0) 60) 0xc0000c0000c0) 60) 0xc0000c0000c0) 60) 0xc00000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x3fffefff) 60) 0xf80000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffdf 60) 0xfffdffffc000000) 60) 0x0) 60) 0x0) 60) 0x38000e00038000e) 60) 0x38000e000380) 60) 0xe00038000e000) 60) 0x38000e00038000e) 60) 0x38000e000380) 60) 0xe000380000700) 60) 0x7000070000700) 60) 0x7000070000700) 60) 0x7000070000700) 60) 0x7000070000700) 60) 0x7000070000700) 60) 0x7000000000000) 60) 0x0) 60) 0x0) 60) 0xffffbf) 60) 0xffeffff80000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffdffffdf 60) 0xfffdffffc000000) 60) 0x0) 60) 0x0) 60) 0x3) 60) 0xc000f0003c000f0) 60) 0x3c000f0003c00) 60) 0xf0003c000f0003) 60) 0xc000f0003c000f0) 60) 0x3c000f0003c00) 60) 0xf0003c00001800) 60) 0x18000180001800) 60) 0x18000180001800) 60) 0x18000180001800) 60) 0x18000180001800) 60) 0x18000180001800) 60) 0x18000000000000) 60) 0x0) 60) 0x0) 60) 0xffffbfffe000000) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f 60) 0xfffc00000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x4) 60) 0x100004000100) 60) 0x4000100004000) 60) 0x100004000100004) 60) 0x100004000100) 60) 0x4000100004000) 60) 0x10000400003e000) 60) 0x3e0003e0003e000) 60) 0x3e0003e0003e000) 60) 0x3e0003e0003e000) 60) 0x3e0003e0003e000) 60) 0x3e0003e0003e000) 60) 0x3e0000000000000) 60) 0x3fffefff) 60) 0xfbfffeffffbfffe) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffdffffc0 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x18) 60) 0x600018000600) 60) 0x18000600018000) 60) 0x600018000600018) 60) 0x600018000600) 60) 0x18000600018000) 60) 0x6000180003c0003) 60) 0xc0003c0003c0003) 60) 0xc0003c0003c0003) 60) 0xc0003c0003c0003) 60) 0xc0003c0003c0003) 60) 0xc0003c0003c0003) 60) 0xc0003fffeffffbf) 60) 0xffeffff80000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffc000000 60) 0x1ffffc0) 60) 0x0) 60) 0x88002200088002) 60) 0x200088002200088) 60) 0x2200088002200) 60) 0x88002200088002) 60) 0x200088002200088) 60) 0x2200088042808) 60) 0x428084280842808) 60) 0x428084280842808) 60) 0x428084280842808) 60) 0x428084280842808) 60) 0x428084280842808) 60) 0x428080000000000) 60) 0xffff80000000) 60) 0x3fffe) 60) 0x3fffe000000) 60) 0x0) 60) 0x3fffe), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffc00001f 60) 0xfffc00000000000) 60) 0x1ffffc000000) 60) 0x0) 60) 0x510014400510014) 60) 0x400510014400510) 60) 0x14400510014400) 60) 0x510014400510014) 60) 0x400510014400510) 60) 0x14400510084010) 60) 0x840108401084010) 60) 0x840108401084010) 60) 0x840108401084010) 60) 0x840108401084010) 60) 0x840108401084010) 60) 0x84010000000003f) 60) 0xffe000000000000) 60) 0xffff80000) 60) 0x0) 60) 0x0) 60) 0xffff80000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f 60) 0xfffc00000000000) 60) 0x1f) 60) 0xfffc00000000000) 60) 0x1ffffc0) 60) 0x821020840821020) 60) 0x840821020840821) 60) 0x20840821020840) 60) 0x821020840821020) 60) 0x840821020840821) 60) 0x20840821108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81010810108101) 60) 0x81000000ffff80) 60) 0x0) 60) 0x3fffe000000000) 60) 0x0) 60) 0xffff80000000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffc0 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1) 60) 0x40001000040) 60) 0x1000040001000) 60) 0x40001000040001) 60) 0x40001000040) 60) 0x1000040001000) 60) 0x40001000210262) 60) 0x102621026210262) 60) 0x102621026210262) 60) 0x102621026210262) 60) 0x102621026210262) 60) 0x102621026210262) 60) 0x10263fffe000000) 60) 0xfff) 60) 0xf80000000000000) 60) 0x3f) 60) 0xffe000000000fff) 60) 0xfbfffe000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffdf 60) 0xfffc00000000000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x1ffffc00000c) 60) 0x230008c002300) 60) 0x8c00230008c002) 60) 0x30008c00230008c) 60) 0x230008c002300) 60) 0x8c00230008c002) 60) 0x30008c002001480) 60) 0x14800148001480) 60) 0x14800148001480) 60) 0x14800148001480) 60) 0x14800148001480) 60) 0x14800148001480) 60) 0x14800000000000) 60) 0x0) 60) 0x0) 60) 0xffff80000ffff80) 60) 0x3fffe000) 60) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffc000000 60) 0x1ffffc000000) 60) 0x1ffffc0) 60) 0x1ffffc0) 60) 0x1f) 60) 0xfffc00000000012) 60) 0x244489112244489) 60) 0x112244489112244) 60) 0x489112244489112) 60) 0x244489112244489) 60) 0x112244489112244) 60) 0x489112244020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200002000020000) 60) 0x200000000000000) 60) 0x3fffe000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)]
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
    have : Std.Symm (fun a b : V_meta_125151__k14_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg V_meta_125151__k14_aux.X.s e)) hpb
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
def answer (i j : Fin 6) : Bool := (16899229195 : ℕ).testBit (6 * i.val + j.val)
def pairedRows : ℕ := 0x238e38e38e38e38e38e38e38e38e30228a28a28a28a28a28a28a28a28a201c71c71c71c71c71c71c71c71c71c0175d75d75d75d75d75d75d75d75d70155555555555555555555555555550145145145145145145145145145140134d34d34d34d34d34d34d34d34d301145145145145145145145145145100d34d34d34d34d34d34d34d34d34d00c30c30c30c30c30c30c30c30c30c00b2cb2cb2cb2cb2cb2cb2cb2cb2cb0082082082082082082082082082080071c71c71c71c71c71c71c71c71c700618618618618618618618618618600514514514514514514514514514500410410410410410410410410410400208208208208208208208208208202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b20718510202389c5d551344d30b2071851020008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008607de75b6996164903ce2890c10008618618618618618618618618408208208208208208208208208007df7df7df7df7df7df7df7df7c079e79e79e79e79e79e79e79e78075d75d75d75d75d75d75d75d7406db6db6db6db6db6db6db6db6c069a69a69a69a69a69a69a69a6806596596596596596596596596406186186186186186186186186005965965965965965965965965804924924924924924924924924804104104104104104104104104003cf3cf3cf3cf3cf3cf3cf3cf3c038e38e38e38e38e38e38e38e38028a28a28a28a28a28a28a28a2802492492492492492492492492400c30c30c30c30c30c30c30c30c0041041041041041041041041040000000000000000000000000000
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

def refs391 : List (Nat × Nat) := []
theorem refs391ok : ∀ e∈refs391, Imp [] e.1 e.2 := by
  simp [refs391]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res391 : Imp [] 391 7 := imp_okE (e:=(391,7)) (E:=[]) (Q:=refs391) (Or.inl rfl) (by decide +kernel) refs391ok
def refs395 : List (Nat × Nat) := []
theorem refs395ok : ∀ e∈refs395, Imp [] e.1 e.2 := by
  simp [refs395]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res395 : Imp [] 395 7 := imp_okE (e:=(395,7)) (E:=[]) (Q:=refs395) (Or.inl rfl) (by decide +kernel) refs395ok
def refs403 : List (Nat × Nat) := []
theorem refs403ok : ∀ e∈refs403, Imp [] e.1 e.2 := by
  simp [refs403]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res403 : Imp [] 403 7 := imp_okE (e:=(403,7)) (E:=[]) (Q:=refs403) (Or.inl rfl) (by decide +kernel) refs403ok
def refs1155 : List (Nat × Nat) := []
theorem refs1155ok : ∀ e∈refs1155, Imp [] e.1 e.2 := by
  simp [refs1155]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1155 : Imp [] 1155 7 := imp_okE (e:=(1155,7)) (E:=[]) (Q:=refs1155) (Or.inl rfl) (by decide +kernel) refs1155ok
def refs2179 : List (Nat × Nat) := []
theorem refs2179ok : ∀ e∈refs2179, Imp [] e.1 e.2 := by
  simp [refs2179]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2179 : Imp [] 2179 7 := imp_okE (e:=(2179,7)) (E:=[]) (Q:=refs2179) (Or.inl rfl) (by decide +kernel) refs2179ok
def refs651 : List (Nat × Nat) := []
theorem refs651ok : ∀ e∈refs651, Imp [] e.1 e.2 := by
  simp [refs651]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res651 : Imp [] 651 7 := imp_okE (e:=(651,7)) (E:=[]) (Q:=refs651) (Or.inl rfl) (by decide +kernel) refs651ok
def refs139 : List (Nat × Nat) := [(395, 7), (651, 7)]
theorem refs139ok : ∀ e∈refs139, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs139,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res395
  · exact res651
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res139 : Imp [] 139 8 := imp_okE (e:=(139,8)) (E:=[]) (Q:=refs139) (Or.inl rfl) (by decide +kernel) refs139ok
def refs419 : List (Nat × Nat) := []
theorem refs419ok : ∀ e∈refs419, Imp [] e.1 e.2 := by
  simp [refs419]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res419 : Imp [] 419 7 := imp_okE (e:=(419,7)) (E:=[]) (Q:=refs419) (Or.inl rfl) (by decide +kernel) refs419ok
def refs387 : List (Nat × Nat) := [(391, 7), (395, 7), (403, 7), (419, 7)]
theorem refs387ok : ∀ e∈refs387, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs387,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res391
  · exact res395
  · exact res403
  · exact res419
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res387 : Imp [] 387 9 := imp_okE (e:=(387,9)) (E:=[]) (Q:=refs387) (Or.inl rfl) (by decide +kernel) refs387ok
def refs647 : List (Nat × Nat) := []
theorem refs647ok : ∀ e∈refs647, Imp [] e.1 e.2 := by
  simp [refs647]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res647 : Imp [] 647 7 := imp_okE (e:=(647,7)) (E:=[]) (Q:=refs647) (Or.inl rfl) (by decide +kernel) refs647ok
def refs659 : List (Nat × Nat) := []
theorem refs659ok : ∀ e∈refs659, Imp [] e.1 e.2 := by
  simp [refs659]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res659 : Imp [] 659 7 := imp_okE (e:=(659,7)) (E:=[]) (Q:=refs659) (Or.inl rfl) (by decide +kernel) refs659ok
def refs675 : List (Nat × Nat) := []
theorem refs675ok : ∀ e∈refs675, Imp [] e.1 e.2 := by
  simp [refs675]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res675 : Imp [] 675 7 := imp_okE (e:=(675,7)) (E:=[]) (Q:=refs675) (Or.inl rfl) (by decide +kernel) refs675ok
def refs643 : List (Nat × Nat) := [(647, 7), (651, 7), (659, 7), (675, 7)]
theorem refs643ok : ∀ e∈refs643, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs643,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res647
  · exact res651
  · exact res659
  · exact res675
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res643 : Imp [] 643 9 := imp_okE (e:=(643,9)) (E:=[]) (Q:=refs643) (Or.inl rfl) (by decide +kernel) refs643ok
def refs131 : List (Nat × Nat) := [(391, 7), (395, 7), (403, 7), (1155, 7), (2179, 7), (139, 8), (387, 9), (643, 9)]
theorem refs131ok : ∀ e∈refs131, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs131,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res391
  · exact res395
  · exact res403
  · exact res1155
  · exact res2179
  · exact res139
  · exact res387
  · exact res643
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res131_p0 : okS refs131 131 9 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res131_p1 : okS refs131 131 9 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res131_p2 : okS refs131 131 9 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffffffffffff80) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res131 : Imp [] 131 10 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffffffffffff80) 60) 0x0) 60) 0x0),0)] refs131ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfffffffffffff80) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs131 131 9) = true
  simp only [List.all_cons,List.all_nil,res131_p0,res131_p1,res131_p2] <;> rfl
def refs455 : List (Nat × Nat) := []
theorem refs455ok : ∀ e∈refs455, Imp [] e.1 e.2 := by
  simp [refs455]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res455 : Imp [] 455 6 := imp_okE (e:=(455,6)) (E:=[]) (Q:=refs455) (Or.inl rfl) (by decide +kernel) refs455ok
def refs483 : List (Nat × Nat) := []
theorem refs483ok : ∀ e∈refs483, Imp [] e.1 e.2 := by
  simp [refs483]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res483 : Imp [] 483 6 := imp_okE (e:=(483,6)) (E:=[]) (Q:=refs483) (Or.inl rfl) (by decide +kernel) refs483ok
def refs839 : List (Nat × Nat) := []
theorem refs839ok : ∀ e∈refs839, Imp [] e.1 e.2 := by
  simp [refs839]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res839 : Imp [] 839 6 := imp_okE (e:=(839,6)) (E:=[]) (Q:=refs839) (Or.inl rfl) (by decide +kernel) refs839ok
def refs331 : List (Nat × Nat) := []
theorem refs331ok : ∀ e∈refs331, Imp [] e.1 e.2 := by
  simp [refs331]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res331 : Imp [] 331 7 := imp_okE (e:=(331,7)) (E:=[]) (Q:=refs331) (Or.inl rfl) (by decide +kernel) refs331ok
def refs339 : List (Nat × Nat) := []
theorem refs339ok : ∀ e∈refs339, Imp [] e.1 e.2 := by
  simp [refs339]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res339 : Imp [] 339 7 := imp_okE (e:=(339,7)) (E:=[]) (Q:=refs339) (Or.inl rfl) (by decide +kernel) refs339ok
def refs451 : List (Nat × Nat) := [(455, 6), (483, 6)]
theorem refs451ok : ∀ e∈refs451, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs451,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res455
  · exact res483
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res451 : Imp [] 451 7 := imp_okE (e:=(451,7)) (E:=[]) (Q:=refs451) (Or.inl rfl) (by decide +kernel) refs451ok
def refs835 : List (Nat × Nat) := [(839, 6)]
theorem refs835ok : ∀ e∈refs835, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs835,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res839
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res835 : Imp [] 835 7 := imp_okE (e:=(835,7)) (E:=[]) (Q:=refs835) (Or.inl rfl) (by decide +kernel) refs835ok
def refs2371 : List (Nat × Nat) := []
theorem refs2371ok : ∀ e∈refs2371, Imp [] e.1 e.2 := by
  simp [refs2371]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2371 : Imp [] 2371 7 := imp_okE (e:=(2371,7)) (E:=[]) (Q:=refs2371) (Or.inl rfl) (by decide +kernel) refs2371ok
def refs323 : List (Nat × Nat) := [(455, 6), (483, 6), (839, 6), (331, 7), (339, 7), (451, 7), (835, 7), (2371, 7)]
theorem refs323ok : ∀ e∈refs323, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs323,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res455
  · exact res483
  · exact res839
  · exact res331
  · exact res339
  · exact res451
  · exact res835
  · exact res2371
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res323 : Imp [] 323 9 := imp_okE (e:=(323,9)) (E:=[]) (Q:=refs323) (Or.inl rfl) (by decide +kernel) refs323ok
def refs259 : List (Nat × Nat) := [(323, 9), (387, 9)]
theorem refs259ok : ∀ e∈refs259, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs259,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res323
  · exact res387
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res259 : Imp [] 259 10 := imp_okE (e:=(259,10)) (E:=[]) (Q:=refs259) (Or.inl rfl) (by decide +kernel) refs259ok
def refs3 : List (Nat × Nat) := [(131, 10), (259, 10)]
theorem refs3ok : ∀ e∈refs3, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res131
  · exact res259
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3 : Imp [] 3 11 := imp_okE (e:=(3,11)) (E:=[]) (Q:=refs3) (Or.inl rfl) (by decide +kernel) refs3ok
def refs213 : List (Nat × Nat) := []
theorem refs213ok : ∀ e∈refs213, Imp [] e.1 e.2 := by
  simp [refs213]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res213 : Imp [] 213 7 := imp_okE (e:=(213,7)) (E:=[]) (Q:=refs213) (Or.inl rfl) (by decide +kernel) refs213ok
def refs149 : List (Nat × Nat) := [(213, 7)]
theorem refs149ok : ∀ e∈refs149, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs149,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res213
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res149 : Imp [] 149 7 := imp_okE (e:=(149,7)) (E:=[]) (Q:=refs149) (Or.inl rfl) (by decide +kernel) refs149ok
def refs665 : List (Nat × Nat) := []
theorem refs665ok : ∀ e∈refs665, Imp [] e.1 e.2 := by
  simp [refs665]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res665 : Imp [] 665 7 := imp_okE (e:=(665,7)) (E:=[]) (Q:=refs665) (Or.inl rfl) (by decide +kernel) refs665ok
def refs153 : List (Nat × Nat) := [(665, 7)]
theorem refs153ok : ∀ e∈refs153, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs153,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res665
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res153 : Imp [] 153 8 := imp_okE (e:=(153,8)) (E:=[]) (Q:=refs153) (Or.inl rfl) (by decide +kernel) refs153ok
def refs2257 : List (Nat × Nat) := []
theorem refs2257ok : ∀ e∈refs2257, Imp [] e.1 e.2 := by
  simp [refs2257]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2257 : Imp [] 2257 7 := imp_okE (e:=(2257,7)) (E:=[]) (Q:=refs2257) (Or.inl rfl) (by decide +kernel) refs2257ok
def refs209 : List (Nat × Nat) := [(213, 7), (2257, 7)]
theorem refs209ok : ∀ e∈refs209, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs209,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res213
  · exact res2257
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res209 : Imp [] 209 8 := imp_okE (e:=(209,8)) (E:=[]) (Q:=refs209) (Or.inl rfl) (by decide +kernel) refs209ok
def refs657 : List (Nat × Nat) := [(659, 7)]
theorem refs657ok : ∀ e∈refs657, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs657,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res659
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res657 : Imp [] 657 8 := imp_okE (e:=(657,8)) (E:=[]) (Q:=refs657) (Or.inl rfl) (by decide +kernel) refs657ok
def refs3217 : List (Nat × Nat) := []
theorem refs3217ok : ∀ e∈refs3217, Imp [] e.1 e.2 := by
  simp [refs3217]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3217 : Imp [] 3217 7 := imp_okE (e:=(3217,7)) (E:=[]) (Q:=refs3217) (Or.inl rfl) (by decide +kernel) refs3217ok
def refs1169 : List (Nat × Nat) := [(3217, 7)]
theorem refs1169ok : ∀ e∈refs1169, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1169,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3217
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1169 : Imp [] 1169 8 := imp_okE (e:=(1169,8)) (E:=[]) (Q:=refs1169) (Or.inl rfl) (by decide +kernel) refs1169ok
def refs2261 : List (Nat × Nat) := []
theorem refs2261ok : ∀ e∈refs2261, Imp [] e.1 e.2 := by
  simp [refs2261]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2261 : Imp [] 2261 6 := imp_okE (e:=(2261,6)) (E:=[]) (Q:=refs2261) (Or.inl rfl) (by decide +kernel) refs2261ok
def refs2451 : List (Nat × Nat) := []
theorem refs2451ok : ∀ e∈refs2451, Imp [] e.1 e.2 := by
  simp [refs2451]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2451 : Imp [] 2451 6 := imp_okE (e:=(2451,6)) (E:=[]) (Q:=refs2451) (Or.inl rfl) (by decide +kernel) refs2451ok
def refs2197 : List (Nat × Nat) := [(2261, 6)]
theorem refs2197ok : ∀ e∈refs2197, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2197,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2261
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2197 : Imp [] 2197 7 := imp_okE (e:=(2197,7)) (E:=[]) (Q:=refs2197) (Or.inl rfl) (by decide +kernel) refs2197ok
def refs2201 : List (Nat × Nat) := []
theorem refs2201ok : ∀ e∈refs2201, Imp [] e.1 e.2 := by
  simp [refs2201]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2201 : Imp [] 2201 7 := imp_okE (e:=(2201,7)) (E:=[]) (Q:=refs2201) (Or.inl rfl) (by decide +kernel) refs2201ok
def refs2225 : List (Nat × Nat) := []
theorem refs2225ok : ∀ e∈refs2225, Imp [] e.1 e.2 := by
  simp [refs2225]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2225 : Imp [] 2225 7 := imp_okE (e:=(2225,7)) (E:=[]) (Q:=refs2225) (Or.inl rfl) (by decide +kernel) refs2225ok
def refs2705 : List (Nat × Nat) := []
theorem refs2705ok : ∀ e∈refs2705, Imp [] e.1 e.2 := by
  simp [refs2705]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2705 : Imp [] 2705 7 := imp_okE (e:=(2705,7)) (E:=[]) (Q:=refs2705) (Or.inl rfl) (by decide +kernel) refs2705ok
def refs2193 : List (Nat × Nat) := [(2261, 6), (2451, 6), (2197, 7), (2201, 7), (2225, 7), (2257, 7), (2705, 7), (3217, 7)]
theorem refs2193ok : ∀ e∈refs2193, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2193,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2261
  · exact res2451
  · exact res2197
  · exact res2201
  · exact res2225
  · exact res2257
  · exact res2705
  · exact res3217
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2193 : Imp [] 2193 9 := imp_okE (e:=(2193,9)) (E:=[]) (Q:=refs2193) (Or.inl rfl) (by decide +kernel) refs2193ok
def refs145 : List (Nat × Nat) := [(149, 7), (213, 7), (403, 7), (153, 8), (209, 8), (657, 8), (1169, 8), (2193, 9)]
theorem refs145ok : ∀ e∈refs145, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs145,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res149
  · exact res213
  · exact res403
  · exact res153
  · exact res209
  · exact res657
  · exact res1169
  · exact res2193
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res145 : Imp [] 145 10 := imp_okE (e:=(145,10)) (E:=[]) (Q:=refs145) (Or.inl rfl) (by decide +kernel) refs145ok
def refs2069 : List (Nat × Nat) := [(2197, 7)]
theorem refs2069ok : ∀ e∈refs2069, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2069,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2197
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2069 : Imp [] 2069 8 := imp_okE (e:=(2069,8)) (E:=[]) (Q:=refs2069) (Or.inl rfl) (by decide +kernel) refs2069ok
def refs2129 : List (Nat × Nat) := []
theorem refs2129ok : ∀ e∈refs2129, Imp [] e.1 e.2 := by
  simp [refs2129]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2129 : Imp [] 2129 8 := imp_okE (e:=(2129,8)) (E:=[]) (Q:=refs2129) (Or.inl rfl) (by decide +kernel) refs2129ok
def refs2579 : List (Nat × Nat) := []
theorem refs2579ok : ∀ e∈refs2579, Imp [] e.1 e.2 := by
  simp [refs2579]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2579 : Imp [] 2579 7 := imp_okE (e:=(2579,7)) (E:=[]) (Q:=refs2579) (Or.inl rfl) (by decide +kernel) refs2579ok
def refs2577 : List (Nat × Nat) := [(2579, 7), (2705, 7)]
theorem refs2577ok : ∀ e∈refs2577, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2577,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2579
  · exact res2705
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2577 : Imp [] 2577 8 := imp_okE (e:=(2577,8)) (E:=[]) (Q:=refs2577) (Or.inl rfl) (by decide +kernel) refs2577ok
def refs2065 : List (Nat × Nat) := [(2069, 8), (2129, 8), (2577, 8), (2193, 9)]
theorem refs2065ok : ∀ e∈refs2065, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2065,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2069
  · exact res2129
  · exact res2577
  · exact res2193
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2065 : Imp [] 2065 10 := imp_okE (e:=(2065,10)) (E:=[]) (Q:=refs2065) (Or.inl rfl) (by decide +kernel) refs2065ok
def refs17 : List (Nat × Nat) := [(145, 10), (2065, 10)]
theorem refs17ok : ∀ e∈refs17, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res145
  · exact res2065
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res17 : Imp [] 17 11 := imp_okE (e:=(17,11)) (E:=[]) (Q:=refs17) (Or.inl rfl) (by decide +kernel) refs17ok
def refs602 : List (Nat × Nat) := []
theorem refs602ok : ∀ e∈refs602, Imp [] e.1 e.2 := by
  simp [refs602]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res602 : Imp [] 602 7 := imp_okE (e:=(602,7)) (E:=[]) (Q:=refs602) (Or.inl rfl) (by decide +kernel) refs602ok
def refs90 : List (Nat × Nat) := [(602, 7)]
theorem refs90ok : ∀ e∈refs90, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs90,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res602
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res90 : Imp [] 90 8 := imp_okE (e:=(90,8)) (E:=[]) (Q:=refs90) (Or.inl rfl) (by decide +kernel) refs90ok
def refs370 : List (Nat × Nat) := []
theorem refs370ok : ∀ e∈refs370, Imp [] e.1 e.2 := by
  simp [refs370]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res370 : Imp [] 370 7 := imp_okE (e:=(370,7)) (E:=[]) (Q:=refs370) (Or.inl rfl) (by decide +kernel) refs370ok
def refs114 : List (Nat × Nat) := [(370, 7)]
theorem refs114ok : ∀ e∈refs114, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs114,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res370
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res114 : Imp [] 114 8 := imp_okE (e:=(114,8)) (E:=[]) (Q:=refs114) (Or.inl rfl) (by decide +kernel) refs114ok
def refs2258 : List (Nat × Nat) := []
theorem refs2258ok : ∀ e∈refs2258, Imp [] e.1 e.2 := by
  simp [refs2258]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2258 : Imp [] 2258 7 := imp_okE (e:=(2258,7)) (E:=[]) (Q:=refs2258) (Or.inl rfl) (by decide +kernel) refs2258ok
def refs210 : List (Nat × Nat) := [(2258, 7)]
theorem refs210ok : ∀ e∈refs210, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs210,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2258
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res210 : Imp [] 210 8 := imp_okE (e:=(210,8)) (E:=[]) (Q:=refs210) (Or.inl rfl) (by decide +kernel) refs210ok
def refs2138 : List (Nat × Nat) := []
theorem refs2138ok : ∀ e∈refs2138, Imp [] e.1 e.2 := by
  simp [refs2138]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2138 : Imp [] 2138 6 := imp_okE (e:=(2138,6)) (E:=[]) (Q:=refs2138) (Or.inl rfl) (by decide +kernel) refs2138ok
def refs2162 : List (Nat × Nat) := []
theorem refs2162ok : ∀ e∈refs2162, Imp [] e.1 e.2 := by
  simp [refs2162]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2162 : Imp [] 2162 7 := imp_okE (e:=(2162,7)) (E:=[]) (Q:=refs2162) (Or.inl rfl) (by decide +kernel) refs2162ok
def refs2642 : List (Nat × Nat) := []
theorem refs2642ok : ∀ e∈refs2642, Imp [] e.1 e.2 := by
  simp [refs2642]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2642 : Imp [] 2642 8 := imp_okE (e:=(2642,8)) (E:=[]) (Q:=refs2642) (Or.inl rfl) (by decide +kernel) refs2642ok
def refs2130 : List (Nat × Nat) := [(2138, 6), (2162, 7), (2258, 7), (2642, 8)]
theorem refs2130ok : ∀ e∈refs2130, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2130,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2138
  · exact res2162
  · exact res2258
  · exact res2642
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2130 : Imp [] 2130 9 := imp_okE (e:=(2130,9)) (E:=[]) (Q:=refs2130) (Or.inl rfl) (by decide +kernel) refs2130ok
def refs82 : List (Nat × Nat) := [(90, 8), (114, 8), (210, 8), (2130, 9)]
theorem refs82ok : ∀ e∈refs82, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs82,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res90
  · exact res114
  · exact res210
  · exact res2130
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res82 : Imp [] 82 10 := imp_okE (e:=(82,10)) (E:=[]) (Q:=refs82) (Or.inl rfl) (by decide +kernel) refs82ok
def refs434 : List (Nat × Nat) := []
theorem refs434ok : ∀ e∈refs434, Imp [] e.1 e.2 := by
  simp [refs434]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res434 : Imp [] 434 7 := imp_okE (e:=(434,7)) (E:=[]) (Q:=refs434) (Or.inl rfl) (by decide +kernel) refs434ok
def refs666 : List (Nat × Nat) := []
theorem refs666ok : ∀ e∈refs666, Imp [] e.1 e.2 := by
  simp [refs666]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res666 : Imp [] 666 7 := imp_okE (e:=(666,7)) (E:=[]) (Q:=refs666) (Or.inl rfl) (by decide +kernel) refs666ok
def refs154 : List (Nat × Nat) := [(666, 7)]
theorem refs154ok : ∀ e∈refs154, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs154,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res666
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res154 : Imp [] 154 8 := imp_okE (e:=(154,8)) (E:=[]) (Q:=refs154) (Or.inl rfl) (by decide +kernel) refs154ok
def refs178 : List (Nat × Nat) := [(434, 7)]
theorem refs178ok : ∀ e∈refs178, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs178,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res434
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res178 : Imp [] 178 7 := imp_okE (e:=(178,7)) (E:=[]) (Q:=refs178) (Or.inl rfl) (by decide +kernel) refs178ok
def refs658 : List (Nat × Nat) := [(659, 7), (666, 7)]
theorem refs658ok : ∀ e∈refs658, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs658,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res659
  · exact res666
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res658 : Imp [] 658 8 := imp_okE (e:=(658,8)) (E:=[]) (Q:=refs658) (Or.inl rfl) (by decide +kernel) refs658ok
def refs1202 : List (Nat × Nat) := []
theorem refs1202ok : ∀ e∈refs1202, Imp [] e.1 e.2 := by
  simp [refs1202]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1202 : Imp [] 1202 7 := imp_okE (e:=(1202,7)) (E:=[]) (Q:=refs1202) (Or.inl rfl) (by decide +kernel) refs1202ok
def refs3218 : List (Nat × Nat) := []
theorem refs3218ok : ∀ e∈refs3218, Imp [] e.1 e.2 := by
  simp [refs3218]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3218 : Imp [] 3218 7 := imp_okE (e:=(3218,7)) (E:=[]) (Q:=refs3218) (Or.inl rfl) (by decide +kernel) refs3218ok
def refs1170 : List (Nat × Nat) := [(1202, 7), (3218, 7)]
theorem refs1170ok : ∀ e∈refs1170, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1170,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1202
  · exact res3218
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1170 : Imp [] 1170 8 := imp_okE (e:=(1170,8)) (E:=[]) (Q:=refs1170) (Or.inl rfl) (by decide +kernel) refs1170ok
def refs2262 : List (Nat × Nat) := []
theorem refs2262ok : ∀ e∈refs2262, Imp [] e.1 e.2 := by
  simp [refs2262]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2262 : Imp [] 2262 6 := imp_okE (e:=(2262,6)) (E:=[]) (Q:=refs2262) (Or.inl rfl) (by decide +kernel) refs2262ok
def refs2198 : List (Nat × Nat) := [(2262, 6)]
theorem refs2198ok : ∀ e∈refs2198, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2198,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2262
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2198 : Imp [] 2198 7 := imp_okE (e:=(2198,7)) (E:=[]) (Q:=refs2198) (Or.inl rfl) (by decide +kernel) refs2198ok
def refs2202 : List (Nat × Nat) := []
theorem refs2202ok : ∀ e∈refs2202, Imp [] e.1 e.2 := by
  simp [refs2202]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2202 : Imp [] 2202 7 := imp_okE (e:=(2202,7)) (E:=[]) (Q:=refs2202) (Or.inl rfl) (by decide +kernel) refs2202ok
def refs2226 : List (Nat × Nat) := []
theorem refs2226ok : ∀ e∈refs2226, Imp [] e.1 e.2 := by
  simp [refs2226]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2226 : Imp [] 2226 7 := imp_okE (e:=(2226,7)) (E:=[]) (Q:=refs2226) (Or.inl rfl) (by decide +kernel) refs2226ok
def refs2706 : List (Nat × Nat) := []
theorem refs2706ok : ∀ e∈refs2706, Imp [] e.1 e.2 := by
  simp [refs2706]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2706 : Imp [] 2706 7 := imp_okE (e:=(2706,7)) (E:=[]) (Q:=refs2706) (Or.inl rfl) (by decide +kernel) refs2706ok
def refs2194 : List (Nat × Nat) := [(2262, 6), (2451, 6), (2198, 7), (2202, 7), (2226, 7), (2258, 7), (2706, 7), (3218, 7)]
theorem refs2194ok : ∀ e∈refs2194, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2194,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2262
  · exact res2451
  · exact res2198
  · exact res2202
  · exact res2226
  · exact res2258
  · exact res2706
  · exact res3218
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2194 : Imp [] 2194 9 := imp_okE (e:=(2194,9)) (E:=[]) (Q:=refs2194) (Or.inl rfl) (by decide +kernel) refs2194ok
def refs146 : List (Nat × Nat) := [(178, 7), (403, 7), (434, 7), (154, 8), (210, 8), (658, 8), (1170, 8), (2194, 9)]
theorem refs146ok : ∀ e∈refs146, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs146,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res178
  · exact res403
  · exact res434
  · exact res154
  · exact res210
  · exact res658
  · exact res1170
  · exact res2194
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res146 : Imp [] 146 10 := imp_okE (e:=(146,10)) (E:=[]) (Q:=refs146) (Or.inl rfl) (by decide +kernel) refs146ok
def refs18 : List (Nat × Nat) := [(82, 10), (146, 10)]
theorem refs18ok : ∀ e∈refs18, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res82
  · exact res146
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res18 : Imp [] 18 11 := imp_okE (e:=(18,11)) (E:=[]) (Q:=refs18) (Or.inl rfl) (by decide +kernel) refs18ok
def refs1074 : List (Nat × Nat) := [(1202, 7)]
theorem refs1074ok : ∀ e∈refs1074, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1074,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1202
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1074 : Imp [] 1074 8 := imp_okE (e:=(1074,8)) (E:=[]) (Q:=refs1074) (Or.inl rfl) (by decide +kernel) refs1074ok
def refs1042 : List (Nat × Nat) := [(1074, 8), (1170, 8)]
theorem refs1042ok : ∀ e∈refs1042, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1042,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1074
  · exact res1170
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1042 : Imp [] 1042 9 := imp_okE (e:=(1042,9)) (E:=[]) (Q:=refs1042) (Or.inl rfl) (by decide +kernel) refs1042ok
def refs1186 : List (Nat × Nat) := [(1202, 7)]
theorem refs1186ok : ∀ e∈refs1186, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1186,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1202
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1186 : Imp [] 1186 8 := imp_okE (e:=(1186,8)) (E:=[]) (Q:=refs1186) (Or.inl rfl) (by decide +kernel) refs1186ok
def refs1058 : List (Nat × Nat) := [(1074, 8), (1186, 8)]
theorem refs1058ok : ∀ e∈refs1058, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1058,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1074
  · exact res1186
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1058 : Imp [] 1058 9 := imp_okE (e:=(1058,9)) (E:=[]) (Q:=refs1058) (Or.inl rfl) (by decide +kernel) refs1058ok
def refs1026 : List (Nat × Nat) := [(1042, 9), (1058, 9)]
theorem refs1026ok : ∀ e∈refs1026, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1026,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1042
  · exact res1058
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1026 : Imp [] 1026 10 := imp_okE (e:=(1026,10)) (E:=[]) (Q:=refs1026) (Or.inl rfl) (by decide +kernel) refs1026ok
def refs1024 : List (Nat × Nat) := [(1026, 10)]
theorem refs1024ok : ∀ e∈refs1024, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1024,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res1026
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1024 : Imp [] 1024 10 := imp_okE (e:=(1024,10)) (E:=[]) (Q:=refs1024) (Or.inl rfl) (by decide +kernel) refs1024ok
def refs405 : List (Nat × Nat) := []
theorem refs405ok : ∀ e∈refs405, Imp [] e.1 e.2 := by
  simp [refs405]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res405 : Imp [] 405 7 := imp_okE (e:=(405,7)) (E:=[]) (Q:=refs405) (Or.inl rfl) (by decide +kernel) refs405ok
def refs436 : List (Nat × Nat) := []
theorem refs436ok : ∀ e∈refs436, Imp [] e.1 e.2 := by
  simp [refs436]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res436 : Imp [] 436 7 := imp_okE (e:=(436,7)) (E:=[]) (Q:=refs436) (Or.inl rfl) (by decide +kernel) refs436ok
def refs661 : List (Nat × Nat) := []
theorem refs661ok : ∀ e∈refs661, Imp [] e.1 e.2 := by
  simp [refs661]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res661 : Imp [] 661 7 := imp_okE (e:=(661,7)) (E:=[]) (Q:=refs661) (Or.inl rfl) (by decide +kernel) refs661ok
def refs1172 : List (Nat × Nat) := []
theorem refs1172ok : ∀ e∈refs1172, Imp [] e.1 e.2 := by
  simp [refs1172]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1172 : Imp [] 1172 6 := imp_okE (e:=(1172,6)) (E:=[]) (Q:=refs1172) (Or.inl rfl) (by decide +kernel) refs1172ok
def refs2204 : List (Nat × Nat) := []
theorem refs2204ok : ∀ e∈refs2204, Imp [] e.1 e.2 := by
  simp [refs2204]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2204 : Imp [] 2204 7 := imp_okE (e:=(2204,7)) (E:=[]) (Q:=refs2204) (Or.inl rfl) (by decide +kernel) refs2204ok
def refs2228 : List (Nat × Nat) := []
theorem refs2228ok : ∀ e∈refs2228, Imp [] e.1 e.2 := by
  simp [refs2228]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2228 : Imp [] 2228 7 := imp_okE (e:=(2228,7)) (E:=[]) (Q:=refs2228) (Or.inl rfl) (by decide +kernel) refs2228ok
def refs2196 : List (Nat × Nat) := [(2197, 7), (2198, 7), (2204, 7), (2228, 7)]
theorem refs2196ok : ∀ e∈refs2196, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2196,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2197
  · exact res2198
  · exact res2204
  · exact res2228
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2196 : Imp [] 2196 9 := imp_okE (e:=(2196,9)) (E:=[]) (Q:=refs2196) (Or.inl rfl) (by decide +kernel) refs2196ok
def refs148 : List (Nat × Nat) := [(1172, 6), (149, 7), (213, 7), (405, 7), (436, 7), (661, 7), (2197, 7), (2196, 9)]
theorem refs148ok : ∀ e∈refs148, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs148,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1172
  · exact res149
  · exact res213
  · exact res405
  · exact res436
  · exact res661
  · exact res2197
  · exact res2196
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res148 : Imp [] 148 10 := imp_okE (e:=(148,10)) (E:=[]) (Q:=refs148) (Or.inl rfl) (by decide +kernel) refs148ok
def refs2389 : List (Nat × Nat) := []
theorem refs2389ok : ∀ e∈refs2389, Imp [] e.1 e.2 := by
  simp [refs2389]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2389 : Imp [] 2389 6 := imp_okE (e:=(2389,6)) (E:=[]) (Q:=refs2389) (Or.inl rfl) (by decide +kernel) refs2389ok
def refs2140 : List (Nat × Nat) := []
theorem refs2140ok : ∀ e∈refs2140, Imp [] e.1 e.2 := by
  simp [refs2140]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2140 : Imp [] 2140 7 := imp_okE (e:=(2140,7)) (E:=[]) (Q:=refs2140) (Or.inl rfl) (by decide +kernel) refs2140ok
def refs2164 : List (Nat × Nat) := []
theorem refs2164ok : ∀ e∈refs2164, Imp [] e.1 e.2 := by
  simp [refs2164]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2164 : Imp [] 2164 7 := imp_okE (e:=(2164,7)) (E:=[]) (Q:=refs2164) (Or.inl rfl) (by decide +kernel) refs2164ok
def refs2260 : List (Nat × Nat) := [(2261, 6), (2262, 6)]
theorem refs2260ok : ∀ e∈refs2260, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2260,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2261
  · exact res2262
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2260 : Imp [] 2260 7 := imp_okE (e:=(2260,7)) (E:=[]) (Q:=refs2260) (Or.inl rfl) (by decide +kernel) refs2260ok
def refs2388 : List (Nat × Nat) := [(2389, 6)]
theorem refs2388ok : ∀ e∈refs2388, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2388,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2389
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2388 : Imp [] 2388 7 := imp_okE (e:=(2388,7)) (E:=[]) (Q:=refs2388) (Or.inl rfl) (by decide +kernel) refs2388ok
def refs2644 : List (Nat × Nat) := []
theorem refs2644ok : ∀ e∈refs2644, Imp [] e.1 e.2 := by
  simp [refs2644]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2644 : Imp [] 2644 7 := imp_okE (e:=(2644,7)) (E:=[]) (Q:=refs2644) (Or.inl rfl) (by decide +kernel) refs2644ok
def refs2132 : List (Nat × Nat) := [(2261, 6), (2262, 6), (2389, 6), (2140, 7), (2164, 7), (2260, 7), (2388, 7), (2644, 7)]
theorem refs2132ok : ∀ e∈refs2132, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2132,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2261
  · exact res2262
  · exact res2389
  · exact res2140
  · exact res2164
  · exact res2260
  · exact res2388
  · exact res2644
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2132 : Imp [] 2132 9 := imp_okE (e:=(2132,9)) (E:=[]) (Q:=refs2132) (Or.inl rfl) (by decide +kernel) refs2132ok
def refs2068 : List (Nat × Nat) := [(2132, 9), (2196, 9)]
theorem refs2068ok : ∀ e∈refs2068, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2068,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2132
  · exact res2196
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2068 : Imp [] 2068 10 := imp_okE (e:=(2068,10)) (E:=[]) (Q:=refs2068) (Or.inl rfl) (by decide +kernel) refs2068ok
def refs20 : List (Nat × Nat) := [(148, 10), (2068, 10)]
theorem refs20ok : ∀ e∈refs20, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res148
  · exact res2068
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res20 : Imp [] 20 11 := imp_okE (e:=(20,11)) (E:=[]) (Q:=refs20) (Or.inl rfl) (by decide +kernel) refs20ok
def refs421 : List (Nat × Nat) := []
theorem refs421ok : ∀ e∈refs421, Imp [] e.1 e.2 := by
  simp [refs421]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res421 : Imp [] 421 7 := imp_okE (e:=(421,7)) (E:=[]) (Q:=refs421) (Or.inl rfl) (by decide +kernel) refs421ok
def refs422 : List (Nat × Nat) := []
theorem refs422ok : ∀ e∈refs422, Imp [] e.1 e.2 := by
  simp [refs422]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res422 : Imp [] 422 7 := imp_okE (e:=(422,7)) (E:=[]) (Q:=refs422) (Or.inl rfl) (by decide +kernel) refs422ok
def refs428 : List (Nat × Nat) := []
theorem refs428ok : ∀ e∈refs428, Imp [] e.1 e.2 := by
  simp [refs428]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res428 : Imp [] 428 7 := imp_okE (e:=(428,7)) (E:=[]) (Q:=refs428) (Or.inl rfl) (by decide +kernel) refs428ok
def refs484 : List (Nat × Nat) := []
theorem refs484ok : ∀ e∈refs484, Imp [] e.1 e.2 := by
  simp [refs484]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res484 : Imp [] 484 7 := imp_okE (e:=(484,7)) (E:=[]) (Q:=refs484) (Or.inl rfl) (by decide +kernel) refs484ok
def refs165 : List (Nat × Nat) := [(421, 7)]
theorem refs165ok : ∀ e∈refs165, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs165,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res421
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res165 : Imp [] 165 8 := imp_okE (e:=(165,8)) (E:=[]) (Q:=refs165) (Or.inl rfl) (by decide +kernel) refs165ok
def refs420 : List (Nat × Nat) := [(421, 7), (422, 7), (428, 7), (436, 7)]
theorem refs420ok : ∀ e∈refs420, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs420,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res421
  · exact res422
  · exact res428
  · exact res436
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res420 : Imp [] 420 9 := imp_okE (e:=(420,9)) (E:=[]) (Q:=refs420) (Or.inl rfl) (by decide +kernel) refs420ok
def refs2213 : List (Nat × Nat) := []
theorem refs2213ok : ∀ e∈refs2213, Imp [] e.1 e.2 := by
  simp [refs2213]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2213 : Imp [] 2213 7 := imp_okE (e:=(2213,7)) (E:=[]) (Q:=refs2213) (Or.inl rfl) (by decide +kernel) refs2213ok
def refs2214 : List (Nat × Nat) := []
theorem refs2214ok : ∀ e∈refs2214, Imp [] e.1 e.2 := by
  simp [refs2214]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2214 : Imp [] 2214 7 := imp_okE (e:=(2214,7)) (E:=[]) (Q:=refs2214) (Or.inl rfl) (by decide +kernel) refs2214ok
def refs2220 : List (Nat × Nat) := []
theorem refs2220ok : ∀ e∈refs2220, Imp [] e.1 e.2 := by
  simp [refs2220]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2220 : Imp [] 2220 7 := imp_okE (e:=(2220,7)) (E:=[]) (Q:=refs2220) (Or.inl rfl) (by decide +kernel) refs2220ok
def refs2212 : List (Nat × Nat) := [(2213, 7), (2214, 7), (2220, 7), (2228, 7)]
theorem refs2212ok : ∀ e∈refs2212, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2212,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2213
  · exact res2214
  · exact res2220
  · exact res2228
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2212 : Imp [] 2212 9 := imp_okE (e:=(2212,9)) (E:=[]) (Q:=refs2212) (Or.inl rfl) (by decide +kernel) refs2212ok
def refs164 : List (Nat × Nat) := [(421, 7), (422, 7), (428, 7), (436, 7), (484, 7), (165, 8), (420, 9), (2212, 9)]
theorem refs164ok : ∀ e∈refs164, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs164,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res421
  · exact res422
  · exact res428
  · exact res436
  · exact res484
  · exact res165
  · exact res420
  · exact res2212
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res164_p0 : okS refs164 164 9 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res164_p1 : okS refs164 164 9 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res164_p2 : okS refs164 164 9 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfe0000000000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res164 : Imp [] 164 10 := by
  apply imp_run [(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfe0000000000000) 60) 0x0) 60) 0x0),0)] refs164ok (by decide +kernel)
  change ([(0,FF,1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),1),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfe0000000000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs164 164 9) = true
  simp only [List.all_cons,List.all_nil,res164_p0,res164_p1,res164_p2] <;> rfl
def refs485 : List (Nat × Nat) := []
theorem refs485ok : ∀ e∈refs485, Imp [] e.1 e.2 := by
  simp [refs485]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res485 : Imp [] 485 6 := imp_okE (e:=(485,6)) (E:=[]) (Q:=refs485) (Or.inl rfl) (by decide +kernel) refs485ok
def refs486 : List (Nat × Nat) := []
theorem refs486ok : ∀ e∈refs486, Imp [] e.1 e.2 := by
  simp [refs486]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res486 : Imp [] 486 6 := imp_okE (e:=(486,6)) (E:=[]) (Q:=refs486) (Or.inl rfl) (by decide +kernel) refs486ok
def refs870 : List (Nat × Nat) := []
theorem refs870ok : ∀ e∈refs870, Imp [] e.1 e.2 := by
  simp [refs870]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res870 : Imp [] 870 6 := imp_okE (e:=(870,6)) (E:=[]) (Q:=refs870) (Or.inl rfl) (by decide +kernel) refs870ok
def refs364 : List (Nat × Nat) := []
theorem refs364ok : ∀ e∈refs364, Imp [] e.1 e.2 := by
  simp [refs364]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res364 : Imp [] 364 7 := imp_okE (e:=(364,7)) (E:=[]) (Q:=refs364) (Or.inl rfl) (by decide +kernel) refs364ok
def refs372 : List (Nat × Nat) := []
theorem refs372ok : ∀ e∈refs372, Imp [] e.1 e.2 := by
  simp [refs372]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res372 : Imp [] 372 7 := imp_okE (e:=(372,7)) (E:=[]) (Q:=refs372) (Or.inl rfl) (by decide +kernel) refs372ok
def refs868 : List (Nat × Nat) := [(870, 6)]
theorem refs868ok : ∀ e∈refs868, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs868,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res870
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res868 : Imp [] 868 7 := imp_okE (e:=(868,7)) (E:=[]) (Q:=refs868) (Or.inl rfl) (by decide +kernel) refs868ok
def refs2404 : List (Nat × Nat) := []
theorem refs2404ok : ∀ e∈refs2404, Imp [] e.1 e.2 := by
  simp [refs2404]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2404 : Imp [] 2404 7 := imp_okE (e:=(2404,7)) (E:=[]) (Q:=refs2404) (Or.inl rfl) (by decide +kernel) refs2404ok
def refs356 : List (Nat × Nat) := [(485, 6), (486, 6), (870, 6), (364, 7), (372, 7), (484, 7), (868, 7), (2404, 7)]
theorem refs356ok : ∀ e∈refs356, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs356,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res485
  · exact res486
  · exact res870
  · exact res364
  · exact res372
  · exact res484
  · exact res868
  · exact res2404
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res356 : Imp [] 356 9 := imp_okE (e:=(356,9)) (E:=[]) (Q:=refs356) (Or.inl rfl) (by decide +kernel) refs356ok
def refs292 : List (Nat × Nat) := [(356, 9), (420, 9)]
theorem refs292ok : ∀ e∈refs292, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs292,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res356
  · exact res420
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res292 : Imp [] 292 10 := imp_okE (e:=(292,10)) (E:=[]) (Q:=refs292) (Or.inl rfl) (by decide +kernel) refs292ok
def refs36 : List (Nat × Nat) := [(164, 10), (292, 10)]
theorem refs36ok : ∀ e∈refs36, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs36,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res164
  · exact res292
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res36 : Imp [] 36 11 := imp_okE (e:=(36,11)) (E:=[]) (Q:=refs36) (Or.inl rfl) (by decide +kernel) refs36ok
def refs4 : List (Nat × Nat) := [(20, 11), (36, 11)]
theorem refs4ok : ∀ e∈refs4, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res20
  · exact res36
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res4 : Imp [] 4 12 := imp_okE (e:=(4,12)) (E:=[]) (Q:=refs4) (Or.inl rfl) (by decide +kernel) refs4ok
def refs601 : List (Nat × Nat) := []
theorem refs601ok : ∀ e∈refs601, Imp [] e.1 e.2 := by
  simp [refs601]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res601 : Imp [] 601 7 := imp_okE (e:=(601,7)) (E:=[]) (Q:=refs601) (Or.inl rfl) (by decide +kernel) refs601ok
def refs89 : List (Nat × Nat) := [(601, 7)]
theorem refs89ok : ∀ e∈refs89, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs89,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res601
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res89 : Imp [] 89 8 := imp_okE (e:=(89,8)) (E:=[]) (Q:=refs89) (Or.inl rfl) (by decide +kernel) refs89ok
def refs81 : List (Nat × Nat) := [(213, 7), (89, 8), (209, 8), (2129, 8)]
theorem refs81ok : ∀ e∈refs81, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs81,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res213
  · exact res89
  · exact res209
  · exact res2129
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res81 : Imp [] 81 9 := imp_okE (e:=(81,9)) (E:=[]) (Q:=refs81) (Or.inl rfl) (by decide +kernel) refs81ok
def refs2137 : List (Nat × Nat) := []
theorem refs2137ok : ∀ e∈refs2137, Imp [] e.1 e.2 := by
  simp [refs2137]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2137 : Imp [] 2137 7 := imp_okE (e:=(2137,7)) (E:=[]) (Q:=refs2137) (Or.inl rfl) (by decide +kernel) refs2137ok
def refs2121 : List (Nat × Nat) := [(2137, 7)]
theorem refs2121ok : ∀ e∈refs2121, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2137
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2121 : Imp [] 2121 8 := imp_okE (e:=(2121,8)) (E:=[]) (Q:=refs2121) (Or.inl rfl) (by decide +kernel) refs2121ok
def refs2113 : List (Nat × Nat) := [(2121, 8), (2129, 8)]
theorem refs2113ok : ∀ e∈refs2113, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2113,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2121
  · exact res2129
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2113 : Imp [] 2113 9 := imp_okE (e:=(2113,9)) (E:=[]) (Q:=refs2113) (Or.inl rfl) (by decide +kernel) refs2113ok
def refs205 : List (Nat × Nat) := []
theorem refs205ok : ∀ e∈refs205, Imp [] e.1 e.2 := by
  simp [refs205]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res205 : Imp [] 205 7 := imp_okE (e:=(205,7)) (E:=[]) (Q:=refs205) (Or.inl rfl) (by decide +kernel) refs205ok
def refs233 : List (Nat × Nat) := []
theorem refs233ok : ∀ e∈refs233, Imp [] e.1 e.2 := by
  simp [refs233]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res233 : Imp [] 233 7 := imp_okE (e:=(233,7)) (E:=[]) (Q:=refs233) (Or.inl rfl) (by decide +kernel) refs233ok
def refs587 : List (Nat × Nat) := []
theorem refs587ok : ∀ e∈refs587, Imp [] e.1 e.2 := by
  simp [refs587]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res587 : Imp [] 587 7 := imp_okE (e:=(587,7)) (E:=[]) (Q:=refs587) (Or.inl rfl) (by decide +kernel) refs587ok
def refs75 : List (Nat × Nat) := [(331, 7), (587, 7)]
theorem refs75ok : ∀ e∈refs75, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs75,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res331
  · exact res587
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res75 : Imp [] 75 7 := imp_okE (e:=(75,7)) (E:=[]) (Q:=refs75) (Or.inl rfl) (by decide +kernel) refs75ok
def refs201 : List (Nat × Nat) := [(205, 7), (233, 7)]
theorem refs201ok : ∀ e∈refs201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res205
  · exact res233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res201 : Imp [] 201 8 := imp_okE (e:=(201,8)) (E:=[]) (Q:=refs201) (Or.inl rfl) (by decide +kernel) refs201ok
def refs329 : List (Nat × Nat) := [(331, 7)]
theorem refs329ok : ∀ e∈refs329, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs329,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res331
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res329 : Imp [] 329 8 := imp_okE (e:=(329,8)) (E:=[]) (Q:=refs329) (Or.inl rfl) (by decide +kernel) refs329ok
def refs717 : List (Nat × Nat) := []
theorem refs717ok : ∀ e∈refs717, Imp [] e.1 e.2 := by
  simp [refs717]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res717 : Imp [] 717 6 := imp_okE (e:=(717,6)) (E:=[]) (Q:=refs717) (Or.inl rfl) (by decide +kernel) refs717ok
def refs745 : List (Nat × Nat) := []
theorem refs745ok : ∀ e∈refs745, Imp [] e.1 e.2 := by
  simp [refs745]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res745 : Imp [] 745 6 := imp_okE (e:=(745,6)) (E:=[]) (Q:=refs745) (Or.inl rfl) (by decide +kernel) refs745ok
def refs843 : List (Nat × Nat) := []
theorem refs843ok : ∀ e∈refs843, Imp [] e.1 e.2 := by
  simp [refs843]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res843 : Imp [] 843 6 := imp_okE (e:=(843,6)) (E:=[]) (Q:=refs843) (Or.inl rfl) (by decide +kernel) refs843ok
def refs713 : List (Nat × Nat) := [(717, 6), (745, 6)]
theorem refs713ok : ∀ e∈refs713, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs713,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res717
  · exact res745
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res713 : Imp [] 713 7 := imp_okE (e:=(713,7)) (E:=[]) (Q:=refs713) (Or.inl rfl) (by decide +kernel) refs713ok
def refs841 : List (Nat × Nat) := [(843, 6)]
theorem refs841ok : ∀ e∈refs841, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs841,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res843
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res841 : Imp [] 841 6 := imp_okE (e:=(841,6)) (E:=[]) (Q:=refs841) (Or.inl rfl) (by decide +kernel) refs841ok
def refs2633 : List (Nat × Nat) := []
theorem refs2633ok : ∀ e∈refs2633, Imp [] e.1 e.2 := by
  simp [refs2633]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2633 : Imp [] 2633 7 := imp_okE (e:=(2633,7)) (E:=[]) (Q:=refs2633) (Or.inl rfl) (by decide +kernel) refs2633ok
def refs585 : List (Nat × Nat) := [(717, 6), (745, 6), (841, 6), (843, 6), (587, 7), (601, 7), (713, 7), (2633, 7)]
theorem refs585ok : ∀ e∈refs585, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs585,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res717
  · exact res745
  · exact res841
  · exact res843
  · exact res587
  · exact res601
  · exact res713
  · exact res2633
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res585 : Imp [] 585 9 := imp_okE (e:=(585,9)) (E:=[]) (Q:=refs585) (Or.inl rfl) (by decide +kernel) refs585ok
def refs73 : List (Nat × Nat) := [(75, 7), (205, 7), (233, 7), (89, 8), (201, 8), (329, 8), (2121, 8), (585, 9)]
theorem refs73ok : ∀ e∈refs73, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs73,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res75
  · exact res205
  · exact res233
  · exact res89
  · exact res201
  · exact res329
  · exact res2121
  · exact res585
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res73 : Imp [] 73 10 := imp_okE (e:=(73,10)) (E:=[]) (Q:=refs73) (Or.inl rfl) (by decide +kernel) refs73ok
def refs453 : List (Nat × Nat) := [(455, 6), (485, 6)]
theorem refs453ok : ∀ e∈refs453, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs453,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res455
  · exact res485
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res453 : Imp [] 453 7 := imp_okE (e:=(453,7)) (E:=[]) (Q:=refs453) (Or.inl rfl) (by decide +kernel) refs453ok
def refs707 : List (Nat × Nat) := []
theorem refs707ok : ∀ e∈refs707, Imp [] e.1 e.2 := by
  simp [refs707]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res707 : Imp [] 707 7 := imp_okE (e:=(707,7)) (E:=[]) (Q:=refs707) (Or.inl rfl) (by decide +kernel) refs707ok
def refs709 : List (Nat × Nat) := []
theorem refs709ok : ∀ e∈refs709, Imp [] e.1 e.2 := by
  simp [refs709]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res709 : Imp [] 709 7 := imp_okE (e:=(709,7)) (E:=[]) (Q:=refs709) (Or.inl rfl) (by decide +kernel) refs709ok
def refs2245 : List (Nat × Nat) := [(2261, 6)]
theorem refs2245ok : ∀ e∈refs2245, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2245,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2261
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2245 : Imp [] 2245 7 := imp_okE (e:=(2245,7)) (E:=[]) (Q:=refs2245) (Or.inl rfl) (by decide +kernel) refs2245ok
def refs225 : List (Nat × Nat) := [(233, 7)]
theorem refs225ok : ∀ e∈refs225, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs225,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res225 : Imp [] 225 7 := imp_okE (e:=(225,7)) (E:=[]) (Q:=refs225) (Or.inl rfl) (by decide +kernel) refs225ok
def refs705 : List (Nat × Nat) := [(707, 7), (709, 7)]
theorem refs705ok : ∀ e∈refs705, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs705,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res707
  · exact res709
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res705 : Imp [] 705 8 := imp_okE (e:=(705,8)) (E:=[]) (Q:=refs705) (Or.inl rfl) (by decide +kernel) refs705ok
def refs2241 : List (Nat × Nat) := [(2245, 7), (2257, 7)]
theorem refs2241ok : ∀ e∈refs2241, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2241,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2245
  · exact res2257
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2241 : Imp [] 2241 8 := imp_okE (e:=(2241,8)) (E:=[]) (Q:=refs2241) (Or.inl rfl) (by decide +kernel) refs2241ok
def refs711 : List (Nat × Nat) := []
theorem refs711ok : ∀ e∈refs711, Imp [] e.1 e.2 := by
  simp [refs711]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res711 : Imp [] 711 6 := imp_okE (e:=(711,6)) (E:=[]) (Q:=refs711) (Or.inl rfl) (by decide +kernel) refs711ok
def refs197 : List (Nat × Nat) := [(455, 6), (485, 6), (711, 6), (205, 7), (213, 7), (453, 7), (709, 7), (2245, 7)]
theorem refs197ok : ∀ e∈refs197, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs197,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res455
  · exact res485
  · exact res711
  · exact res205
  · exact res213
  · exact res453
  · exact res709
  · exact res2245
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res197 : Imp [] 197 9 := imp_okE (e:=(197,9)) (E:=[]) (Q:=refs197) (Or.inl rfl) (by decide +kernel) refs197ok
def refs193 : List (Nat × Nat) := [(205, 7), (213, 7), (225, 7), (233, 7), (451, 7), (453, 7), (707, 7), (709, 7), (713, 7), (2245, 7), (2257, 7), (201, 8), (209, 8), (705, 8), (2241, 8), (197, 9)]
theorem refs193ok : ∀ e∈refs193, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs193,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res213
  · exact res225
  · exact res233
  · exact res451
  · exact res453
  · exact res707
  · exact res709
  · exact res713
  · exact res2245
  · exact res2257
  · exact res201
  · exact res209
  · exact res705
  · exact res2241
  · exact res197
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res193 : Imp [] 193 10 := imp_okE (e:=(193,10)) (E:=[]) (Q:=refs193) (Or.inl rfl) (by decide +kernel) refs193ok
def refs65 : List (Nat × Nat) := [(81, 9), (2113, 9), (73, 10), (193, 10)]
theorem refs65ok : ∀ e∈refs65, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs65,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res81
  · exact res2113
  · exact res73
  · exact res193
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res65 : Imp [] 65 11 := imp_okE (e:=(65,11)) (E:=[]) (Q:=refs65) (Or.inl rfl) (by decide +kernel) refs65ok
def refs362 : List (Nat × Nat) := []
theorem refs362ok : ∀ e∈refs362, Imp [] e.1 e.2 := by
  simp [refs362]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res362 : Imp [] 362 7 := imp_okE (e:=(362,7)) (E:=[]) (Q:=refs362) (Or.inl rfl) (by decide +kernel) refs362ok
def refs482 : List (Nat × Nat) := [(483, 6), (486, 6)]
theorem refs482ok : ∀ e∈refs482, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs482,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res483
  · exact res486
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res482 : Imp [] 482 7 := imp_okE (e:=(482,7)) (E:=[]) (Q:=refs482) (Or.inl rfl) (by decide +kernel) refs482ok
def refs866 : List (Nat × Nat) := [(870, 6)]
theorem refs866ok : ∀ e∈refs866, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs866,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res870
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res866 : Imp [] 866 7 := imp_okE (e:=(866,7)) (E:=[]) (Q:=refs866) (Or.inl rfl) (by decide +kernel) refs866ok
def refs2402 : List (Nat × Nat) := []
theorem refs2402ok : ∀ e∈refs2402, Imp [] e.1 e.2 := by
  simp [refs2402]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2402 : Imp [] 2402 7 := imp_okE (e:=(2402,7)) (E:=[]) (Q:=refs2402) (Or.inl rfl) (by decide +kernel) refs2402ok
def refs354 : List (Nat × Nat) := [(483, 6), (486, 6), (870, 6), (362, 7), (370, 7), (482, 7), (866, 7), (2402, 7)]
theorem refs354ok : ∀ e∈refs354, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs354,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res483
  · exact res486
  · exact res870
  · exact res362
  · exact res370
  · exact res482
  · exact res866
  · exact res2402
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res354 : Imp [] 354 9 := imp_okE (e:=(354,9)) (E:=[]) (Q:=refs354) (Or.inl rfl) (by decide +kernel) refs354ok
def refs618 : List (Nat × Nat) := []
theorem refs618ok : ∀ e∈refs618, Imp [] e.1 e.2 := by
  simp [refs618]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res618 : Imp [] 618 7 := imp_okE (e:=(618,7)) (E:=[]) (Q:=refs618) (Or.inl rfl) (by decide +kernel) refs618ok
def refs738 : List (Nat × Nat) := []
theorem refs738ok : ∀ e∈refs738, Imp [] e.1 e.2 := by
  simp [refs738]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res738 : Imp [] 738 7 := imp_okE (e:=(738,7)) (E:=[]) (Q:=refs738) (Or.inl rfl) (by decide +kernel) refs738ok
def refs2658 : List (Nat × Nat) := []
theorem refs2658ok : ∀ e∈refs2658, Imp [] e.1 e.2 := by
  simp [refs2658]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2658 : Imp [] 2658 8 := imp_okE (e:=(2658,8)) (E:=[]) (Q:=refs2658) (Or.inl rfl) (by decide +kernel) refs2658ok
def refs610 : List (Nat × Nat) := [(618, 7), (738, 7), (866, 7), (2658, 8)]
theorem refs610ok : ∀ e∈refs610, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs610,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res618
  · exact res738
  · exact res866
  · exact res2658
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res610 : Imp [] 610 9 := imp_okE (e:=(610,9)) (E:=[]) (Q:=refs610) (Or.inl rfl) (by decide +kernel) refs610ok
def refs98 : List (Nat × Nat) := [(354, 9), (610, 9)]
theorem refs98ok : ∀ e∈refs98, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs98,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res354
  · exact res610
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res98 : Imp [] 98 10 := imp_okE (e:=(98,10)) (E:=[]) (Q:=refs98) (Or.inl rfl) (by decide +kernel) refs98ok
def refs66 : List (Nat × Nat) := [(82, 10), (98, 10)]
theorem refs66ok : ∀ e∈refs66, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs66,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res82
  · exact res98
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res66 : Imp [] 66 11 := imp_okE (e:=(66,11)) (E:=[]) (Q:=refs66) (Or.inl rfl) (by decide +kernel) refs66ok
def refs64 : List (Nat × Nat) := [(65, 11), (66, 11)]
theorem refs64ok : ∀ e∈refs64, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs64,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res65
  · exact res66
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res64 : Imp [] 64 12 := imp_okE (e:=(64,12)) (E:=[]) (Q:=refs64) (Or.inl rfl) (by decide +kernel) refs64ok
def refs2066 : List (Nat × Nat) := [(2130, 9), (2194, 9)]
theorem refs2066ok : ∀ e∈refs2066, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2066,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2130
  · exact res2194
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2066 : Imp [] 2066 10 := imp_okE (e:=(2066,10)) (E:=[]) (Q:=refs2066) (Or.inl rfl) (by decide +kernel) refs2066ok
def refs2085 : List (Nat × Nat) := [(2213, 7)]
theorem refs2085ok : ∀ e∈refs2085, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2085,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2213
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2085 : Imp [] 2085 7 := imp_okE (e:=(2085,7)) (E:=[]) (Q:=refs2085) (Or.inl rfl) (by decide +kernel) refs2085ok
def refs2145 : List (Nat × Nat) := []
theorem refs2145ok : ∀ e∈refs2145, Imp [] e.1 e.2 := by
  simp [refs2145]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2145 : Imp [] 2145 7 := imp_okE (e:=(2145,7)) (E:=[]) (Q:=refs2145) (Or.inl rfl) (by decide +kernel) refs2145ok
def refs2593 : List (Nat × Nat) := []
theorem refs2593ok : ∀ e∈refs2593, Imp [] e.1 e.2 := by
  simp [refs2593]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2593 : Imp [] 2593 7 := imp_okE (e:=(2593,7)) (E:=[]) (Q:=refs2593) (Or.inl rfl) (by decide +kernel) refs2593ok
def refs2277 : List (Nat × Nat) := []
theorem refs2277ok : ∀ e∈refs2277, Imp [] e.1 e.2 := by
  simp [refs2277]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2277 : Imp [] 2277 6 := imp_okE (e:=(2277,6)) (E:=[]) (Q:=refs2277) (Or.inl rfl) (by decide +kernel) refs2277ok
def refs2467 : List (Nat × Nat) := []
theorem refs2467ok : ∀ e∈refs2467, Imp [] e.1 e.2 := by
  simp [refs2467]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2467 : Imp [] 2467 6 := imp_okE (e:=(2467,6)) (E:=[]) (Q:=refs2467) (Or.inl rfl) (by decide +kernel) refs2467ok
def refs2217 : List (Nat × Nat) := []
theorem refs2217ok : ∀ e∈refs2217, Imp [] e.1 e.2 := by
  simp [refs2217]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2217 : Imp [] 2217 7 := imp_okE (e:=(2217,7)) (E:=[]) (Q:=refs2217) (Or.inl rfl) (by decide +kernel) refs2217ok
def refs2273 : List (Nat × Nat) := [(2277, 6)]
theorem refs2273ok : ∀ e∈refs2273, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2273,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2277
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2273 : Imp [] 2273 6 := imp_okE (e:=(2273,6)) (E:=[]) (Q:=refs2273) (Or.inl rfl) (by decide +kernel) refs2273ok
def refs2721 : List (Nat × Nat) := []
theorem refs2721ok : ∀ e∈refs2721, Imp [] e.1 e.2 := by
  simp [refs2721]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2721 : Imp [] 2721 7 := imp_okE (e:=(2721,7)) (E:=[]) (Q:=refs2721) (Or.inl rfl) (by decide +kernel) refs2721ok
def refs3233 : List (Nat × Nat) := []
theorem refs3233ok : ∀ e∈refs3233, Imp [] e.1 e.2 := by
  simp [refs3233]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3233 : Imp [] 3233 7 := imp_okE (e:=(3233,7)) (E:=[]) (Q:=refs3233) (Or.inl rfl) (by decide +kernel) refs3233ok
def refs2209 : List (Nat × Nat) := [(2273, 6), (2277, 6), (2467, 6), (2213, 7), (2217, 7), (2225, 7), (2721, 7), (3233, 7)]
theorem refs2209ok : ∀ e∈refs2209, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2209,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2273
  · exact res2277
  · exact res2467
  · exact res2213
  · exact res2217
  · exact res2225
  · exact res2721
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2209 : Imp [] 2209 9 := imp_okE (e:=(2209,9)) (E:=[]) (Q:=refs2209) (Or.inl rfl) (by decide +kernel) refs2209ok
def refs2081 : List (Nat × Nat) := [(2085, 7), (2145, 7), (2593, 7), (2209, 9)]
theorem refs2081ok : ∀ e∈refs2081, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2081,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2085
  · exact res2145
  · exact res2593
  · exact res2209
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2081 : Imp [] 2081 9 := imp_okE (e:=(2081,9)) (E:=[]) (Q:=refs2081) (Or.inl rfl) (by decide +kernel) refs2081ok
def refs2146 : List (Nat × Nat) := [(2658, 8)]
theorem refs2146ok : ∀ e∈refs2146, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2146,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2658
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2146 : Imp [] 2146 9 := imp_okE (e:=(2146,9)) (E:=[]) (Q:=refs2146) (Or.inl rfl) (by decide +kernel) refs2146ok
def refs2278 : List (Nat × Nat) := []
theorem refs2278ok : ∀ e∈refs2278, Imp [] e.1 e.2 := by
  simp [refs2278]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2278 : Imp [] 2278 6 := imp_okE (e:=(2278,6)) (E:=[]) (Q:=refs2278) (Or.inl rfl) (by decide +kernel) refs2278ok
def refs2218 : List (Nat × Nat) := []
theorem refs2218ok : ∀ e∈refs2218, Imp [] e.1 e.2 := by
  simp [refs2218]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2218 : Imp [] 2218 7 := imp_okE (e:=(2218,7)) (E:=[]) (Q:=refs2218) (Or.inl rfl) (by decide +kernel) refs2218ok
def refs2274 : List (Nat × Nat) := [(2278, 6)]
theorem refs2274ok : ∀ e∈refs2274, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2274,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2278
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2274 : Imp [] 2274 6 := imp_okE (e:=(2274,6)) (E:=[]) (Q:=refs2274) (Or.inl rfl) (by decide +kernel) refs2274ok
def refs2722 : List (Nat × Nat) := []
theorem refs2722ok : ∀ e∈refs2722, Imp [] e.1 e.2 := by
  simp [refs2722]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2722 : Imp [] 2722 7 := imp_okE (e:=(2722,7)) (E:=[]) (Q:=refs2722) (Or.inl rfl) (by decide +kernel) refs2722ok
def refs3234 : List (Nat × Nat) := []
theorem refs3234ok : ∀ e∈refs3234, Imp [] e.1 e.2 := by
  simp [refs3234]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3234 : Imp [] 3234 6 := imp_okE (e:=(3234,6)) (E:=[]) (Q:=refs3234) (Or.inl rfl) (by decide +kernel) refs3234ok
def refs2210 : List (Nat × Nat) := [(2274, 6), (2278, 6), (2467, 6), (3234, 6), (2214, 7), (2218, 7), (2226, 7), (2722, 7)]
theorem refs2210ok : ∀ e∈refs2210, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2210,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2274
  · exact res2278
  · exact res2467
  · exact res3234
  · exact res2214
  · exact res2218
  · exact res2226
  · exact res2722
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2210 : Imp [] 2210 9 := imp_okE (e:=(2210,9)) (E:=[]) (Q:=refs2210) (Or.inl rfl) (by decide +kernel) refs2210ok
def refs2082 : List (Nat × Nat) := [(2146, 9), (2210, 9)]
theorem refs2082ok : ∀ e∈refs2082, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2082,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2146
  · exact res2210
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2082 : Imp [] 2082 10 := imp_okE (e:=(2082,10)) (E:=[]) (Q:=refs2082) (Or.inl rfl) (by decide +kernel) refs2082ok
def refs2405 : List (Nat × Nat) := []
theorem refs2405ok : ∀ e∈refs2405, Imp [] e.1 e.2 := by
  simp [refs2405]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2405 : Imp [] 2405 6 := imp_okE (e:=(2405,6)) (E:=[]) (Q:=refs2405) (Or.inl rfl) (by decide +kernel) refs2405ok
def refs2156 : List (Nat × Nat) := []
theorem refs2156ok : ∀ e∈refs2156, Imp [] e.1 e.2 := by
  simp [refs2156]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2156 : Imp [] 2156 7 := imp_okE (e:=(2156,7)) (E:=[]) (Q:=refs2156) (Or.inl rfl) (by decide +kernel) refs2156ok
def refs2276 : List (Nat × Nat) := [(2277, 6), (2278, 6)]
theorem refs2276ok : ∀ e∈refs2276, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2276,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2277
  · exact res2278
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2276 : Imp [] 2276 7 := imp_okE (e:=(2276,7)) (E:=[]) (Q:=refs2276) (Or.inl rfl) (by decide +kernel) refs2276ok
def refs2660 : List (Nat × Nat) := []
theorem refs2660ok : ∀ e∈refs2660, Imp [] e.1 e.2 := by
  simp [refs2660]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2660 : Imp [] 2660 7 := imp_okE (e:=(2660,7)) (E:=[]) (Q:=refs2660) (Or.inl rfl) (by decide +kernel) refs2660ok
def refs2148 : List (Nat × Nat) := [(2277, 6), (2278, 6), (2405, 6), (2156, 7), (2164, 7), (2276, 7), (2404, 7), (2660, 7)]
theorem refs2148ok : ∀ e∈refs2148, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2148,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2277
  · exact res2278
  · exact res2405
  · exact res2156
  · exact res2164
  · exact res2276
  · exact res2404
  · exact res2660
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2148 : Imp [] 2148 9 := imp_okE (e:=(2148,9)) (E:=[]) (Q:=refs2148) (Or.inl rfl) (by decide +kernel) refs2148ok
def refs2084 : List (Nat × Nat) := [(2148, 9), (2212, 9)]
theorem refs2084ok : ∀ e∈refs2084, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2084,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2148
  · exact res2212
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2084 : Imp [] 2084 10 := imp_okE (e:=(2084,10)) (E:=[]) (Q:=refs2084) (Or.inl rfl) (by decide +kernel) refs2084ok
def refs2288 : List (Nat × Nat) := []
theorem refs2288ok : ∀ e∈refs2288, Imp [] e.1 e.2 := by
  simp [refs2288]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2288 : Imp [] 2288 5 := imp_okE (e:=(2288,5)) (E:=[]) (Q:=refs2288) (Or.inl rfl) (by decide +kernel) refs2288ok
def refs2482 : List (Nat × Nat) := []
theorem refs2482ok : ∀ e∈refs2482, Imp [] e.1 e.2 := by
  simp [refs2482]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2482 : Imp [] 2482 6 := imp_okE (e:=(2482,6)) (E:=[]) (Q:=refs2482) (Or.inl rfl) (by decide +kernel) refs2482ok
def refs2232 : List (Nat × Nat) := []
theorem refs2232ok : ∀ e∈refs2232, Imp [] e.1 e.2 := by
  simp [refs2232]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2232 : Imp [] 2232 7 := imp_okE (e:=(2232,7)) (E:=[]) (Q:=refs2232) (Or.inl rfl) (by decide +kernel) refs2232ok
def refs2736 : List (Nat × Nat) := []
theorem refs2736ok : ∀ e∈refs2736, Imp [] e.1 e.2 := by
  simp [refs2736]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2736 : Imp [] 2736 7 := imp_okE (e:=(2736,7)) (E:=[]) (Q:=refs2736) (Or.inl rfl) (by decide +kernel) refs2736ok
def refs3248 : List (Nat × Nat) := []
theorem refs3248ok : ∀ e∈refs3248, Imp [] e.1 e.2 := by
  simp [refs3248]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3248 : Imp [] 3248 7 := imp_okE (e:=(3248,7)) (E:=[]) (Q:=refs3248) (Or.inl rfl) (by decide +kernel) refs3248ok
def refs2224 : List (Nat × Nat) := [(2288, 5), (2482, 6), (2225, 7), (2226, 7), (2228, 7), (2232, 7), (2736, 7), (3248, 7)]
theorem refs2224ok : ∀ e∈refs2224, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2224,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2288
  · exact res2482
  · exact res2225
  · exact res2226
  · exact res2228
  · exact res2232
  · exact res2736
  · exact res3248
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2224 : Imp [] 2224 9 := imp_okE (e:=(2224,9)) (E:=[]) (Q:=refs2224) (Or.inl rfl) (by decide +kernel) refs2224ok
def refs2612 : List (Nat × Nat) := []
theorem refs2612ok : ∀ e∈refs2612, Imp [] e.1 e.2 := by
  simp [refs2612]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2612 : Imp [] 2612 7 := imp_okE (e:=(2612,7)) (E:=[]) (Q:=refs2612) (Or.inl rfl) (by decide +kernel) refs2612ok
def refs2616 : List (Nat × Nat) := []
theorem refs2616ok : ∀ e∈refs2616, Imp [] e.1 e.2 := by
  simp [refs2616]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2616 : Imp [] 2616 7 := imp_okE (e:=(2616,7)) (E:=[]) (Q:=refs2616) (Or.inl rfl) (by decide +kernel) refs2616ok
def refs2610 : List (Nat × Nat) := []
theorem refs2610ok : ∀ e∈refs2610, Imp [] e.1 e.2 := by
  simp [refs2610]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2610 : Imp [] 2610 8 := imp_okE (e:=(2610,8)) (E:=[]) (Q:=refs2610) (Or.inl rfl) (by decide +kernel) refs2610ok
def refs2608 : List (Nat × Nat) := [(2612, 7), (2616, 7), (2736, 7), (2610, 8)]
theorem refs2608ok : ∀ e∈refs2608, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2608,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2612
  · exact res2616
  · exact res2736
  · exact res2610
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2608 : Imp [] 2608 9 := imp_okE (e:=(2608,9)) (E:=[]) (Q:=refs2608) (Or.inl rfl) (by decide +kernel) refs2608ok
def refs2096 : List (Nat × Nat) := [(2224, 9), (2608, 9)]
theorem refs2096ok : ∀ e∈refs2096, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2096,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2224
  · exact res2608
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2096 : Imp [] 2096 10 := imp_okE (e:=(2096,10)) (E:=[]) (Q:=refs2096) (Or.inl rfl) (by decide +kernel) refs2096ok
def refs2128 : List (Nat × Nat) := [(2130, 9), (2132, 9)]
theorem refs2128ok : ∀ e∈refs2128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2130
  · exact res2132
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2128 : Imp [] 2128 10 := imp_okE (e:=(2128,10)) (E:=[]) (Q:=refs2128) (Or.inl rfl) (by decide +kernel) refs2128ok
def refs2693 : List (Nat × Nat) := []
theorem refs2693ok : ∀ e∈refs2693, Imp [] e.1 e.2 := by
  simp [refs2693]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2693 : Imp [] 2693 7 := imp_okE (e:=(2693,7)) (E:=[]) (Q:=refs2693) (Or.inl rfl) (by decide +kernel) refs2693ok
def refs2181 : List (Nat × Nat) := [(2197, 7), (2213, 7), (2245, 7), (2693, 7)]
theorem refs2181ok : ∀ e∈refs2181, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2181,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2197
  · exact res2213
  · exact res2245
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2181 : Imp [] 2181 8 := imp_okE (e:=(2181,8)) (E:=[]) (Q:=refs2181) (Or.inl rfl) (by decide +kernel) refs2181ok
def refs2185 : List (Nat × Nat) := [(2201, 7), (2217, 7)]
theorem refs2185ok : ∀ e∈refs2185, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2185,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2201
  · exact res2217
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2185 : Imp [] 2185 8 := imp_okE (e:=(2185,8)) (E:=[]) (Q:=refs2185) (Or.inl rfl) (by decide +kernel) refs2185ok
def refs2325 : List (Nat × Nat) := [(2389, 6)]
theorem refs2325ok : ∀ e∈refs2325, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2325,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2389
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2325 : Imp [] 2325 7 := imp_okE (e:=(2325,7)) (E:=[]) (Q:=refs2325) (Or.inl rfl) (by decide +kernel) refs2325ok
def refs2309 : List (Nat × Nat) := [(2325, 7)]
theorem refs2309ok : ∀ e∈refs2309, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2309,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2325
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2309 : Imp [] 2309 7 := imp_okE (e:=(2309,7)) (E:=[]) (Q:=refs2309) (Or.inl rfl) (by decide +kernel) refs2309ok
def refs2053 : List (Nat × Nat) := [(2085, 7), (2197, 7), (2213, 7), (2245, 7), (2309, 7), (2325, 7), (2069, 8), (2181, 8)]
theorem refs2053ok : ∀ e∈refs2053, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2053,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2085
  · exact res2197
  · exact res2213
  · exact res2245
  · exact res2309
  · exact res2325
  · exact res2069
  · exact res2181
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2053 : Imp [] 2053 8 := imp_okE (e:=(2053,8)) (E:=[]) (Q:=refs2053) (Or.inl rfl) (by decide +kernel) refs2053ok
def refs2563 : List (Nat × Nat) := [(2579, 7)]
theorem refs2563ok : ∀ e∈refs2563, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2563,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2579
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2563 : Imp [] 2563 8 := imp_okE (e:=(2563,8)) (E:=[]) (Q:=refs2563) (Or.inl rfl) (by decide +kernel) refs2563ok
def refs2561 : List (Nat × Nat) := [(2563, 8), (2577, 8)]
theorem refs2561ok : ∀ e∈refs2561, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2561,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2563
  · exact res2577
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2561 : Imp [] 2561 9 := imp_okE (e:=(2561,9)) (E:=[]) (Q:=refs2561) (Or.inl rfl) (by decide +kernel) refs2561ok
def refs2433 : List (Nat × Nat) := []
theorem refs2433ok : ∀ e∈refs2433, Imp [] e.1 e.2 := by
  simp [refs2433]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2433 : Imp [] 2433 7 := imp_okE (e:=(2433,7)) (E:=[]) (Q:=refs2433) (Or.inl rfl) (by decide +kernel) refs2433ok
def refs2689 : List (Nat × Nat) := [(2693, 7)]
theorem refs2689ok : ∀ e∈refs2689, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2689,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2689 : Imp [] 2689 8 := imp_okE (e:=(2689,8)) (E:=[]) (Q:=refs2689) (Or.inl rfl) (by decide +kernel) refs2689ok
def refs3201 : List (Nat × Nat) := [(3217, 7), (3233, 7)]
theorem refs3201ok : ∀ e∈refs3201, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3201,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3217
  · exact res3233
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3201 : Imp [] 3201 8 := imp_okE (e:=(3201,8)) (E:=[]) (Q:=refs3201) (Or.inl rfl) (by decide +kernel) refs3201ok
def refs2177 : List (Nat × Nat) := [(2179, 7), (2197, 7), (2201, 7), (2213, 7), (2217, 7), (2225, 7), (2245, 7), (2257, 7), (2433, 7), (2181, 8), (2185, 8), (2241, 8), (2689, 8), (3201, 8), (2193, 9), (2209, 9)]
theorem refs2177ok : ∀ e∈refs2177, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2177,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2179
  · exact res2197
  · exact res2201
  · exact res2213
  · exact res2217
  · exact res2225
  · exact res2245
  · exact res2257
  · exact res2433
  · exact res2181
  · exact res2185
  · exact res2241
  · exact res2689
  · exact res3201
  · exact res2193
  · exact res2209
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2177 : Imp [] 2177 10 := imp_okE (e:=(2177,10)) (E:=[]) (Q:=refs2177) (Or.inl rfl) (by decide +kernel) refs2177ok
def refs2049 : List (Nat × Nat) := [(2085, 7), (2145, 7), (2053, 8), (2069, 8), (2121, 8), (2129, 8), (2181, 8), (2185, 8), (2241, 8), (2081, 9), (2113, 9), (2193, 9), (2209, 9), (2561, 9), (2065, 10), (2177, 10)]
theorem refs2049ok : ∀ e∈refs2049, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2049,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2085
  · exact res2145
  · exact res2053
  · exact res2069
  · exact res2121
  · exact res2129
  · exact res2181
  · exact res2185
  · exact res2241
  · exact res2081
  · exact res2113
  · exact res2193
  · exact res2209
  · exact res2561
  · exact res2065
  · exact res2177
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2049 : Imp [] 2049 10 := imp_okE (e:=(2049,10)) (E:=[]) (Q:=refs2049) (Or.inl rfl) (by decide +kernel) refs2049ok
def refs2064 : List (Nat × Nat) := [(2065, 10), (2066, 10), (2068, 10), (2096, 10)]
theorem refs2064ok : ∀ e∈refs2064, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2065
  · exact res2066
  · exact res2068
  · exact res2096
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2064 : Imp [] 2064 11 := imp_okE (e:=(2064,11)) (E:=[]) (Q:=refs2064) (Or.inl rfl) (by decide +kernel) refs2064ok
def refs2080 : List (Nat × Nat) := [(2081, 9), (2082, 10), (2084, 10), (2096, 10)]
theorem refs2080ok : ∀ e∈refs2080, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2080,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2081
  · exact res2082
  · exact res2084
  · exact res2096
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2080 : Imp [] 2080 11 := imp_okE (e:=(2080,11)) (E:=[]) (Q:=refs2080) (Or.inl rfl) (by decide +kernel) refs2080ok
def refs2712 : List (Nat × Nat) := []
theorem refs2712ok : ∀ e∈refs2712, Imp [] e.1 e.2 := by
  simp [refs2712]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2712 : Imp [] 2712 8 := imp_okE (e:=(2712,8)) (E:=[]) (Q:=refs2712) (Or.inl rfl) (by decide +kernel) refs2712ok
def refs2200 : List (Nat × Nat) := [(2201, 7), (2202, 7), (2204, 7), (2712, 8)]
theorem refs2200ok : ∀ e∈refs2200, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2200,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2201
  · exact res2202
  · exact res2204
  · exact res2712
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2200 : Imp [] 2200 8 := imp_okE (e:=(2200,8)) (E:=[]) (Q:=refs2200) (Or.inl rfl) (by decide +kernel) refs2200ok
def refs2728 : List (Nat × Nat) := []
theorem refs2728ok : ∀ e∈refs2728, Imp [] e.1 e.2 := by
  simp [refs2728]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2728 : Imp [] 2728 8 := imp_okE (e:=(2728,8)) (E:=[]) (Q:=refs2728) (Or.inl rfl) (by decide +kernel) refs2728ok
def refs2216 : List (Nat × Nat) := [(2217, 7), (2218, 7), (2220, 7), (2728, 8)]
theorem refs2216ok : ∀ e∈refs2216, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2216,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2217
  · exact res2218
  · exact res2220
  · exact res2728
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2216 : Imp [] 2216 9 := imp_okE (e:=(2216,9)) (E:=[]) (Q:=refs2216) (Or.inl rfl) (by decide +kernel) refs2216ok
def refs2240 : List (Nat × Nat) := [(2241, 8)]
theorem refs2240ok : ∀ e∈refs2240, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2240,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2241
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2240 : Imp [] 2240 8 := imp_okE (e:=(2240,8)) (E:=[]) (Q:=refs2240) (Or.inl rfl) (by decide +kernel) refs2240ok
def refs2688 : List (Nat × Nat) := [(2689, 8)]
theorem refs2688ok : ∀ e∈refs2688, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2688,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2689
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2688 : Imp [] 2688 8 := imp_okE (e:=(2688,8)) (E:=[]) (Q:=refs2688) (Or.inl rfl) (by decide +kernel) refs2688ok
def refs3200 : List (Nat × Nat) := [(3201, 8)]
theorem refs3200ok : ∀ e∈refs3200, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3200,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res3201
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3200 : Imp [] 3200 8 := imp_okE (e:=(3200,8)) (E:=[]) (Q:=refs3200) (Or.inl rfl) (by decide +kernel) refs3200ok
def refs2192 : List (Nat × Nat) := [(2200, 8), (2193, 9), (2194, 9), (2196, 9)]
theorem refs2192ok : ∀ e∈refs2192, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2192,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2200
  · exact res2193
  · exact res2194
  · exact res2196
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2192 : Imp [] 2192 10 := imp_okE (e:=(2192,10)) (E:=[]) (Q:=refs2192) (Or.inl rfl) (by decide +kernel) refs2192ok
def refs2208 : List (Nat × Nat) := [(2209, 9), (2210, 9), (2212, 9), (2216, 9)]
theorem refs2208ok : ∀ e∈refs2208, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2208,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2209
  · exact res2210
  · exact res2212
  · exact res2216
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2208 : Imp [] 2208 10 := imp_okE (e:=(2208,10)) (E:=[]) (Q:=refs2208) (Or.inl rfl) (by decide +kernel) refs2208ok
def refs2176 : List (Nat × Nat) := [(2200, 8), (2240, 8), (2688, 8), (3200, 8), (2193, 9), (2194, 9), (2196, 9), (2209, 9), (2210, 9), (2212, 9), (2216, 9), (2224, 9), (2177, 10), (2192, 10), (2208, 10)]
theorem refs2176ok : ∀ e∈refs2176, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2200
  · exact res2240
  · exact res2688
  · exact res3200
  · exact res2193
  · exact res2194
  · exact res2196
  · exact res2209
  · exact res2210
  · exact res2212
  · exact res2216
  · exact res2224
  · exact res2177
  · exact res2192
  · exact res2208
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2176 : Imp [] 2176 11 := imp_okE (e:=(2176,11)) (E:=[]) (Q:=refs2176) (Or.inl rfl) (by decide +kernel) refs2176ok
def refs2582 : List (Nat × Nat) := []
theorem refs2582ok : ∀ e∈refs2582, Imp [] e.1 e.2 := by
  simp [refs2582]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2582 : Imp [] 2582 6 := imp_okE (e:=(2582,6)) (E:=[]) (Q:=refs2582) (Or.inl rfl) (by decide +kernel) refs2582ok
def refs2586 : List (Nat × Nat) := []
theorem refs2586ok : ∀ e∈refs2586, Imp [] e.1 e.2 := by
  simp [refs2586]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2586 : Imp [] 2586 5 := imp_okE (e:=(2586,5)) (E:=[]) (Q:=refs2586) (Or.inl rfl) (by decide +kernel) refs2586ok
def refs2595 : List (Nat × Nat) := []
theorem refs2595ok : ∀ e∈refs2595, Imp [] e.1 e.2 := by
  simp [refs2595]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2595 : Imp [] 2595 6 := imp_okE (e:=(2595,6)) (E:=[]) (Q:=refs2595) (Or.inl rfl) (by decide +kernel) refs2595ok
def refs2598 : List (Nat × Nat) := []
theorem refs2598ok : ∀ e∈refs2598, Imp [] e.1 e.2 := by
  simp [refs2598]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2598 : Imp [] 2598 7 := imp_okE (e:=(2598,7)) (E:=[]) (Q:=refs2598) (Or.inl rfl) (by decide +kernel) refs2598ok
def refs2602 : List (Nat × Nat) := []
theorem refs2602ok : ∀ e∈refs2602, Imp [] e.1 e.2 := by
  simp [refs2602]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2602 : Imp [] 2602 7 := imp_okE (e:=(2602,7)) (E:=[]) (Q:=refs2602) (Or.inl rfl) (by decide +kernel) refs2602ok
def refs2627 : List (Nat × Nat) := []
theorem refs2627ok : ∀ e∈refs2627, Imp [] e.1 e.2 := by
  simp [refs2627]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2627 : Imp [] 2627 7 := imp_okE (e:=(2627,7)) (E:=[]) (Q:=refs2627) (Or.inl rfl) (by decide +kernel) refs2627ok
def refs3602 : List (Nat × Nat) := []
theorem refs3602ok : ∀ e∈refs3602, Imp [] e.1 e.2 := by
  simp [refs3602]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3602 : Imp [] 3602 7 := imp_okE (e:=(3602,7)) (E:=[]) (Q:=refs3602) (Or.inl rfl) (by decide +kernel) refs3602ok
def refs3618 : List (Nat × Nat) := []
theorem refs3618ok : ∀ e∈refs3618, Imp [] e.1 e.2 := by
  simp [refs3618]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3618 : Imp [] 3618 7 := imp_okE (e:=(3618,7)) (E:=[]) (Q:=refs3618) (Or.inl rfl) (by decide +kernel) refs3618ok
def refs3586 : List (Nat × Nat) := [(3602, 7), (3618, 7)]
theorem refs3586ok : ∀ e∈refs3586, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs3586,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res3602
  · exact res3618
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res3586 : Imp [] 3586 8 := imp_okE (e:=(3586,8)) (E:=[]) (Q:=refs3586) (Or.inl rfl) (by decide +kernel) refs3586ok
def refs2578 : List (Nat × Nat) := [(2582, 6), (2579, 7), (2610, 8), (2642, 8)]
theorem refs2578ok : ∀ e∈refs2578, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2578,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2582
  · exact res2579
  · exact res2610
  · exact res2642
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2578 : Imp [] 2578 9 := imp_okE (e:=(2578,9)) (E:=[]) (Q:=refs2578) (Or.inl rfl) (by decide +kernel) refs2578ok
def refs2594 : List (Nat × Nat) := [(2595, 6), (2598, 7), (2610, 8), (2658, 8)]
theorem refs2594ok : ∀ e∈refs2594, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2594,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2595
  · exact res2598
  · exact res2610
  · exact res2658
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2594 : Imp [] 2594 9 := imp_okE (e:=(2594,9)) (E:=[]) (Q:=refs2594) (Or.inl rfl) (by decide +kernel) refs2594ok
def refs2562 : List (Nat × Nat) := [(2586, 5), (2582, 6), (2595, 6), (2579, 7), (2598, 7), (2602, 7), (2627, 7), (2706, 7), (2722, 7), (2563, 8), (2610, 8), (2642, 8), (2658, 8), (3586, 8), (2578, 9), (2594, 9)]
theorem refs2562ok : ∀ e∈refs2562, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2562,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2586
  · exact res2582
  · exact res2595
  · exact res2579
  · exact res2598
  · exact res2602
  · exact res2627
  · exact res2706
  · exact res2722
  · exact res2563
  · exact res2610
  · exact res2642
  · exact res2658
  · exact res3586
  · exact res2578
  · exact res2594
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2562 : Imp [] 2562 10 := imp_okE (e:=(2562,10)) (E:=[]) (Q:=refs2562) (Or.inl rfl) (by decide +kernel) refs2562ok
def refs2576 : List (Nat × Nat) := [(2578, 9)]
theorem refs2576ok : ∀ e∈refs2576, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2576,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2578
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2576 : Imp [] 2576 10 := imp_okE (e:=(2576,10)) (E:=[]) (Q:=refs2576) (Or.inl rfl) (by decide +kernel) refs2576ok
def refs2560 : List (Nat × Nat) := [(2562, 10), (2576, 10)]
theorem refs2560ok : ∀ e∈refs2560, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2560,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2562
  · exact res2576
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2560 : Imp [] 2560 11 := imp_okE (e:=(2560,11)) (E:=[]) (Q:=refs2560) (Or.inl rfl) (by decide +kernel) refs2560ok
def refs2048 : List (Nat × Nat) := [(2081, 9), (2049, 10), (2065, 10), (2066, 10), (2068, 10), (2082, 10), (2084, 10), (2096, 10), (2128, 10), (2064, 11), (2080, 11), (2176, 11), (2560, 11)]
theorem refs2048ok : ∀ e∈refs2048, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2081
  · exact res2049
  · exact res2065
  · exact res2066
  · exact res2068
  · exact res2082
  · exact res2084
  · exact res2096
  · exact res2128
  · exact res2064
  · exact res2080
  · exact res2176
  · exact res2560
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2048 : Imp [] 2048 12 := imp_okE (e:=(2048,12)) (E:=[]) (Q:=refs2048) (Or.inl rfl) (by decide +kernel) refs2048ok
def refs2664 : List (Nat × Nat) := []
theorem refs2664ok : ∀ e∈refs2664, Imp [] e.1 e.2 := by
  simp [refs2664]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2664 : Imp [] 2664 8 := imp_okE (e:=(2664,8)) (E:=[]) (Q:=refs2664) (Or.inl rfl) (by decide +kernel) refs2664ok
def refs616 : List (Nat × Nat) := [(618, 7), (2664, 8)]
theorem refs616ok : ∀ e∈refs616, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs616,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res618
  · exact res2664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res616 : Imp [] 616 9 := imp_okE (e:=(616,9)) (E:=[]) (Q:=refs616) (Or.inl rfl) (by decide +kernel) refs616ok
def refs2153 : List (Nat × Nat) := []
theorem refs2153ok : ∀ e∈refs2153, Imp [] e.1 e.2 := by
  simp [refs2153]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2153 : Imp [] 2153 7 := imp_okE (e:=(2153,7)) (E:=[]) (Q:=refs2153) (Or.inl rfl) (by decide +kernel) refs2153ok
def refs2154 : List (Nat × Nat) := []
theorem refs2154ok : ∀ e∈refs2154, Imp [] e.1 e.2 := by
  simp [refs2154]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2154 : Imp [] 2154 7 := imp_okE (e:=(2154,7)) (E:=[]) (Q:=refs2154) (Or.inl rfl) (by decide +kernel) refs2154ok
def refs2152 : List (Nat × Nat) := [(2153, 7), (2154, 7), (2156, 7), (2664, 8)]
theorem refs2152ok : ∀ e∈refs2152, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2152,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2153
  · exact res2154
  · exact res2156
  · exact res2664
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2152 : Imp [] 2152 9 := imp_okE (e:=(2152,9)) (E:=[]) (Q:=refs2152) (Or.inl rfl) (by decide +kernel) refs2152ok
def refs104 : List (Nat × Nat) := [(616, 9), (2152, 9)]
theorem refs104ok : ∀ e∈refs104, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs104,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res616
  · exact res2152
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res104 : Imp [] 104 10 := imp_okE (e:=(104,10)) (E:=[]) (Q:=refs104) (Or.inl rfl) (by decide +kernel) refs104ok
def refs673 : List (Nat × Nat) := [(675, 7), (2721, 7)]
theorem refs673ok : ∀ e∈refs673, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs673,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res675
  · exact res2721
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res673 : Imp [] 673 8 := imp_okE (e:=(673,8)) (E:=[]) (Q:=refs673) (Or.inl rfl) (by decide +kernel) refs673ok
def refs161 : List (Nat × Nat) := [(483, 6), (485, 6), (2273, 6), (225, 7), (233, 7), (419, 7), (421, 7), (675, 7), (2213, 7), (2217, 7), (2225, 7), (2721, 7), (3233, 7), (165, 8), (673, 8), (2209, 9)]
theorem refs161ok : ∀ e∈refs161, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs161,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res483
  · exact res485
  · exact res2273
  · exact res225
  · exact res233
  · exact res419
  · exact res421
  · exact res675
  · exact res2213
  · exact res2217
  · exact res2225
  · exact res2721
  · exact res3233
  · exact res165
  · exact res673
  · exact res2209
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res161 : Imp [] 161 10 := imp_okE (e:=(161,10)) (E:=[]) (Q:=refs161) (Or.inl rfl) (by decide +kernel) refs161ok
def refs1442 : List (Nat × Nat) := []
theorem refs1442ok : ∀ e∈refs1442, Imp [] e.1 e.2 := by
  simp [refs1442]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1442 : Imp [] 1442 5 := imp_okE (e:=(1442,5)) (E:=[]) (Q:=refs1442) (Or.inl rfl) (by decide +kernel) refs1442ok
def refs426 : List (Nat × Nat) := []
theorem refs426ok : ∀ e∈refs426, Imp [] e.1 e.2 := by
  simp [refs426]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res426 : Imp [] 426 7 := imp_okE (e:=(426,7)) (E:=[]) (Q:=refs426) (Or.inl rfl) (by decide +kernel) refs426ok
def refs930 : List (Nat × Nat) := []
theorem refs930ok : ∀ e∈refs930, Imp [] e.1 e.2 := by
  simp [refs930]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res930 : Imp [] 930 7 := imp_okE (e:=(930,7)) (E:=[]) (Q:=refs930) (Or.inl rfl) (by decide +kernel) refs930ok
def refs418 : List (Nat × Nat) := [(1442, 5), (483, 6), (419, 7), (422, 7), (426, 7), (434, 7), (482, 7), (930, 7)]
theorem refs418ok : ∀ e∈refs418, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs418,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1442
  · exact res483
  · exact res419
  · exact res422
  · exact res426
  · exact res434
  · exact res482
  · exact res930
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res418 : Imp [] 418 9 := imp_okE (e:=(418,9)) (E:=[]) (Q:=refs418) (Or.inl rfl) (by decide +kernel) refs418ok
def refs162 : List (Nat × Nat) := [(418, 9), (2210, 9)]
theorem refs162ok : ∀ e∈refs162, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs162,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res418
  · exact res2210
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res162 : Imp [] 162 10 := imp_okE (e:=(162,10)) (E:=[]) (Q:=refs162) (Or.inl rfl) (by decide +kernel) refs162ok
def refs680 : List (Nat × Nat) := [(2728, 8)]
theorem refs680ok : ∀ e∈refs680, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs680,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2728
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res680 : Imp [] 680 9 := imp_okE (e:=(680,9)) (E:=[]) (Q:=refs680) (Or.inl rfl) (by decide +kernel) refs680ok
def refs168 : List (Nat × Nat) := [(680, 9), (2216, 9)]
theorem refs168ok : ∀ e∈refs168, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs168,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res680
  · exact res2216
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res168 : Imp [] 168 10 := imp_okE (e:=(168,10)) (E:=[]) (Q:=refs168) (Or.inl rfl) (by decide +kernel) refs168ok
def refs290 : List (Nat × Nat) := [(354, 9), (418, 9)]
theorem refs290ok : ∀ e∈refs290, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs290,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res354
  · exact res418
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res290 : Imp [] 290 10 := imp_okE (e:=(290,10)) (E:=[]) (Q:=refs290) (Or.inl rfl) (by decide +kernel) refs290ok
def refs34 : List (Nat × Nat) := [(98, 10), (162, 10)]
theorem refs34ok : ∀ e∈refs34, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs34,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res98
  · exact res162
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res34 : Imp [] 34 11 := imp_okE (e:=(34,11)) (E:=[]) (Q:=refs34) (Or.inl rfl) (by decide +kernel) refs34ok
def refs106 : List (Nat × Nat) := [(362, 7), (618, 7)]
theorem refs106ok : ∀ e∈refs106, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs106,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res362
  · exact res618
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res106 : Imp [] 106 8 := imp_okE (e:=(106,8)) (E:=[]) (Q:=refs106) (Or.inl rfl) (by decide +kernel) refs106ok
def refs170 : List (Nat × Nat) := [(426, 7)]
theorem refs170ok : ∀ e∈refs170, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs170,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res426
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res170 : Imp [] 170 7 := imp_okE (e:=(170,7)) (E:=[]) (Q:=refs170) (Or.inl rfl) (by decide +kernel) refs170ok
def refs554 : List (Nat × Nat) := [(618, 7)]
theorem refs554ok : ∀ e∈refs554, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs554,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res618
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res554 : Imp [] 554 7 := imp_okE (e:=(554,7)) (E:=[]) (Q:=refs554) (Or.inl rfl) (by decide +kernel) refs554ok
def refs2106 : List (Nat × Nat) := []
theorem refs2106ok : ∀ e∈refs2106, Imp [] e.1 e.2 := by
  simp [refs2106]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2106 : Imp [] 2106 5 := imp_okE (e:=(2106,5)) (E:=[]) (Q:=refs2106) (Or.inl rfl) (by decide +kernel) refs2106ok
def refs2090 : List (Nat × Nat) := [(2106, 5), (2154, 7), (2218, 7), (2602, 7)]
theorem refs2090ok : ∀ e∈refs2090, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2090,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res2106
  · exact res2154
  · exact res2218
  · exact res2602
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2090 : Imp [] 2090 8 := imp_okE (e:=(2090,8)) (E:=[]) (Q:=refs2090) (Or.inl rfl) (by decide +kernel) refs2090ok
def refs42 : List (Nat × Nat) := [(170, 7), (554, 7), (106, 8), (2090, 8)]
theorem refs42ok : ∀ e∈refs42, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs42,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res170
  · exact res554
  · exact res106
  · exact res2090
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res42 : Imp [] 42 9 := imp_okE (e:=(42,9)) (E:=[]) (Q:=refs42) (Or.inl rfl) (by decide +kernel) refs42ok
def refs874 : List (Nat × Nat) := []
theorem refs874ok : ∀ e∈refs874, Imp [] e.1 e.2 := by
  simp [refs874]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res874 : Imp [] 874 6 := imp_okE (e:=(874,6)) (E:=[]) (Q:=refs874) (Or.inl rfl) (by decide +kernel) refs874ok
def refs876 : List (Nat × Nat) := []
theorem refs876ok : ∀ e∈refs876, Imp [] e.1 e.2 := by
  simp [refs876]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res876 : Imp [] 876 6 := imp_okE (e:=(876,6)) (E:=[]) (Q:=refs876) (Or.inl rfl) (by decide +kernel) refs876ok
def refs556 : List (Nat × Nat) := [(876, 6)]
theorem refs556ok : ∀ e∈refs556, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs556,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res876
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res556 : Imp [] 556 7 := imp_okE (e:=(556,7)) (E:=[]) (Q:=refs556) (Or.inl rfl) (by decide +kernel) refs556ok
def refs682 : List (Nat × Nat) := []
theorem refs682ok : ∀ e∈refs682, Imp [] e.1 e.2 := by
  simp [refs682]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res682 : Imp [] 682 6 := imp_okE (e:=(682,6)) (E:=[]) (Q:=refs682) (Or.inl rfl) (by decide +kernel) refs682ok
def refs744 : List (Nat × Nat) := [(745, 6)]
theorem refs744ok : ∀ e∈refs744, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs744,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res745
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res744 : Imp [] 744 6 := imp_okE (e:=(744,6)) (E:=[]) (Q:=refs744) (Or.inl rfl) (by decide +kernel) refs744ok
def refs872 : List (Nat × Nat) := [(874, 6), (876, 6)]
theorem refs872ok : ∀ e∈refs872, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs872,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res874
  · exact res876
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res872 : Imp [] 872 6 := imp_okE (e:=(872,6)) (E:=[]) (Q:=refs872) (Or.inl rfl) (by decide +kernel) refs872ok
def refs936 : List (Nat × Nat) := []
theorem refs936ok : ∀ e∈refs936, Imp [] e.1 e.2 := by
  simp [refs936]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res936 : Imp [] 936 7 := imp_okE (e:=(936,7)) (E:=[]) (Q:=refs936) (Or.inl rfl) (by decide +kernel) refs936ok
def refs552 : List (Nat × Nat) := [(682, 6), (744, 6), (745, 6), (872, 6), (874, 6), (876, 6), (554, 7), (556, 7), (618, 7), (936, 7), (2602, 7), (2616, 7), (2664, 8), (2728, 8), (616, 9), (680, 9)]
theorem refs552ok : ∀ e∈refs552, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs552,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res682
  · exact res744
  · exact res745
  · exact res872
  · exact res874
  · exact res876
  · exact res554
  · exact res556
  · exact res618
  · exact res936
  · exact res2602
  · exact res2616
  · exact res2664
  · exact res2728
  · exact res616
  · exact res680
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res552 : Imp [] 552 10 := imp_okE (e:=(552,10)) (E:=[]) (Q:=refs552) (Or.inl rfl) (by decide +kernel) refs552ok
def refs40 : List (Nat × Nat) := [(42, 9), (616, 9), (680, 9), (2152, 9), (2216, 9), (104, 10), (168, 10), (552, 10)]
theorem refs40ok : ∀ e∈refs40, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs40,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res42
  · exact res616
  · exact res680
  · exact res2152
  · exact res2216
  · exact res104
  · exact res168
  · exact res552
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res40 : Imp [] 40 11 := imp_okE (e:=(40,11)) (E:=[]) (Q:=refs40) (Or.inl rfl) (by decide +kernel) refs40ok
def refs240 : List (Nat × Nat) := []
theorem refs240ok : ∀ e∈refs240, Imp [] e.1 e.2 := by
  simp [refs240]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res240 : Imp [] 240 6 := imp_okE (e:=(240,6)) (E:=[]) (Q:=refs240) (Or.inl rfl) (by decide +kernel) refs240ok
def refs690 : List (Nat × Nat) := []
theorem refs690ok : ∀ e∈refs690, Imp [] e.1 e.2 := by
  simp [refs690]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res690 : Imp [] 690 7 := imp_okE (e:=(690,7)) (E:=[]) (Q:=refs690) (Or.inl rfl) (by decide +kernel) refs690ok
def refs176 : List (Nat × Nat) := [(240, 6), (178, 7), (434, 7), (436, 7), (690, 7), (1202, 7), (2225, 7), (2224, 9)]
theorem refs176ok : ∀ e∈refs176, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res240
  · exact res178
  · exact res434
  · exact res436
  · exact res690
  · exact res1202
  · exact res2225
  · exact res2224
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res176 : Imp [] 176 10 := imp_okE (e:=(176,10)) (E:=[]) (Q:=refs176) (Or.inl rfl) (by decide +kernel) refs176ok
def refs48 : List (Nat × Nat) := [(176, 10), (2096, 10)]
theorem refs48ok : ∀ e∈refs48, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res176
  · exact res2096
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res48 : Imp [] 48 11 := imp_okE (e:=(48,11)) (E:=[]) (Q:=refs48) (Or.inl rfl) (by decide +kernel) refs48ok
def refs96 : List (Nat × Nat) := [(98, 10), (104, 10)]
theorem refs96ok : ∀ e∈refs96, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs96,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res98
  · exact res104
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res96 : Imp [] 96 11 := imp_okE (e:=(96,11)) (E:=[]) (Q:=refs96) (Or.inl rfl) (by decide +kernel) refs96ok
def refs224 : List (Nat × Nat) := [(225, 7)]
theorem refs224ok : ∀ e∈refs224, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs224,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res225
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res224 : Imp [] 224 8 := imp_okE (e:=(224,8)) (E:=[]) (Q:=refs224) (Or.inl rfl) (by decide +kernel) refs224ok
def refs160 : List (Nat × Nat) := [(224, 8), (418, 9), (420, 9), (680, 9), (2209, 9), (2210, 9), (2212, 9), (2216, 9), (2224, 9), (161, 10), (162, 10), (164, 10), (168, 10), (176, 10), (2208, 10)]
theorem refs160ok : ∀ e∈refs160, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs160,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res224
  · exact res418
  · exact res420
  · exact res680
  · exact res2209
  · exact res2210
  · exact res2212
  · exact res2216
  · exact res2224
  · exact res161
  · exact res162
  · exact res164
  · exact res168
  · exact res176
  · exact res2208
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res160 : Imp [] 160 11 := imp_okE (e:=(160,11)) (E:=[]) (Q:=refs160) (Or.inl rfl) (by decide +kernel) refs160ok
def refs32 : List (Nat × Nat) := [(98, 10), (104, 10), (161, 10), (162, 10), (164, 10), (168, 10), (290, 10), (34, 11), (36, 11), (40, 11), (48, 11), (96, 11), (160, 11), (2080, 11)]
theorem refs32ok : ∀ e∈refs32, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res98
  · exact res104
  · exact res161
  · exact res162
  · exact res164
  · exact res168
  · exact res290
  · exact res34
  · exact res36
  · exact res40
  · exact res48
  · exact res96
  · exact res160
  · exact res2080
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res32 : Imp [] 32 12 := imp_okE (e:=(32,12)) (E:=[]) (Q:=refs32) (Or.inl rfl) (by decide +kernel) refs32ok
def refs1413 : List (Nat × Nat) := []
theorem refs1413ok : ∀ e∈refs1413, Imp [] e.1 e.2 := by
  simp [refs1413]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1413 : Imp [] 1413 5 := imp_okE (e:=(1413,5)) (E:=[]) (Q:=refs1413) (Or.inl rfl) (by decide +kernel) refs1413ok
def refs397 : List (Nat × Nat) := []
theorem refs397ok : ∀ e∈refs397, Imp [] e.1 e.2 := by
  simp [refs397]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res397 : Imp [] 397 7 := imp_okE (e:=(397,7)) (E:=[]) (Q:=refs397) (Or.inl rfl) (by decide +kernel) refs397ok
def refs901 : List (Nat × Nat) := []
theorem refs901ok : ∀ e∈refs901, Imp [] e.1 e.2 := by
  simp [refs901]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res901 : Imp [] 901 7 := imp_okE (e:=(901,7)) (E:=[]) (Q:=refs901) (Or.inl rfl) (by decide +kernel) refs901ok
def refs389 : List (Nat × Nat) := [(1413, 5), (455, 6), (391, 7), (397, 7), (405, 7), (421, 7), (453, 7), (901, 7)]
theorem refs389ok : ∀ e∈refs389, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs389,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1413
  · exact res455
  · exact res391
  · exact res397
  · exact res405
  · exact res421
  · exact res453
  · exact res901
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res389 : Imp [] 389 9 := imp_okE (e:=(389,9)) (E:=[]) (Q:=refs389) (Or.inl rfl) (by decide +kernel) refs389ok
def refs133 : List (Nat × Nat) := [(197, 9), (389, 9)]
theorem refs133ok : ∀ e∈refs133, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs133,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res197
  · exact res389
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res133 : Imp [] 133 10 := imp_okE (e:=(133,10)) (E:=[]) (Q:=refs133) (Or.inl rfl) (by decide +kernel) refs133ok
def refs393 : List (Nat × Nat) := [(395, 7), (397, 7)]
theorem refs393ok : ∀ e∈refs393, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs393,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res395
  · exact res397
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res393 : Imp [] 393 8 := imp_okE (e:=(393,8)) (E:=[]) (Q:=refs393) (Or.inl rfl) (by decide +kernel) refs393ok
def refs907 : List (Nat × Nat) := []
theorem refs907ok : ∀ e∈refs907, Imp [] e.1 e.2 := by
  simp [refs907]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res907 : Imp [] 907 6 := imp_okE (e:=(907,6)) (E:=[]) (Q:=refs907) (Or.inl rfl) (by decide +kernel) refs907ok
def refs905 : List (Nat × Nat) := [(907, 6)]
theorem refs905ok : ∀ e∈refs905, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs905,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res907
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res905 : Imp [] 905 6 := imp_okE (e:=(905,6)) (E:=[]) (Q:=refs905) (Or.inl rfl) (by decide +kernel) refs905ok
def refs2697 : List (Nat × Nat) := []
theorem refs2697ok : ∀ e∈refs2697, Imp [] e.1 e.2 := by
  simp [refs2697]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2697 : Imp [] 2697 7 := imp_okE (e:=(2697,7)) (E:=[]) (Q:=refs2697) (Or.inl rfl) (by decide +kernel) refs2697ok
def refs649 : List (Nat × Nat) := [(717, 6), (745, 6), (905, 6), (907, 6), (651, 7), (665, 7), (713, 7), (2697, 7)]
theorem refs649ok : ∀ e∈refs649, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs649,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res717
  · exact res745
  · exact res905
  · exact res907
  · exact res651
  · exact res665
  · exact res713
  · exact res2697
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res649 : Imp [] 649 9 := imp_okE (e:=(649,9)) (E:=[]) (Q:=refs649) (Or.inl rfl) (by decide +kernel) refs649ok
def refs137 : List (Nat × Nat) := [(205, 7), (233, 7), (139, 8), (153, 8), (201, 8), (393, 8), (2185, 8), (649, 9)]
theorem refs137ok : ∀ e∈refs137, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs137,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res205
  · exact res233
  · exact res139
  · exact res153
  · exact res201
  · exact res393
  · exact res2185
  · exact res649
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res137 : Imp [] 137 10 := imp_okE (e:=(137,10)) (E:=[]) (Q:=refs137) (Or.inl rfl) (by decide +kernel) refs137ok
def refs1153 : List (Nat × Nat) := [(1169, 8), (3201, 8)]
theorem refs1153ok : ∀ e∈refs1153, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1153,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1169
  · exact res3201
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1153 : Imp [] 1153 9 := imp_okE (e:=(1153,9)) (E:=[]) (Q:=refs1153) (Or.inl rfl) (by decide +kernel) refs1153ok
def refs1154 : List (Nat × Nat) := [(1155, 7), (1202, 7), (1170, 8), (1186, 8)]
theorem refs1154ok : ∀ e∈refs1154, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1154,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res1155
  · exact res1202
  · exact res1170
  · exact res1186
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1154 : Imp [] 1154 9 := imp_okE (e:=(1154,9)) (E:=[]) (Q:=refs1154) (Or.inl rfl) (by decide +kernel) refs1154ok
def refs1152 : List (Nat × Nat) := [(1153, 9), (1154, 9)]
theorem refs1152ok : ∀ e∈refs1152, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs1152,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res1153
  · exact res1154
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res1152 : Imp [] 1152 10 := imp_okE (e:=(1152,10)) (E:=[]) (Q:=refs1152) (Or.inl rfl) (by decide +kernel) refs1152ok
def refs130 : List (Nat × Nat) := [(131, 10), (146, 10)]
theorem refs130ok : ∀ e∈refs130, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs130,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res131
  · exact res146
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res130 : Imp [] 130 11 := imp_okE (e:=(130,11)) (E:=[]) (Q:=refs130) (Or.inl rfl) (by decide +kernel) refs130ok
def refs132 : List (Nat × Nat) := [(133, 10), (148, 10)]
theorem refs132ok : ∀ e∈refs132, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs132,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res133
  · exact res148
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res132 : Imp [] 132 11 := imp_okE (e:=(132,11)) (E:=[]) (Q:=refs132) (Or.inl rfl) (by decide +kernel) refs132ok
def refs136 : List (Nat × Nat) := [(137, 10), (168, 10)]
theorem refs136ok : ∀ e∈refs136, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs136,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res137
  · exact res168
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res136 : Imp [] 136 11 := imp_okE (e:=(136,11)) (E:=[]) (Q:=refs136) (Or.inl rfl) (by decide +kernel) refs136ok
def refs641 : List (Nat × Nat) := [(643, 9)]
theorem refs641ok : ∀ e∈refs641, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs641,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res643
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res641 : Imp [] 641 10 := imp_okE (e:=(641,10)) (E:=[]) (Q:=refs641) (Or.inl rfl) (by decide +kernel) refs641ok
def refs650 : List (Nat × Nat) := [(651, 7), (666, 7)]
theorem refs650ok : ∀ e∈refs650, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs650,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res651
  · exact res666
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res650 : Imp [] 650 8 := imp_okE (e:=(650,8)) (E:=[]) (Q:=refs650) (Or.inl rfl) (by decide +kernel) refs650ok
def refs674 : List (Nat × Nat) := [(682, 6), (675, 7), (690, 7), (738, 7)]
theorem refs674ok : ∀ e∈refs674, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs674,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact res682
  · exact res675
  · exact res690
  · exact res738
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res674 : Imp [] 674 8 := imp_okE (e:=(674,8)) (E:=[]) (Q:=refs674) (Or.inl rfl) (by decide +kernel) refs674ok
def refs706 : List (Nat × Nat) := [(707, 7), (738, 7)]
theorem refs706ok : ∀ e∈refs706, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs706,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res707
  · exact res738
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res706 : Imp [] 706 8 := imp_okE (e:=(706,8)) (E:=[]) (Q:=refs706) (Or.inl rfl) (by decide +kernel) refs706ok
def refs642 : List (Nat × Nat) := [(647, 7), (651, 7), (659, 7), (650, 8), (658, 8), (674, 8), (706, 8), (643, 9)]
theorem refs642ok : ∀ e∈refs642, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs642,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res647
  · exact res651
  · exact res659
  · exact res650
  · exact res658
  · exact res674
  · exact res706
  · exact res643
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res642 : Imp [] 642 10 := imp_okE (e:=(642,10)) (E:=[]) (Q:=refs642) (Or.inl rfl) (by decide +kernel) refs642ok
def refs640 : List (Nat × Nat) := [(641, 10), (642, 10)]
theorem refs640ok : ∀ e∈refs640, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs640,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res641
  · exact res642
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res640 : Imp [] 640 11 := imp_okE (e:=(640,11)) (E:=[]) (Q:=refs640) (Or.inl rfl) (by decide +kernel) refs640ok
def refs909 : List (Nat × Nat) := []
theorem refs909ok : ∀ e∈refs909, Imp [] e.1 e.2 := by
  simp [refs909]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res909 : Imp [] 909 5 := imp_okE (e:=(909,5)) (E:=[]) (Q:=refs909) (Or.inl rfl) (by decide +kernel) refs909ok
def refs645 : List (Nat × Nat) := [(909, 5), (711, 6), (717, 6), (647, 7), (661, 7), (709, 7), (901, 7), (2693, 7)]
theorem refs645ok : ∀ e∈refs645, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs645,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res909
  · exact res711
  · exact res717
  · exact res647
  · exact res661
  · exact res709
  · exact res901
  · exact res2693
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res645 : Imp [] 645 8 := imp_okE (e:=(645,8)) (E:=[]) (Q:=refs645) (Or.inl rfl) (by decide +kernel) refs645ok
def refs129 : List (Nat × Nat) := [(645, 8), (197, 9), (387, 9), (389, 9), (643, 9), (649, 9), (1153, 9), (131, 10), (133, 10), (137, 10), (145, 10), (161, 10), (193, 10), (641, 10), (2177, 10)]
theorem refs129ok : ∀ e∈refs129, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs129,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res645
  · exact res197
  · exact res387
  · exact res389
  · exact res643
  · exact res649
  · exact res1153
  · exact res131
  · exact res133
  · exact res137
  · exact res145
  · exact res161
  · exact res193
  · exact res641
  · exact res2177
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p0 : okS refs129 129 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p1 : okS refs129 129 11 (1,0x7fffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p2 : okS refs129 129 11 (1,0x3800000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p3 : okS refs129 129 11 (1,0x1ffc000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p4 : okS refs129 129 11 (1,0x2000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p5 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft 0x1fff 60) 0xfffffc000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p6 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft 0xe000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p7 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft 0x3f0000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p8 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft 0xffffffffc00000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p9 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff 60) 0xf00000000000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p10 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p11 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p12 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff0000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129_p13 : okS refs129 129 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfff000000000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res129 : Imp [] 129 12 := by
  apply imp_run [(0,FF,1),(1,0x7fffff,1),(1,0x3800000,0),(1,0x1ffc000000,0),(1,0x2000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x1fff 60) 0xfffffc000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xe000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3f0000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xffffffffc00000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff 60) 0xf00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff0000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfff000000000000) 60) 0x0) 60) 0x0),0)] refs129ok (by decide +kernel)
  change ([(0,FF,1),(1,0x7fffff,1),(1,0x3800000,0),(1,0x1ffc000000,0),(1,0x2000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x1fff 60) 0xfffffc000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xe000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x3f0000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xffffffffc00000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff 60) 0xf00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff0000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xfff000000000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs129 129 11) = true
  simp only [List.all_cons,List.all_nil,res129_p0,res129_p1,res129_p2,res129_p3,res129_p4,res129_p5,res129_p6,res129_p7,res129_p8,res129_p9,res129_p10,res129_p11,res129_p12,res129_p13] <;> rfl
def refs128 : List (Nat × Nat) := [(131, 10), (133, 10), (137, 10), (145, 10), (146, 10), (148, 10), (1152, 10), (130, 11), (132, 11), (136, 11), (160, 11), (640, 11), (2176, 11), (129, 12)]
theorem refs128ok : ∀ e∈refs128, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res131
  · exact res133
  · exact res137
  · exact res145
  · exact res146
  · exact res148
  · exact res1152
  · exact res130
  · exact res132
  · exact res136
  · exact res160
  · exact res640
  · exact res2176
  · exact res129
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p0 : okS refs128 128 12 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p1 : okS refs128 128 12 (1,0x3ff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p2 : okS refs128 128 12 (1,0x1fc00,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p3 : okS refs128 128 12 (1,0x7ffffffffe0000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p4 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft 0x3fff 60) 0xf80000000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p5 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft 0xffffffffffc000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p6 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff 60) 0xf00000000000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p7 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p8 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p9 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p10 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p11 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128_p12 : okS refs128 128 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffe000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res128 : Imp [] 128 13 := by
  apply imp_run [(0,FF,1),(1,0x3ff,1),(1,0x1fc00,0),(1,0x7ffffffffe0000,0),(1,(Nat.lor (Nat.shiftLeft 0x3fff 60) 0xf80000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xffffffffffc000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff 60) 0xf00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffe000000) 60) 0x0) 60) 0x0),0)] refs128ok (by decide +kernel)
  change ([(0,FF,1),(1,0x3ff,1),(1,0x1fc00,0),(1,0x7ffffffffe0000,0),(1,(Nat.lor (Nat.shiftLeft 0x3fff 60) 0xf80000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0xffffffffffc000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff 60) 0xf00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffe000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs128 128 12) = true
  simp only [List.all_cons,List.all_nil,res128_p0,res128_p1,res128_p2,res128_p3,res128_p4,res128_p5,res128_p6,res128_p7,res128_p8,res128_p9,res128_p10,res128_p11,res128_p12] <;> rfl
def refs739 : List (Nat × Nat) := []
theorem refs739ok : ∀ e∈refs739, Imp [] e.1 e.2 := by
  simp [refs739]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res739 : Imp [] 739 6 := imp_okE (e:=(739,6)) (E:=[]) (Q:=refs739) (Or.inl rfl) (by decide +kernel) refs739ok
def refs595 : List (Nat × Nat) := []
theorem refs595ok : ∀ e∈refs595, Imp [] e.1 e.2 := by
  simp [refs595]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res595 : Imp [] 595 7 := imp_okE (e:=(595,7)) (E:=[]) (Q:=refs595) (Or.inl rfl) (by decide +kernel) refs595ok
def refs579 : List (Nat × Nat) := [(711, 6), (739, 6), (839, 6), (587, 7), (595, 7), (707, 7), (835, 7), (2627, 7)]
theorem refs579ok : ∀ e∈refs579, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs579,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res711
  · exact res739
  · exact res839
  · exact res587
  · exact res595
  · exact res707
  · exact res835
  · exact res2627
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res579 : Imp [] 579 9 := imp_okE (e:=(579,9)) (E:=[]) (Q:=refs579) (Or.inl rfl) (by decide +kernel) refs579ok
def refs515 : List (Nat × Nat) := [(579, 9), (643, 9)]
theorem refs515ok : ∀ e∈refs515, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs515,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res579
  · exact res643
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res515 : Imp [] 515 10 := imp_okE (e:=(515,10)) (E:=[]) (Q:=refs515) (Or.inl rfl) (by decide +kernel) refs515ok
def refs546 : List (Nat × Nat) := [(610, 9)]
theorem refs546ok : ∀ e∈refs546, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs546,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res610
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res546 : Imp [] 546 9 := imp_okE (e:=(546,9)) (E:=[]) (Q:=refs546) (Or.inl rfl) (by decide +kernel) refs546ok
def refs584 : List (Nat × Nat) := [(585, 9), (616, 9)]
theorem refs584ok : ∀ e∈refs584, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs584,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res585
  · exact res616
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res584 : Imp [] 584 10 := imp_okE (e:=(584,10)) (E:=[]) (Q:=refs584) (Or.inl rfl) (by decide +kernel) refs584ok
def refs648 : List (Nat × Nat) := [(649, 9), (680, 9)]
theorem refs648ok : ∀ e∈refs648, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs648,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res649
  · exact res680
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res648 : Imp [] 648 10 := imp_okE (e:=(648,10)) (E:=[]) (Q:=refs648) (Or.inl rfl) (by decide +kernel) refs648ok
def refs775 : List (Nat × Nat) := [(839, 6)]
theorem refs775ok : ∀ e∈refs775, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs775,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res839
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res775 : Imp [] 775 7 := imp_okE (e:=(775,7)) (E:=[]) (Q:=refs775) (Or.inl rfl) (by decide +kernel) refs775ok
def refs787 : List (Nat × Nat) := []
theorem refs787ok : ∀ e∈refs787, Imp [] e.1 e.2 := by
  simp [refs787]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res787 : Imp [] 787 7 := imp_okE (e:=(787,7)) (E:=[]) (Q:=refs787) (Or.inl rfl) (by decide +kernel) refs787ok
def refs899 : List (Nat × Nat) := [(907, 6)]
theorem refs899ok : ∀ e∈refs899, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs899,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res907
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res899 : Imp [] 899 7 := imp_okE (e:=(899,7)) (E:=[]) (Q:=refs899) (Or.inl rfl) (by decide +kernel) refs899ok
def refs2819 : List (Nat × Nat) := []
theorem refs2819ok : ∀ e∈refs2819, Imp [] e.1 e.2 := by
  simp [refs2819]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2819 : Imp [] 2819 7 := imp_okE (e:=(2819,7)) (E:=[]) (Q:=refs2819) (Or.inl rfl) (by decide +kernel) refs2819ok
def refs771 : List (Nat × Nat) := [(839, 6), (843, 6), (907, 6), (775, 7), (787, 7), (835, 7), (899, 7), (2819, 7)]
theorem refs771ok : ∀ e∈refs771, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs771,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res839
  · exact res843
  · exact res907
  · exact res775
  · exact res787
  · exact res835
  · exact res899
  · exact res2819
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res771 : Imp [] 771 9 := imp_okE (e:=(771,9)) (E:=[]) (Q:=refs771) (Or.inl rfl) (by decide +kernel) refs771ok
def refs768 : List (Nat × Nat) := [(771, 9)]
theorem refs768ok : ∀ e∈refs768, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs768,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res771
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res768 : Imp [] 768 10 := imp_okE (e:=(768,10)) (E:=[]) (Q:=refs768) (Or.inl rfl) (by decide +kernel) refs768ok
def refs582 : List (Nat × Nat) := [(711, 6), (839, 6)]
theorem refs582ok : ∀ e∈refs582, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs582,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res711
  · exact res839
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res582 : Imp [] 582 8 := imp_okE (e:=(582,8)) (E:=[]) (Q:=refs582) (Or.inl rfl) (by decide +kernel) refs582ok
def refs518 : List (Nat × Nat) := [(647, 7), (582, 8)]
theorem refs518ok : ∀ e∈refs518, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs518,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res647
  · exact res582
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res518 : Imp [] 518 8 := imp_okE (e:=(518,8)) (E:=[]) (Q:=refs518) (Or.inl rfl) (by decide +kernel) refs518ok
def refs837 : List (Nat × Nat) := [(839, 6)]
theorem refs837ok : ∀ e∈refs837, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs837,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res839
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res837 : Imp [] 837 6 := imp_okE (e:=(837,6)) (E:=[]) (Q:=refs837) (Or.inl rfl) (by decide +kernel) refs837ok
def refs588 : List (Nat × Nat) := [(717, 6)]
theorem refs588ok : ∀ e∈refs588, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs588,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res717
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res588 : Imp [] 588 7 := imp_okE (e:=(588,7)) (E:=[]) (Q:=refs588) (Or.inl rfl) (by decide +kernel) refs588ok
def refs580 : List (Nat × Nat) := [(711, 6), (837, 6), (588, 7), (709, 7), (868, 7), (2644, 7), (2660, 7), (582, 8)]
theorem refs580ok : ∀ e∈refs580, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs580,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res711
  · exact res837
  · exact res588
  · exact res709
  · exact res868
  · exact res2644
  · exact res2660
  · exact res582
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res580 : Imp [] 580 9 := imp_okE (e:=(580,9)) (E:=[]) (Q:=refs580) (Or.inl rfl) (by decide +kernel) refs580ok
def refs845 : List (Nat × Nat) := []
theorem refs845ok : ∀ e∈refs845, Imp [] e.1 e.2 := by
  simp [refs845]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res845 : Imp [] 845 5 := imp_okE (e:=(845,5)) (E:=[]) (Q:=refs845) (Or.inl rfl) (by decide +kernel) refs845ok
def refs789 : List (Nat × Nat) := []
theorem refs789ok : ∀ e∈refs789, Imp [] e.1 e.2 := by
  simp [refs789]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res789 : Imp [] 789 6 := imp_okE (e:=(789,6)) (E:=[]) (Q:=refs789) (Or.inl rfl) (by decide +kernel) refs789ok
def refs2821 : List (Nat × Nat) := []
theorem refs2821ok : ∀ e∈refs2821, Imp [] e.1 e.2 := by
  simp [refs2821]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2821 : Imp [] 2821 5 := imp_okE (e:=(2821,5)) (E:=[]) (Q:=refs2821) (Or.inl rfl) (by decide +kernel) refs2821ok
def refs773 : List (Nat × Nat) := [(845, 5), (909, 5), (2821, 5), (789, 6), (837, 6), (839, 6), (775, 7), (901, 7)]
theorem refs773ok : ∀ e∈refs773, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs773,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res845
  · exact res909
  · exact res2821
  · exact res789
  · exact res837
  · exact res839
  · exact res775
  · exact res901
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res773 : Imp [] 773 8 := imp_okE (e:=(773,8)) (E:=[]) (Q:=refs773) (Or.inl rfl) (by decide +kernel) refs773ok
def refs933 : List (Nat × Nat) := []
theorem refs933ok : ∀ e∈refs933, Imp [] e.1 e.2 := by
  simp [refs933]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res933 : Imp [] 933 6 := imp_okE (e:=(933,6)) (E:=[]) (Q:=refs933) (Or.inl rfl) (by decide +kernel) refs933ok
def refs806 : List (Nat × Nat) := [(870, 6)]
theorem refs806ok : ∀ e∈refs806, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs806,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res870
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res806 : Imp [] 806 7 := imp_okE (e:=(806,7)) (E:=[]) (Q:=refs806) (Or.inl rfl) (by decide +kernel) refs806ok
def refs820 : List (Nat × Nat) := []
theorem refs820ok : ∀ e∈refs820, Imp [] e.1 e.2 := by
  simp [refs820]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res820 : Imp [] 820 7 := imp_okE (e:=(820,7)) (E:=[]) (Q:=refs820) (Or.inl rfl) (by decide +kernel) refs820ok
def refs932 : List (Nat × Nat) := [(933, 6)]
theorem refs932ok : ∀ e∈refs932, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs932,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res933
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res932 : Imp [] 932 7 := imp_okE (e:=(932,7)) (E:=[]) (Q:=refs932) (Or.inl rfl) (by decide +kernel) refs932ok
def refs2852 : List (Nat × Nat) := []
theorem refs2852ok : ∀ e∈refs2852, Imp [] e.1 e.2 := by
  simp [refs2852]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2852 : Imp [] 2852 7 := imp_okE (e:=(2852,7)) (E:=[]) (Q:=refs2852) (Or.inl rfl) (by decide +kernel) refs2852ok
def refs804 : List (Nat × Nat) := [(870, 6), (876, 6), (933, 6), (806, 7), (820, 7), (868, 7), (932, 7), (2852, 7)]
theorem refs804ok : ∀ e∈refs804, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs804,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res870
  · exact res876
  · exact res933
  · exact res806
  · exact res820
  · exact res868
  · exact res932
  · exact res2852
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res804 : Imp [] 804 9 := imp_okE (e:=(804,9)) (E:=[]) (Q:=refs804) (Or.inl rfl) (by decide +kernel) refs804ok
def refs2646 : List (Nat × Nat) := []
theorem refs2646ok : ∀ e∈refs2646, Imp [] e.1 e.2 := by
  simp [refs2646]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2646 : Imp [] 2646 6 := imp_okE (e:=(2646,6)) (E:=[]) (Q:=refs2646) (Or.inl rfl) (by decide +kernel) refs2646ok
def refs2652 : List (Nat × Nat) := []
theorem refs2652ok : ∀ e∈refs2652, Imp [] e.1 e.2 := by
  simp [refs2652]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2652 : Imp [] 2652 6 := imp_okE (e:=(2652,6)) (E:=[]) (Q:=refs2652) (Or.inl rfl) (by decide +kernel) refs2652ok
def refs2709 : List (Nat × Nat) := []
theorem refs2709ok : ∀ e∈refs2709, Imp [] e.1 e.2 := by
  simp [refs2709]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2709 : Imp [] 2709 6 := imp_okE (e:=(2709,6)) (E:=[]) (Q:=refs2709) (Or.inl rfl) (by decide +kernel) refs2709ok
def refs2708 : List (Nat × Nat) := [(2709, 6)]
theorem refs2708ok : ∀ e∈refs2708, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2708,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2709
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2708 : Imp [] 2708 7 := imp_okE (e:=(2708,7)) (E:=[]) (Q:=refs2708) (Or.inl rfl) (by decide +kernel) refs2708ok
def refs2836 : List (Nat × Nat) := []
theorem refs2836ok : ∀ e∈refs2836, Imp [] e.1 e.2 := by
  simp [refs2836]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2836 : Imp [] 2836 7 := imp_okE (e:=(2836,7)) (E:=[]) (Q:=refs2836) (Or.inl rfl) (by decide +kernel) refs2836ok
def refs2580 : List (Nat × Nat) := [(2582, 6), (2646, 6), (2652, 6), (2709, 6), (2612, 7), (2644, 7), (2708, 7), (2836, 7)]
theorem refs2580ok : ∀ e∈refs2580, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2580,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2582
  · exact res2646
  · exact res2652
  · exact res2709
  · exact res2612
  · exact res2644
  · exact res2708
  · exact res2836
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2580 : Imp [] 2580 9 := imp_okE (e:=(2580,9)) (E:=[]) (Q:=refs2580) (Or.inl rfl) (by decide +kernel) refs2580ok
def refs2662 : List (Nat × Nat) := []
theorem refs2662ok : ∀ e∈refs2662, Imp [] e.1 e.2 := by
  simp [refs2662]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2662 : Imp [] 2662 5 := imp_okE (e:=(2662,5)) (E:=[]) (Q:=refs2662) (Or.inl rfl) (by decide +kernel) refs2662ok
def refs2668 : List (Nat × Nat) := []
theorem refs2668ok : ∀ e∈refs2668, Imp [] e.1 e.2 := by
  simp [refs2668]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2668 : Imp [] 2668 6 := imp_okE (e:=(2668,6)) (E:=[]) (Q:=refs2668) (Or.inl rfl) (by decide +kernel) refs2668ok
def refs2725 : List (Nat × Nat) := []
theorem refs2725ok : ∀ e∈refs2725, Imp [] e.1 e.2 := by
  simp [refs2725]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2725 : Imp [] 2725 6 := imp_okE (e:=(2725,6)) (E:=[]) (Q:=refs2725) (Or.inl rfl) (by decide +kernel) refs2725ok
def refs2724 : List (Nat × Nat) := [(2725, 6)]
theorem refs2724ok : ∀ e∈refs2724, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2724,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact res2725
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2724 : Imp [] 2724 7 := imp_okE (e:=(2724,7)) (E:=[]) (Q:=refs2724) (Or.inl rfl) (by decide +kernel) refs2724ok
def refs2596 : List (Nat × Nat) := [(2662, 5), (2668, 6), (2725, 6), (2598, 7), (2612, 7), (2660, 7), (2724, 7), (2852, 7)]
theorem refs2596ok : ∀ e∈refs2596, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs2596,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res2662
  · exact res2668
  · exact res2725
  · exact res2598
  · exact res2612
  · exact res2660
  · exact res2724
  · exact res2852
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2596 : Imp [] 2596 9 := imp_okE (e:=(2596,9)) (E:=[]) (Q:=refs2596) (Or.inl rfl) (by decide +kernel) refs2596ok
def refs516 : List (Nat × Nat) := [(518, 8), (582, 8), (645, 8), (773, 8), (580, 9), (804, 9), (2580, 9), (2596, 9)]
theorem refs516ok : ∀ e∈refs516, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs516,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res518
  · exact res582
  · exact res645
  · exact res773
  · exact res580
  · exact res804
  · exact res2580
  · exact res2596
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res516 : Imp [] 516 11 := imp_okE (e:=(516,11)) (E:=[]) (Q:=refs516) (Or.inl rfl) (by decide +kernel) refs516ok
def refs547 : List (Nat × Nat) := [(2595, 6), (675, 7)]
theorem refs547ok : ∀ e∈refs547, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs547,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact res2595
  · exact res675
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res547 : Imp [] 547 8 := imp_okE (e:=(547,8)) (E:=[]) (Q:=refs547) (Or.inl rfl) (by decide +kernel) refs547ok
def refs931 : List (Nat × Nat) := []
theorem refs931ok : ∀ e∈refs931, Imp [] e.1 e.2 := by
  simp [refs931]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res931 : Imp [] 931 6 := imp_okE (e:=(931,6)) (E:=[]) (Q:=refs931) (Or.inl rfl) (by decide +kernel) refs931ok
def refs818 : List (Nat × Nat) := []
theorem refs818ok : ∀ e∈refs818, Imp [] e.1 e.2 := by
  simp [refs818]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res818 : Imp [] 818 7 := imp_okE (e:=(818,7)) (E:=[]) (Q:=refs818) (Or.inl rfl) (by decide +kernel) refs818ok
def refs2850 : List (Nat × Nat) := []
theorem refs2850ok : ∀ e∈refs2850, Imp [] e.1 e.2 := by
  simp [refs2850]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res2850 : Imp [] 2850 7 := imp_okE (e:=(2850,7)) (E:=[]) (Q:=refs2850) (Or.inl rfl) (by decide +kernel) refs2850ok
def refs802 : List (Nat × Nat) := [(870, 6), (874, 6), (931, 6), (806, 7), (818, 7), (866, 7), (930, 7), (2850, 7)]
theorem refs802ok : ∀ e∈refs802, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs802,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res870
  · exact res874
  · exact res931
  · exact res806
  · exact res818
  · exact res866
  · exact res930
  · exact res2850
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res802 : Imp [] 802 9 := imp_okE (e:=(802,9)) (E:=[]) (Q:=refs802) (Or.inl rfl) (by decide +kernel) refs802ok
def refs544 : List (Nat × Nat) := [(554, 7), (547, 8), (673, 8), (674, 8), (546, 9), (610, 9), (616, 9), (680, 9), (802, 9), (804, 9), (2594, 9), (2596, 9), (2608, 9), (552, 10)]
theorem refs544ok : ∀ e∈refs544, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs544,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res554
  · exact res547
  · exact res673
  · exact res674
  · exact res546
  · exact res610
  · exact res616
  · exact res680
  · exact res802
  · exact res804
  · exact res2594
  · exact res2596
  · exact res2608
  · exact res552
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p0 : okS refs544 544 11 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p1 : okS refs544 544 11 (1,0x7fffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p2 : okS refs544 544 11 (1,0x1f800000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p3 : okS refs544 544 11 (1,0x7fe0000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p4 : okS refs544 544 11 (1,0x8000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p5 : okS refs544 544 11 (1,0x7fff0000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p6 : okS refs544 544 11 (1,0x80000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p7 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0x1ff 60) 0xf00000000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p8 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0x3e00 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p9 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0x7c000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p10 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0xf80000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p11 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0x1f000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p12 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0xfffffe0000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p13 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0xf0000000000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p14 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p15 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xe00000000000000) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p16 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p17 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f80 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p18 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p19 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffffc000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p20 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f8000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p21 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffc00000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p22 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544_p23 : okS refs544 544 11 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res544 : Imp [] 544 12 := by
  apply imp_run [(0,FF,1),(1,0x7fffff,1),(1,0x1f800000,0),(1,0x7fe0000000,0),(1,0x8000000000,0),(1,0x7fff0000000000,0),(1,0x80000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x1ff 60) 0xf00000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x3e00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7c000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xf80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1f000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xfffffe0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xf0000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xe00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f80 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffffc000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f8000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffc00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0)] refs544ok (by decide +kernel)
  change ([(0,FF,1),(1,0x7fffff,1),(1,0x1f800000,0),(1,0x7fe0000000,0),(1,0x8000000000,0),(1,0x7fff0000000000,0),(1,0x80000000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x1ff 60) 0xf00000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x3e00 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7c000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xf80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x1f000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xfffffe0000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0xf0000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xe00000000000000) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f80 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffffc000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f8000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffc00000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100000000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe00000000000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs544 544 11) = true
  simp only [List.all_cons,List.all_nil,res544_p0,res544_p1,res544_p2,res544_p3,res544_p4,res544_p5,res544_p6,res544_p7,res544_p8,res544_p9,res544_p10,res544_p11,res544_p12,res544_p13,res544_p14,res544_p15,res544_p16,res544_p17,res544_p18,res544_p19,res544_p20,res544_p21,res544_p22,res544_p23] <;> rfl
def refs512 : List (Nat × Nat) := [(546, 9), (515, 10), (552, 10), (584, 10), (641, 10), (642, 10), (648, 10), (768, 10), (516, 11), (640, 11), (2560, 11), (544, 12)]
theorem refs512ok : ∀ e∈refs512, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs512,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res546
  · exact res515
  · exact res552
  · exact res584
  · exact res641
  · exact res642
  · exact res648
  · exact res768
  · exact res516
  · exact res640
  · exact res2560
  · exact res544
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p0 : okS refs512 512 12 (0,FF,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p1 : okS refs512 512 12 (1,0x3,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p2 : okS refs512 512 12 (1,0x4,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p3 : okS refs512 512 12 (1,0x18,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p4 : okS refs512 512 12 (1,0x20,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p5 : okS refs512 512 12 (1,0xfffc0,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p6 : okS refs512 512 12 (1,0x100000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p7 : okS refs512 512 12 (1,0x3fffffe00000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p8 : okS refs512 512 12 (1,0xffc00000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p9 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft 0x7ffff 60) 0xf00000000000000),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p10 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft 0x80000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p11 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft 0x7fffffffff00000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p12 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft 0x800000000000000 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p13 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p14 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000000 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512_p15 : okS refs512 512 12 (1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffe0000000000) 60) 0x0) 60) 0x0),0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res512 : Imp [] 512 13 := by
  apply imp_run [(0,FF,1),(1,0x3,1),(1,0x4,0),(1,0x18,0),(1,0x20,0),(1,0xfffc0,0),(1,0x100000,0),(1,0x3fffffe00000,0),(1,0xffc00000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x7ffff 60) 0xf00000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffffffff00000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x800000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffe0000000000) 60) 0x0) 60) 0x0),0)] refs512ok (by decide +kernel)
  change ([(0,FF,1),(1,0x3,1),(1,0x4,0),(1,0x18,0),(1,0x20,0),(1,0xfffc0,0),(1,0x100000,0),(1,0x3fffffe00000,0),(1,0xffc00000000000,0),(1,(Nat.lor (Nat.shiftLeft 0x7ffff 60) 0xf00000000000000),0),(1,(Nat.lor (Nat.shiftLeft 0x80000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x7fffffffff00000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft 0x800000000000000 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000000 60) 0x0) 60) 0x0),0),(1,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffe0000000000) 60) 0x0) 60) 0x0),0)] : List (Nat × Nat × Nat)).all (okS refs512 512 12) = true
  simp only [List.all_cons,List.all_nil,res512_p0,res512_p1,res512_p2,res512_p3,res512_p4,res512_p5,res512_p6,res512_p7,res512_p8,res512_p9,res512_p10,res512_p11,res512_p12,res512_p13,res512_p14,res512_p15] <;> rfl
def refs0 : List (Nat × Nat) := [(1024, 10), (3, 11), (17, 11), (18, 11), (4, 12), (32, 12), (64, 12), (2048, 12), (128, 13), (512, 13)]
theorem refs0ok : ∀ e∈refs0, Imp [] e.1 e.2 := by
  intro e h
  simp only [refs0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact res1024
  · exact res3
  · exact res17
  · exact res18
  · exact res4
  · exact res32
  · exact res64
  · exact res2048
  · exact res128
  · exact res512
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem res0 : Imp [] 0 14 := imp_okE (e:=(0,14)) (E:=[]) (Q:=refs0) (Or.inl rfl) (by decide +kernel) refs0ok
def C0 : Circuit := ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.and, [24, 23]⟩], 25⟩
theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem engine_credit_artemkolmykov_V_meta_124867_k14 : True := trivial
end PEqualNP.Outside.V_meta_125151__k14_aux
open PEqualNP.Outside.V_meta_125151__k14_aux in
theorem PEqualNP.Outside.V_meta_125151__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16899229195 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16899229195 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨C0, ok0, by decide +kernel, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro D fan _ hnot right
  by_contra hlt
  exact res0 D.size (by omega) (onRows D fan hnot right)
