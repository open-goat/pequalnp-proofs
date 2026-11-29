import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60061
def appendWord (high low : ℕ) : ℕ := (high <<< 60) ||| low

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
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 8) (hb : rb ≤ 8) (ha' : ra' ≤ 8) (hb' : rb' ≤ 8)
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
def NN : Nat := 883
def AA : Nat := (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord 0x3fffff7 0xffffefbfffff7ff) 0xffefbfffff7ffff) 0xeefffffdf7ffffd) 0xf7defffffbdf77d) 0xbeffff6dffed6d5) 0x7ffab7ffad7ffb7) 0xffb5b55ffeadffe) 0xb5ffedffedaad7f) 0xfadafff7ffadaab) 0xffd7ffbffdb6fff) 256)
def HX : Nat := (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord 0x920012 0x92a800548005280) 0x48004a4aa00152) 0x14a0012001255) 0x280052500080052) 0x554002800400249) 268)
def HY : Nat := (Nat.shiftLeft (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord 32768 0x10000020800001) 19) 0x104000008000011) 0x2080000208) 0x210000042088241) 608)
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
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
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
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
def segsX : List (ℕ × ℕ) := [(255, 268), (268, 271), (271, 274), (274, 277), (277, 290), (290, 303), (303, 305), (305, 318), (318, 320), (320, 322), (322, 324), (324, 326), (326, 329), (329, 332), (332, 334), (334, 347), (347, 360), (360, 362), (362, 365), (365, 368), (368, 370), (370, 383), (383, 385), (385, 388), (388, 390), (390, 392), (392, 394), (394, 397), (397, 400), (400, 413), (413, 416), (416, 429), (429, 431), (431, 434), (434, 436), (436, 449), (449, 452), (452, 454), (454, 456), (456, 469), (469, 471), (471, 473), (473, 475), (475, 478), (478, 481), (481, 483), (483, 486), (486, 499), (499, 502), (502, 515), (515, 517), (517, 520), (520, 522), (522, 535), (535, 538), (538, 540), (540, 542), (542, 555), (555, 557), (557, 559), (559, 561), (561, 564), (564, 567), (567, 569), (569, 572), (572, 585), (585, 588), (588, 591)]
def segsY : List (ℕ × ℕ) := [(591, 608), (608, 614), (614, 617), (617, 623), (623, 627), (627, 633), (633, 638), (638, 660), (660, 665), (665, 671), (671, 677), (677, 699), (699, 705), (705, 728), (728, 732), (732, 755), (755, 778), (778, 784), (784, 807), (807, 830), (830, 836), (836, 859), (859, 882)]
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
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
  have : Std.Symm (fun a c : L_meta_60061.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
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
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_60061.X.s e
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
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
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
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool,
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
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60061.X.s e))
end sound
def rawP : List ℕ := [(appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord 0x3ffffe0 0x7c1f0f800000001) 26) 0x100001210021003) 26) 0x100001210021003) 25) 0x90500200180044) 0x8801000c49003) 220) 34963) 0x3126081089302) 0x32608108930210) 0xa6204224c102111) 0xc104214ab381f07) 0xc3e089300000001) 20) 0x2100037ff80) 0x40000000008400) 0xdffe008000021a) 0x7ff802880010) 0x3ffdb6fffaaaa) 0xaaaaaaaaaaaaaaa) 0xaaaaaaaaaaaaaaa) 0xaaaaaaaaaaaaaaa) 0xaaaaaaaaaaaaaaa), (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord 16383 0xff00000003fffff) 47) 0x1fffff) 0x1f03ffffef001f) 0x600000032430010) 0x490c8c914b0918c) 0x918004128323285) 0x2c286328600084a) 0x14909438a188228) 0x50c4a1c50c61945) 229) 0x100245a) 0xa048000102441aa) 0x480000124000148) 0x40004902108aa80) 0x7c0108d53c007d8) 0x240c00000c10) 0x230002c000300) 0x3040008c000b) 12) 0xc00002210002c2) 0xfff000218a00017) 0xff800186000cccc) 0xccccccccccccccc) 0xccccccccccccccc) 0xccccccccccccccc) 0xccccccccccccccc), (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord 0x1ffff 0xf800000001fffff) 0x7c003ffffef7dc0) 0xb0080) 0x4ca00549405c0) 0x58020001328015) 0x250170016020b00) 0x94b60130098902a) 0x4e009804c6c015) 229) 0x2110800) 0xc2101022108040c) 0x101021208252d90) 0x84120414a8c9f) 12) 0x18c993df7000011) 0x80000006000002) 0x80002d7ff800001) 0x800000a0000b5ff) 0xe0000182c0002d8) 0x2c0abffc0) 0x1b0000f0f0) 0xf0f0f0f0f0f0f0f) 0xf0f0f0f0f0f0f0) 0xf0f0f0f0f0f0f0f) 0xf0f0f0f0f0f0f0), (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord 127 0xfffe03ffffefbef) 26) 3) 16) 0x80145201c000180) 0x18000200514807) 0x600060804a0) 0x1c0000300185b40) 0x14002801424807) 259) 0x84482060904408) 0x848210610440848) 0x82108c050a53388) 0x31991befbc4220) 0x300200804448200) 0x200800056fff) 18) 0x200800056f) 0xff0000000006016) 0xbffc0000000016d) 25) 0x1b6fffff00) 0xff00ff00ff00ff0) 0xff00ff00ff00ff) 0xff00ff00ff00f) 0xf00ff00ff00ff00), (Nat.shiftLeft (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord 0x3ffff 0xf0000000fffffdf) 79) 0x28200) 0x201600014000140) 0x14080080580005) 0x50005069400) 0x240000480240490) 0x16002c01600005) 241) 0x10881c1810) 0x38811081c218038) 0x8318f1c2110380c) 0x623f3e4201e0410) 0x8403c084211088) 0x81c00001800afff) 35) 0x30015ffe00) 3496) 45) 0xaabffd7ffbffc00) 0xffff0000ffff) 12) 0xffff0000ffff00) 0xffff0000ffff0) 0xffff0000ffff) 16), (Nat.shiftLeft (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord 16383 0xff00000003fffff) 19) 0x1fffffbfffff7) 89) 1554) 0x60d6904b0004b00) 0x4b004b035a414c) 0x14c0014c014c0) 0x9a88570090ae057) 18) 0xac01580ac0002b) 225) 0x2f8070) 0x1000e0020f87001) 0xe001087f0210f) 0xe0e001e000000f0) 0x4104001e008401) 0x108007060000d6d) 26) 3437) 19) 27) 0x55afff5b5ffefff) 51) 0xffffffff) 12) 0xffffffff00) 0xffffffff0) 0xffffffff) 32), (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft 0x7ffffefffffdf 136) 72) 0x700000018000180) 0x18001804a688e) 0x10e0040e010e0) 0x3000006003) 19) 0xc001800c00003) 214) 384) 0x3c03007804187fc) 0x30ff807d07c002) 0xf800041f000420) 0xf800410441f0008) 0x41100843c036fff) 52) 0x1adaaff) 0xf56fff5afff6fff) 97) 4095) 0xfffffffffffff00) 15) 0xfffffffffffffff) 64), (Nat.shiftLeft (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft (appendWord (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (appendWord (appendWord (appendWord (appendWord (Nat.shiftLeft 0x7ffffefffffdf 186) 36) 0xe004a68b8001380) 0x4380138000000c) 0xc0000c000c0) 0x3000006003) 19) 0xc001800c00003) 228) 0x1ffc00) 0x3ff8007df80003f) 14) 0x107e0000fc00001) 0xf800020fc000208) 0x21f800042088041) 0xf000dbffdadaaff) 0xf56fff5afff6fff) 179) 255) 0xfffffffffffffff) 0xfffffffffffffff) 128)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord (appendWord 0x3fffff7ffff 0xefbfffff7ffffef) 0xbfffff7ffffeeff) 0xfffdf7ffffdf7de) 0xfffffbdf77dbeff) 0xff6dffed6d57ffa) 0xb7ffad7ffb7ffb5) 0xb55ffeadffeb5ff) 0xedffedaad7ffada) 0xfff7ffadaabffd7) 0xffbffdb6fffffff) 0xfffffffffffffff) 0xffffefffffffaff) 0xfffffefffffffaf) 0xffeffeefefeaa00)
def zeroKz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def kz (Z : ℕ) : ℕ :=
  if Z < 256 then zeroKz Z else
  (List.range 8).foldr (fun i x =>
    if Z.testBit (i+8) then
      let w := rawP.getD i 0
      x ||| (FULL ^^^ (w &&& FULL)) ||| (AA &&& (FULL ^^^ ((w >>> NN) &&& FULL)))
    else x) (zeroKz (Z%256))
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
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 8 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 8 := rfl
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
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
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
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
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
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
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
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
    have : Std.Symm (fun a b : L_meta_60061.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60061.X.s e)) hpb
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
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => mFull (selT M t))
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
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 6 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 6 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩]
set_option maxRecDepth 100000 in
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC, 23⟩ (List.ofFn x) = f x := by decide +kernel
open PEqualNP.CircuitLowerBounds

def rowIndex (x : Fin 8 → Bool) : ℕ := 1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat + 32 * (x 5).toNat + 64 * (x 6).toNat + 128 * (x 7).toNat

abbrev ordered (positive a b : Bool) : Prop := (bif positive then a && !b else b && !a) = false

lemma inputOrder : ∀ (x : Fin 8 → Bool) (i : Fin 8), ordered (f x)
    (((rawP.getD i.val 0) &&& mz 0).testBit (rowIndex x)) (x i) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

lemma targetRow : ∀ x : Fin 8 → Bool, (tz 0).testBit (rowIndex x) = f x := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

lemma orderOp : ∀ p d a b c e : Bool, ordered p a c → ordered p b e →
    ordered p (bif d then a || b else a && b) (bif d then c || e else c && e) := by decide

lemma orderTarget (a b : Bool) (h : ordered a a b) : b = a := by
  cases a <;> cases b <;> simp_all [ordered]

def monoGates (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

def wires (gs : List Gate) (x : Fin 8 → Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)

lemma wires_add (gs : List Gate) (g : Gate) (x : Fin 8 → Bool) :
    wires (gs ++ [g]) x = wires gs x ++ [g.op.eval (g.inputs.map fun i => (wires gs x).getD i false)] := by
  simp [wires, List.foldl_append]

lemma wires_len (gs : List Gate) (x : Fin 8 → Bool) : (wires gs x).length = 8 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => simp [wires_add, ih, Nat.add_assoc]

def realizes (gs : List Gate) (w : ℕ) : Prop :=
  ∃ i < 8 + gs.length, ∀ x : Fin 8 → Bool,
    ordered (f x) (w.testBit (rowIndex x)) ((wires gs x).getD i false)

lemma realizes_keep {gs : List Gate} {w : ℕ} (h : realizes gs w) (g : Gate) :
    realizes (gs ++ [g]) w := by
  obtain ⟨i, hi, hr⟩ := h
  refine ⟨i, by simp; omega, fun x => ?_⟩
  rw [wires_add, List.getD_append _ _ _ _ (by rw [wires_len]; exact hi)]
  exact hr x

def binaryGate (d : Bool) (i j : ℕ) : Gate := ⟨bif d then GateOp.or else GateOp.and, [i,j]⟩

lemma realizes_op {gs : List Gate} {a b : ℕ} (ha : realizes gs a) (hb : realizes gs b) (d : Bool) :
    ∃ g : Gate, ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      realizes (gs ++ [g]) (op d a b) := by
  obtain ⟨i, _, hi⟩ := ha
  obtain ⟨j, _, hj⟩ := hb
  refine ⟨binaryGate d i j, by cases d <;> simp [binaryGate], 8 + gs.length, by simp, fun x => ?_⟩
  rw [wires_add, List.getD_append_right _ _ _ _ (by rw [wires_len]), wires_len, Nat.sub_self, op_bit]
  have h := orderOp (f x) d _ _ _ _ (hi x) (hj x)
  cases d <;> simpa [binaryGate, GateOp.eval] using h

def monoResult (q : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), monoGates gs ∧ gs.length ≤ q ∧
    ∀ x : Fin 8 → Bool, (wires gs x).getD o false = f x

lemma liveMono {k t : ℕ} {S : Finset ℕ} (h : Live Z0 (mz 0) (tz 0) k t S) :
    t = 0 → ∀ gs : List Gate, monoGates gs → (∀ a ∈ S, realizes gs a) → monoResult (gs.length + k) := by
  induction h with
  | stop =>
    intro _ gs hg hr
    obtain ⟨i, _, hi⟩ := hr (tz 0) (by simp)
    refine ⟨gs, i, hg, by omega, fun x => ?_⟩
    exact orderTarget _ _ (targetRow x ▸ hi x)
  | un _ ih => intro h; omega
  | @bi k t d a b U _ _ _ ih =>
    intro ht gs hg hr
    obtain ⟨g, hg', hw⟩ := realizes_op (hr a (by simp)) (hr b (by simp)) d
    have hnext : monoGates (gs ++ [g]) := by
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hg y h
      · obtain rfl := List.mem_singleton.1 h
        exact hg'
    have finish := ih ht (gs ++ [g]) hnext (by
      intro w hw'
      rcases Finset.mem_insert.1 hw' with e | e
      · exact e ▸ hw
      · exact realizes_keep (hr w (by simp [e])) g)
    convert finish using 1
    simp
    omega

lemma initialMono {k : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ WZ [] 0)
    (hl : Live Z0 (mz 0) (tz 0) k 0 S) : monoResult k := by
  have h := liveMono hl rfl [] (by simp [monoGates]) (by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := hs ha
    simp only [rawL, List.map_nil, List.append_nil] at hw
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
    let j : Fin 8 := ⟨i, by simpa only [rawP_len] using hi⟩
    refine ⟨i, by simpa only [List.length_nil, Nat.add_zero] using j.isLt, fun x => ?_⟩
    have hget : rawP.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he
    have ht := inputOrder x j
    change ordered (f x) (((rawP.getD i 0) &&& mz 0).testBit (rowIndex x)) (x j) at ht
    rw [hget] at ht
    change ordered _ _ ((List.ofFn x).getD i false)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (List.ofFn x).length by simpa only [List.length_ofFn] using j.isLt)]
    simpa only [Option.getD_some, List.getElem_ofFn] using ht)
  simpa using h

inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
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
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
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
end sound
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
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
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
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
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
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
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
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
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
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
        have : a.s = c.s := congrArg L_meta_60061.X.s e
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
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool,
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
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60061.X.s e))
end sound
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 8) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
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
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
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
    have : Std.Symm (fun a b : L_meta_60061.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60061.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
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
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 16) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 16) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk

lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HasGrade t (z,h-t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  change q < h-t+u at hq
  have huq := st.signCount
  obtain ⟨k,v,S,hk,_,_,hS,hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)

lemma imp_reject0 {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, Imp [] e.1 e.2) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L - 1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := hSW hx
    rw [Nat.and_assoc, Nat.and_self]
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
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
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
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
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

theorem imp_of_g1 {Q Q1 : List (ℕ × ℕ)} {Z L : ℕ}
    (hp : pOk Z Q = true) (hp1 : pOk Z Q1 = true) (hL : L ≤ 16)
    (hI : ∀ e ∈ Q, Imp [] e.1 e.2) (hG : ∀ e ∈ Q1, HasGrade 1 e)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L,
      if t = 1 then
        ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, BinarySearch.chk [] Q1 Z (L - 1) 1 p.1 p.2 = false
      else
        ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z (L - 1) t p.1 p.2 = false) :
    Imp [] Z L := by
  intro q hq hsol
  have hp' := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp'
  obtain ⟨⟨hp0, hp1'⟩, hp2⟩ := hp'
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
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
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1') hbd
  have hSW : (S : Set ℕ) ⊆ WZ [] Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    have h3 : mz e.1 &&& mz Z = mz e.1 := Nat.eq_of_beq_eq_true a
    obtain ⟨q', hq', hs'⟩ := hm.const h3 (by rw [tz_sub h3]; exact nb b) (by rw [tz_sub h3]; exact nb c)
    rw [tz_sub h3] at hs'
    exact hI e he q' (by omega) (hs'.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  · have hlow : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
      fun j hj => Nat.find_min hex (by omega)
    by_cases ht1 : t = 1
    · subst ht1
      have hbt := hb 1 (by omega)
      rw [if_pos rfl] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact BinarySearch.rejectMinimum hp1 hL (by omega) hG hSW hl hlow M hMf hchk
    · have hbt := hb t (by omega)
      rw [if_neg ht1] at hbt
      obtain ⟨M, hMf, hchk⟩ := hbt
      exact imp_reject0 hp hL (by omega) hI hSW hl hlow M hMf hchk

noncomputable def okTG1 (Q Q1 : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool :=
  ts.all (fun t => bif Nat.beq t 1 then !BinarySearch.chk [] Q1 Z (L - 1) 1 FF 1 else !chk [] Q Z (L - 1) t FF 1)

noncomputable def okEG1 (Q Q1 : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  pOk e.1 Q && pOk e.1 Q1 && Nat.ble e.2 16 &&
    (Q.any (fun x => Nat.ble e.2 x.2) || okTG1 Q Q1 e.1 e.2 (List.range e.2))

open PEqualNP.CircuitLowerBounds
open scoped Classical in
noncomputable def countNot : List Gate → ℕ
  | [] => 0
  | g :: gs => (if g.op = GateOp.not then 1 else 0) + countNot gs

lemma countNotZero (gs : List Gate) (h : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not) : countNot gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hn : g.op ≠ GateOp.not := h ⟨0,by simp⟩
    have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := fun i => h i.succ
    simp [countNot,hn,ih tail]
lemma countNotAtMostOne (gs : List Gate)
    (h : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    countNot gs ≤ 1 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not
    · have tail : ∀ i : Fin gs.length, (gs.get i).op ≠ GateOp.not := by
        intro i hi
        have he := h ⟨0,by simp⟩ i.succ hg hi
        have hv := congrArg Fin.val he
        simp at hv
      simp [countNot,hg,countNotZero gs tail]
    · have tail : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j := by
        intro i j hi hj
        exact Fin.succ_inj.mp (h i.succ j.succ hi hj)
      simpa [countNot,hg] using ih tail

lemma exSteps (m T : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ k u, k ≤ gs.length ∧ u ≤ countNot gs ∧ Steps m T k u S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i,rfl⟩
    exact ⟨0,0,le_rfl,le_rfl,.done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → ∃ k u, k ≤ (g::gs).length ∧ u ≤ countNot (g::gs) ∧ Steps m T k u S := by
      intro h
      obtain ⟨k,u,hk,hu,st⟩ := ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append,List.mem_singleton] at hx
        exact hx.elim (hw x) (fun e => e ▸ h)) h0 hm hgs hT
      exact ⟨k,u,by simp; omega,by simp only [countNot]; omega,st⟩
    obtain ⟨k,u,hk,hu,go⟩ := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (hw x hx)
      · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop,_⟩ := hg g List.mem_cons_self
    obtain ⟨o,l⟩ := g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simpa using hk,by simpa [countNot] using hu,.bi (d := false) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact ⟨k+1,u,by simpa using hk,by simpa [countNot] using hu,.bi (d := true) (rd i) (rd j) go⟩
    · match l with
      | [] => exact stay hm
      | i :: _ => exact ⟨k+1,u+1,by simpa using hk,by simp [countNot]; omega,.un (rd i) go⟩

theorem stepsBridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, D.eval (List.ofFn y) = f y) :
    ∃ k u, k ≤ D.size ∧ u ≤ countNot D.gates ∧ Steps (mz 0) (tz 0) k u (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma compareShort {q u budget : ℕ} (hbudget : budget < 16) (hq : q ≤ budget) (hu : u ≤ 1)
    (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0))) (floor : Imp [] 0 15)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) 15 1 S → False) : monoResult budget := by
  obtain ⟨k,t,S,hk,ht,_,hS,hl⟩ := st.liveCount
  have hlow : 15 ≤ k := by
    by_contra bad
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
  have he : k = 15 := by omega
  subst k
  have hm : Min Z0 (mz 0) (tz 0) 15 t S := by
    refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | c
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at c; rcases c with rfl | rfl <;> simp
  obtain ⟨h0,h1⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have sw : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  by_cases hz : t = 0
  · subst t
    obtain ⟨gs,out,hg,hlen,valid⟩ := initialMono sw hl
    exact ⟨gs,out,hg,by omega,valid⟩
  · have he : t = 1 := by omega
    exact False.elim (no S sw (he ▸ hl))

lemma consFloor {z l} {R : List (ℕ × ℕ)} (h : Imp [] z l) (tail : ∀ e ∈ R, Imp [] e.1 e.2) :
    ∀ e ∈ (z,l)::R, Imp [] e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
lemma consGrade {z l} {R : List (ℕ × ℕ)} (h : HasGrade 1 (z,l)) (tail : ∀ e ∈ R, HasGrade 1 e) :
    ∀ e ∈ (z,l)::R, HasGrade 1 e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
def P5 : List (ℕ × ℕ) := []

def G5 : List (ℕ × ℕ) := []

lemma P5ok : ∀ e ∈ P5, Imp [] e.1 e.2 := by simp [P5]

lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]

def PositiveBound (e : ℕ × ℕ) : Prop := Imp [] e.1 e.2 ∧ HasGrade 1 e

lemma gradeRowOne (e : ℕ × ℕ) : gradedRow 1 e = e := by
  rcases e with ⟨z,h⟩
  simp [gradedRow]

lemma positiveAppend {a b : List (ℕ × ℕ)} (ha : ∀ e ∈ a, PositiveBound e)
    (hb : ∀ e ∈ b, PositiveBound e) : ∀ e ∈ a ++ b, PositiveBound e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

lemma positiveRows {before now : List (ℕ × ℕ)} (prior : ∀ e ∈ before, PositiveBound e)
    (checked : now.all (fun e => okE [] (pr before e.1) e && gradeTest 1 before e) = true) :
    ∀ e ∈ now, PositiveBound e := by
  intro e he
  have both := List.all_eq_true.mp checked e he
  simp only [Bool.and_eq_true] at both
  have fl : Imp [] e.1 e.2 := imp_okE (e := e) (Q := pr before e.1) (Or.inl rfl) both.1
    (fun p hp => (prior p (List.mem_of_mem_filter hp)).1)
  refine ⟨fl,?_⟩
  have gr := checkedGrade (before := before) (t := 1) fl (fun p hp => by
    rw [gradeRowOne]
    exact (prior p hp).2) both.2
  simpa only [gradeRowOne] using gr

def deletion3Rows0 : List (ℕ × ℕ) := [(7,7), (11,7), (13,7), (14,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows0_ok : ∀ e ∈ deletion3Rows0, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows1 : List (ℕ × ℕ) := [(19,7), (21,7), (22,8), (25,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows1_ok : ∀ e ∈ deletion3Rows1, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows2 : List (ℕ × ℕ) := [(26,7), (28,7), (35,8), (37,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows2_ok : ∀ e ∈ deletion3Rows2, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows3 : List (ℕ × ℕ) := [(38,8), (41,8), (42,8), (44,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows3_ok : ∀ e ∈ deletion3Rows3, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows4 : List (ℕ × ℕ) := [(49,5), (50,8), (52,7), (56,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows4_ok : ∀ e ∈ deletion3Rows4, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows5 : List (ℕ × ℕ) := [(67,7), (69,7), (70,7), (73,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows5_ok : ∀ e ∈ deletion3Rows5, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows6 : List (ℕ × ℕ) := [(74,7), (76,6), (81,5), (82,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows6_ok : ∀ e ∈ deletion3Rows6, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows7 : List (ℕ × ℕ) := [(84,7), (88,5), (97,6), (98,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows7_ok : ∀ e ∈ deletion3Rows7, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows8 : List (ℕ × ℕ) := [(100,7), (104,6), (112,5), (131,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows8_ok : ∀ e ∈ deletion3Rows8, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows9 : List (ℕ × ℕ) := [(133,7), (134,7), (137,7), (138,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows9_ok : ∀ e ∈ deletion3Rows9, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows10 : List (ℕ × ℕ) := [(140,6), (145,5), (146,7), (148,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows10_ok : ∀ e ∈ deletion3Rows10, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows11 : List (ℕ × ℕ) := [(152,5), (161,6), (162,7), (164,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows11_ok : ∀ e ∈ deletion3Rows11, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows12 : List (ℕ × ℕ) := [(168,6), (176,5), (193,5), (194,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows12_ok : ∀ e ∈ deletion3Rows12, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def deletion3Rows13 : List (ℕ × ℕ) := [(196,6), (200,5), (208,5), (224,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion3Rows13_ok : ∀ e ∈ deletion3Rows13, PositiveBound e :=
  positiveRows (before:=P5) (by simp [P5]) (by decide +kernel)

def P3 : List (ℕ × ℕ) := [(7,7), (11,7), (13,7), (14,8), (19,7), (21,7), (22,8), (25,6), (26,7), (28,7), (35,8), (37,7), (38,8), (41,8), (42,8), (44,8), (49,5), (50,8), (52,7), (56,5), (67,7), (69,7), (70,7), (73,7), (74,7), (76,6), (81,5), (82,7), (84,7), (88,5), (97,6), (98,7), (100,7), (104,6), (112,5), (131,7), (133,7), (134,7), (137,7), (138,7), (140,6), (145,5), (146,7), (148,7), (152,5), (161,6), (162,7), (164,7), (168,6), (176,5), (193,5), (194,7), (196,6), (200,5), (208,5), (224,5)] ++ P5

def G3 : List (ℕ × ℕ) := P3

set_option maxRecDepth 100000 in
lemma deletion3_ok : ∀ e ∈ P3, PositiveBound e := by
  change ∀ e ∈ deletion3Rows0 ++ (deletion3Rows1 ++ (deletion3Rows2 ++ (deletion3Rows3 ++ (deletion3Rows4 ++ (deletion3Rows5 ++ (deletion3Rows6 ++ (deletion3Rows7 ++ (deletion3Rows8 ++ (deletion3Rows9 ++ (deletion3Rows10 ++ (deletion3Rows11 ++ (deletion3Rows12 ++ (deletion3Rows13 ++ (P5)))))))))))))), PositiveBound e
  exact (positiveAppend deletion3Rows0_ok (positiveAppend deletion3Rows1_ok (positiveAppend deletion3Rows2_ok (positiveAppend deletion3Rows3_ok (positiveAppend deletion3Rows4_ok (positiveAppend deletion3Rows5_ok (positiveAppend deletion3Rows6_ok (positiveAppend deletion3Rows7_ok (positiveAppend deletion3Rows8_ok (positiveAppend deletion3Rows9_ok (positiveAppend deletion3Rows10_ok (positiveAppend deletion3Rows11_ok (positiveAppend deletion3Rows12_ok (positiveAppend deletion3Rows13_ok (by simp [P5])))))))))))))))

lemma P3ok : ∀ e ∈ P3, Imp [] e.1 e.2 := fun e m => (deletion3_ok e m).1

lemma G3ok : ∀ e ∈ G3, HasGrade 1 e := fun e m => (deletion3_ok e m).2

def deletion2Rows0 : List (ℕ × ℕ) := [(3,10), (5,10), (6,10), (9,10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows0_ok : ∀ e ∈ deletion2Rows0, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows1 : List (ℕ × ℕ) := [(10,10), (12,9), (17,8), (18,10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows1_ok : ∀ e ∈ deletion2Rows1, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows2 : List (ℕ × ℕ) := [(20,10), (24,8), (33,9), (34,10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows2_ok : ∀ e ∈ deletion2Rows2, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows3 : List (ℕ × ℕ) := [(36,10), (40,9), (48,8), (65,9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows3_ok : ∀ e ∈ deletion2Rows3, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows4 : List (ℕ × ℕ) := [(66,10), (68,10), (72,9), (80,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows4_ok : ∀ e ∈ deletion2Rows4, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows5 : List (ℕ × ℕ) := [(96,9), (129,9), (130,10), (132,10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows5_ok : ∀ e ∈ deletion2Rows5, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def deletion2Rows6 : List (ℕ × ℕ) := [(136,9), (144,8), (160,9), (192,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma deletion2Rows6_ok : ∀ e ∈ deletion2Rows6, PositiveBound e :=
  positiveRows (before:=P3) deletion3_ok (by decide +kernel)

def P2 : List (ℕ × ℕ) := [(3,10), (5,10), (6,10), (9,10), (10,10), (12,9), (17,8), (18,10), (20,10), (24,8), (33,9), (34,10), (36,10), (40,9), (48,8), (65,9), (66,10), (68,10), (72,9), (80,8), (96,9), (129,9), (130,10), (132,10), (136,9), (144,8), (160,9), (192,8)] ++ P3

def G2 : List (ℕ × ℕ) := P2

set_option maxRecDepth 100000 in
lemma deletion2_ok : ∀ e ∈ P2, PositiveBound e := by
  change ∀ e ∈ deletion2Rows0 ++ (deletion2Rows1 ++ (deletion2Rows2 ++ (deletion2Rows3 ++ (deletion2Rows4 ++ (deletion2Rows5 ++ (deletion2Rows6 ++ (P3))))))), PositiveBound e
  exact (positiveAppend deletion2Rows0_ok (positiveAppend deletion2Rows1_ok (positiveAppend deletion2Rows2_ok (positiveAppend deletion2Rows3_ok (positiveAppend deletion2Rows4_ok (positiveAppend deletion2Rows5_ok (positiveAppend deletion2Rows6_ok deletion3_ok)))))))

lemma P2ok : ∀ e ∈ P2, Imp [] e.1 e.2 := fun e m => (deletion2_ok e m).1

lemma G2ok : ∀ e ∈ G2, HasGrade 1 e := fun e m => (deletion2_ok e m).2

lemma p_11 : Imp [] 11 7 := P3ok (11,7) (by decide)

lemma g_11 : HasGrade 1 (11,7) := G3ok (11,7) (by decide)

lemma p_13 : Imp [] 13 7 := P3ok (13,7) (by decide)

lemma g_13 : HasGrade 1 (13,7) := G3ok (13,7) (by decide)

lemma p_14 : Imp [] 14 8 := P3ok (14,8) (by decide)

lemma g_14 : HasGrade 1 (14,8) := G3ok (14,8) (by decide)

lemma p_22 : Imp [] 22 8 := P3ok (22,8) (by decide)

lemma p_25 : Imp [] 25 6 := P3ok (25,6) (by decide)

lemma g_25 : HasGrade 1 (25,6) := G3ok (25,6) (by decide)

lemma p_26 : Imp [] 26 7 := P3ok (26,7) (by decide)

lemma g_26 : HasGrade 1 (26,7) := G3ok (26,7) (by decide)

lemma p_28 : Imp [] 28 7 := P3ok (28,7) (by decide)

lemma g_28 : HasGrade 1 (28,7) := G3ok (28,7) (by decide)

lemma p_42 : Imp [] 42 8 := P3ok (42,8) (by decide)

lemma g_42 : HasGrade 1 (42,8) := G3ok (42,8) (by decide)

lemma p_44 : Imp [] 44 8 := P3ok (44,8) (by decide)

lemma g_44 : HasGrade 1 (44,8) := G3ok (44,8) (by decide)

lemma p_56 : Imp [] 56 5 := P3ok (56,5) (by decide)

lemma g_56 : HasGrade 1 (56,5) := G3ok (56,5) (by decide)

lemma p_67 : Imp [] 67 7 := P3ok (67,7) (by decide)

lemma g_67 : HasGrade 1 (67,7) := G3ok (67,7) (by decide)

lemma p_69 : Imp [] 69 7 := P3ok (69,7) (by decide)

lemma g_69 : HasGrade 1 (69,7) := G3ok (69,7) (by decide)

lemma p_73 : Imp [] 73 7 := P3ok (73,7) (by decide)

lemma g_73 : HasGrade 1 (73,7) := G3ok (73,7) (by decide)

lemma p_74 : Imp [] 74 7 := P3ok (74,7) (by decide)

lemma g_74 : HasGrade 1 (74,7) := G3ok (74,7) (by decide)

lemma p_76 : Imp [] 76 6 := P3ok (76,6) (by decide)

lemma g_76 : HasGrade 1 (76,6) := G3ok (76,6) (by decide)

lemma p_81 : Imp [] 81 5 := P3ok (81,5) (by decide)

lemma g_81 : HasGrade 1 (81,5) := G3ok (81,5) (by decide)

lemma p_82 : Imp [] 82 7 := P3ok (82,7) (by decide)

lemma g_82 : HasGrade 1 (82,7) := G3ok (82,7) (by decide)

lemma p_84 : Imp [] 84 7 := P3ok (84,7) (by decide)

lemma g_84 : HasGrade 1 (84,7) := G3ok (84,7) (by decide)

lemma p_88 : Imp [] 88 5 := P3ok (88,5) (by decide)

lemma g_88 : HasGrade 1 (88,5) := G3ok (88,5) (by decide)

lemma p_97 : Imp [] 97 6 := P3ok (97,6) (by decide)

lemma g_97 : HasGrade 1 (97,6) := G3ok (97,6) (by decide)

lemma p_104 : Imp [] 104 6 := P3ok (104,6) (by decide)

lemma g_104 : HasGrade 1 (104,6) := G3ok (104,6) (by decide)

lemma p_112 : Imp [] 112 5 := P3ok (112,5) (by decide)

lemma g_112 : HasGrade 1 (112,5) := G3ok (112,5) (by decide)

lemma p_131 : Imp [] 131 7 := P3ok (131,7) (by decide)

lemma g_131 : HasGrade 1 (131,7) := G3ok (131,7) (by decide)

lemma p_133 : Imp [] 133 7 := P3ok (133,7) (by decide)

lemma g_133 : HasGrade 1 (133,7) := G3ok (133,7) (by decide)

lemma p_137 : Imp [] 137 7 := P3ok (137,7) (by decide)

lemma g_137 : HasGrade 1 (137,7) := G3ok (137,7) (by decide)

lemma p_138 : Imp [] 138 7 := P3ok (138,7) (by decide)

lemma g_138 : HasGrade 1 (138,7) := G3ok (138,7) (by decide)

lemma p_140 : Imp [] 140 6 := P3ok (140,6) (by decide)

lemma g_140 : HasGrade 1 (140,6) := G3ok (140,6) (by decide)

lemma p_145 : Imp [] 145 5 := P3ok (145,5) (by decide)

lemma g_145 : HasGrade 1 (145,5) := G3ok (145,5) (by decide)

lemma p_146 : Imp [] 146 7 := P3ok (146,7) (by decide)

lemma g_146 : HasGrade 1 (146,7) := G3ok (146,7) (by decide)

lemma p_148 : Imp [] 148 7 := P3ok (148,7) (by decide)

lemma g_148 : HasGrade 1 (148,7) := G3ok (148,7) (by decide)

lemma p_152 : Imp [] 152 5 := P3ok (152,5) (by decide)

lemma g_152 : HasGrade 1 (152,5) := G3ok (152,5) (by decide)

lemma p_161 : Imp [] 161 6 := P3ok (161,6) (by decide)

lemma g_161 : HasGrade 1 (161,6) := G3ok (161,6) (by decide)

lemma p_168 : Imp [] 168 6 := P3ok (168,6) (by decide)

lemma g_168 : HasGrade 1 (168,6) := G3ok (168,6) (by decide)

lemma p_176 : Imp [] 176 5 := P3ok (176,5) (by decide)

lemma g_176 : HasGrade 1 (176,5) := G3ok (176,5) (by decide)

lemma p_193 : Imp [] 193 5 := P3ok (193,5) (by decide)

lemma g_193 : HasGrade 1 (193,5) := G3ok (193,5) (by decide)

lemma p_194 : Imp [] 194 7 := P3ok (194,7) (by decide)

lemma g_194 : HasGrade 1 (194,7) := G3ok (194,7) (by decide)

lemma g_196 : HasGrade 1 (196,6) := G3ok (196,6) (by decide)

lemma p_200 : Imp [] 200 5 := P3ok (200,5) (by decide)

lemma g_200 : HasGrade 1 (200,5) := G3ok (200,5) (by decide)

lemma p_208 : Imp [] 208 5 := P3ok (208,5) (by decide)

lemma g_208 : HasGrade 1 (208,5) := G3ok (208,5) (by decide)

lemma p_224 : Imp [] 224 5 := P3ok (224,5) (by decide)

lemma g_224 : HasGrade 1 (224,5) := G3ok (224,5) (by decide)

lemma p_9 : Imp [] 9 10 := P2ok (9,10) (by decide)

lemma g_9 : HasGrade 1 (9,10) := G2ok (9,10) (by decide)

lemma p_12 : Imp [] 12 9 := P2ok (12,9) (by decide)

lemma g_12 : HasGrade 1 (12,9) := G2ok (12,9) (by decide)

lemma g_17 : HasGrade 1 (17,8) := G2ok (17,8) (by decide)

lemma p_24 : Imp [] 24 8 := P2ok (24,8) (by decide)

lemma g_24 : HasGrade 1 (24,8) := G2ok (24,8) (by decide)

lemma p_40 : Imp [] 40 9 := P2ok (40,9) (by decide)

lemma g_40 : HasGrade 1 (40,9) := G2ok (40,9) (by decide)

lemma p_65 : Imp [] 65 9 := P2ok (65,9) (by decide)

lemma g_65 : HasGrade 1 (65,9) := G2ok (65,9) (by decide)

lemma p_66 : Imp [] 66 10 := P2ok (66,10) (by decide)

lemma g_66 : HasGrade 1 (66,10) := G2ok (66,10) (by decide)

lemma p_68 : Imp [] 68 10 := P2ok (68,10) (by decide)

lemma g_68 : HasGrade 1 (68,10) := G2ok (68,10) (by decide)

lemma p_72 : Imp [] 72 9 := P2ok (72,9) (by decide)

lemma g_72 : HasGrade 1 (72,9) := G2ok (72,9) (by decide)

lemma p_80 : Imp [] 80 8 := P2ok (80,8) (by decide)

lemma g_80 : HasGrade 1 (80,8) := G2ok (80,8) (by decide)

lemma p_96 : Imp [] 96 9 := P2ok (96,9) (by decide)

lemma g_96 : HasGrade 1 (96,9) := G2ok (96,9) (by decide)

lemma p_129 : Imp [] 129 9 := P2ok (129,9) (by decide)

lemma g_129 : HasGrade 1 (129,9) := G2ok (129,9) (by decide)

lemma p_130 : Imp [] 130 10 := P2ok (130,10) (by decide)

lemma g_130 : HasGrade 1 (130,10) := G2ok (130,10) (by decide)

lemma p_132 : Imp [] 132 10 := P2ok (132,10) (by decide)

lemma g_132 : HasGrade 1 (132,10) := G2ok (132,10) (by decide)

lemma p_136 : Imp [] 136 9 := P2ok (136,9) (by decide)

lemma g_136 : HasGrade 1 (136,9) := G2ok (136,9) (by decide)

lemma p_144 : Imp [] 144 8 := P2ok (144,8) (by decide)

lemma g_144 : HasGrade 1 (144,8) := G2ok (144,8) (by decide)

lemma p_160 : Imp [] 160 9 := P2ok (160,9) (by decide)

lemma g_160 : HasGrade 1 (160,9) := G2ok (160,9) (by decide)

lemma p_192 : Imp [] 192 8 := P2ok (192,8) (by decide)

lemma g_192 : HasGrade 1 (192,8) := G2ok (192,8) (by decide)

def sliceMask (width i : ℕ) : ℕ := Nat.shiftLeft (2 ^ width - 1) (width * i)

lemma consCheck {p : ℕ × ℕ} {ps : List (ℕ × ℕ)} {test : ℕ × ℕ → Bool}
    (h : test p = true) (hs : ∀ q ∈ ps, test q = true) : ∀ q ∈ p :: ps, test q = true := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | tail
  · exact h
  · exact hs q tail

lemma floorBySlices {z h : ℕ} {Q G M : List (ℕ × ℕ)}
    (floorData : ∀ e ∈ Q, Imp [] e.1 e.2) (gradeData : ∀ e ∈ G, HasGrade 1 e)
    (hp : pOk z Q = true) (hg : pOk z G = true) (limit : h ≤ 16) (cover : mFull M = true)
    (zero : ∀ p ∈ M, chk [] Q z (h-1) 0 p.1 p.2 = false)
    (one : ∀ p ∈ M, BinarySearch.chk [] G z (h-1) 1 p.1 p.2 = false)
    (other : (List.range h).all (fun t => decide (t ≤ 1) || !chk [] Q z (h-1) t FF 1) = true) :
    Imp [] z h := by
  apply imp_of_g1 hp hg limit floorData gradeData
  right
  intro t ht
  split_ifs with hasOne
  · exact ⟨M, cover, one⟩
  · by_cases noNot : t = 0
    · subst t
      exact ⟨M, cover, zero⟩
    · have high : ¬t ≤ 1 := by omega
      have val := List.all_eq_true.mp other t (List.mem_range.mpr ht)
      have bad : chk [] Q z (h-1) t FF 1 = false := by simpa [high] using val
      refine ⟨[(FF,1)], ffull, ?_⟩
      intro p member
      simp only [List.mem_singleton] at member
      subst p
      exact bad

lemma gradeBySlices {z h : ℕ} {Q M : List (ℕ × ℕ)} (floor : Imp [] z h)
    (prior : ∀ e ∈ Q, HasGrade 1 e) (hp : pOk z Q = true) (limit : h+1 ≤ 16)
    (nonzero : tz z ≠ 0) (nonfull : tz z ≠ mz z) (cover : mFull M = true)
    (checked : ∀ p ∈ M, BinarySearch.chk [] Q z h 1 p.1 p.2 = false) : HasGrade 1 (z,h) := by
  have cert := @gradeFromFloor z h 1 floor nonzero nonfull (by
    intro S incl live
    exact BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp limit (by omega)
      prior incl live floor M cover (by simpa using checked))
  simpa [gradedRow] using cert

def pieces18 : List (ℕ × ℕ) := [(sliceMask 18 0,0), (sliceMask 18 1,0), (sliceMask 18 2,0), (sliceMask 18 3,0), (sliceMask 18 4,0), (sliceMask 18 5,0), (sliceMask 18 6,0), (sliceMask 18 7,0), (sliceMask 18 8,0), (sliceMask 18 9,0), (sliceMask 18 10,0), (sliceMask 18 11,0), (0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover18 : mFull pieces18 = true := by decide +kernel

def pieces36 : List (ℕ × ℕ) := [(sliceMask 36 0,0), (sliceMask 36 1,0), (sliceMask 36 2,0), (sliceMask 36 3,0), (sliceMask 36 4,0), (sliceMask 36 5,0), (0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover36 : mFull pieces36 = true := by decide +kernel

def pieces72 : List (ℕ × ℕ) := [(sliceMask 72 0,0), (sliceMask 72 1,0), (sliceMask 72 2,0), (0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover72 : mFull pieces72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_23 : Imp [] 23 5 :=
  imp_okE (e := (23,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_23 : HasGrade 1 (23,5) :=
  checkedGrade (before := []) (e := (23,5)) tp_23 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_30 : Imp [] 30 5 :=
  imp_okE (e := (30,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_30 : HasGrade 1 (30,5) :=
  checkedGrade (before := []) (e := (30,5)) tp_30 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_43 : Imp [] 43 7 :=
  imp_okE (e := (43,7)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_43 : HasGrade 1 (43,7) :=
  checkedGrade (before := []) (e := (43,7)) tp_43 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_45 : Imp [] 45 5 :=
  imp_okE (e := (45,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_45 : HasGrade 1 (45,5) :=
  checkedGrade (before := []) (e := (45,5)) tp_45 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_46 : Imp [] 46 7 :=
  imp_okE (e := (46,7)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_46 : HasGrade 1 (46,7) :=
  checkedGrade (before := []) (e := (46,7)) tp_46 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_54 : Imp [] 54 7 :=
  imp_okE (e := (54,7)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_54 : HasGrade 1 (54,7) :=
  checkedGrade (before := []) (e := (54,7)) tp_54 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_78 : Imp [] 78 5 :=
  imp_okE (e := (78,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_78 : HasGrade 1 (78,5) :=
  checkedGrade (before := []) (e := (78,5)) tp_78 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_86 : Imp [] 86 5 :=
  imp_okE (e := (86,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_86 : HasGrade 1 (86,5) :=
  checkedGrade (before := []) (e := (86,5)) tp_86 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_99 : Imp [] 99 5 :=
  imp_okE (e := (99,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_99 : HasGrade 1 (99,5) :=
  checkedGrade (before := []) (e := (99,5)) tp_99 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_102 : Imp [] 102 5 :=
  imp_okE (e := (102,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_102 : HasGrade 1 (102,5) :=
  checkedGrade (before := []) (e := (102,5)) tp_102 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_106 : Imp [] 106 5 :=
  imp_okE (e := (106,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_106 : HasGrade 1 (106,5) :=
  checkedGrade (before := []) (e := (106,5)) tp_106 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_108 : Imp [] 108 5 :=
  imp_okE (e := (108,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_108 : HasGrade 1 (108,5) :=
  checkedGrade (before := []) (e := (108,5)) tp_108 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_114 : Imp [] 114 5 :=
  imp_okE (e := (114,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_114 : HasGrade 1 (114,5) :=
  checkedGrade (before := []) (e := (114,5)) tp_114 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_142 : Imp [] 142 5 :=
  imp_okE (e := (142,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_142 : HasGrade 1 (142,5) :=
  checkedGrade (before := []) (e := (142,5)) tp_142 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_150 : Imp [] 150 5 :=
  imp_okE (e := (150,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_150 : HasGrade 1 (150,5) :=
  checkedGrade (before := []) (e := (150,5)) tp_150 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_163 : Imp [] 163 5 :=
  imp_okE (e := (163,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_163 : HasGrade 1 (163,5) :=
  checkedGrade (before := []) (e := (163,5)) tp_163 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_166 : Imp [] 166 5 :=
  imp_okE (e := (166,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_166 : HasGrade 1 (166,5) :=
  checkedGrade (before := []) (e := (166,5)) tp_166 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_170 : Imp [] 170 5 :=
  imp_okE (e := (170,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_170 : HasGrade 1 (170,5) :=
  checkedGrade (before := []) (e := (170,5)) tp_170 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_172 : Imp [] 172 5 :=
  imp_okE (e := (172,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_172 : HasGrade 1 (172,5) :=
  checkedGrade (before := []) (e := (172,5)) tp_172 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_178 : Imp [] 178 5 :=
  imp_okE (e := (178,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_178 : HasGrade 1 (178,5) :=
  checkedGrade (before := []) (e := (178,5)) tp_178 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_198 : Imp [] 198 5 :=
  imp_okE (e := (198,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_198 : HasGrade 1 (198,5) :=
  checkedGrade (before := []) (e := (198,5)) tp_198 (by simp) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp_212 : Imp [] 212 5 :=
  imp_okE (e := (212,5)) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg_212 : HasGrade 1 (212,5) :=
  checkedGrade (before := []) (e := (212,5)) tp_212 (by simp) (by decide +kernel)

def stronger2 : List (ℕ × ℕ) := [(43,7), (46,7), (54,7), (23,5), (30,5), (78,5), (86,5), (99,5), (102,5), (106,5), (114,5), (142,5), (150,5), (163,5), (166,5), (170,5), (178,5), (198,5)] ++ pr G2 2

lemma lowerPart2 (e : ℕ × ℕ) (he : e ∈ pr G2 2) : HasGrade 1 e := by
  unfold pr at he
  exact G2ok e (List.mem_of_mem_filter he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stronger2Ok : ∀ e ∈ stronger2, HasGrade 1 e := consGrade tg_43 (consGrade tg_46 (consGrade tg_54 (consGrade tg_23 (consGrade tg_30 (consGrade tg_78 (consGrade tg_86 (consGrade tg_99 (consGrade tg_102 (consGrade tg_106 (consGrade tg_114 (consGrade tg_142 (consGrade tg_150 (consGrade tg_163 (consGrade tg_166 (consGrade tg_170 (consGrade tg_178 (consGrade tg_198 (lowerPart2))))))))))))))))))

def stronger4 : List (ℕ × ℕ) := [(46,7), (54,7), (23,5), (45,5), (78,5), (108,5), (142,5), (172,5), (198,5), (212,5)] ++ pr G2 4

lemma lowerPart4 (e : ℕ × ℕ) (he : e ∈ pr G2 4) : HasGrade 1 e := by
  unfold pr at he
  exact G2ok e (List.mem_of_mem_filter he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stronger4Ok : ∀ e ∈ stronger4, HasGrade 1 e := consGrade tg_46 (consGrade tg_54 (consGrade tg_23 (consGrade tg_45 (consGrade tg_78 (consGrade tg_108 (consGrade tg_142 (consGrade tg_172 (consGrade tg_198 (consGrade tg_212 (lowerPart4))))))))))

inductive Chain (P : Bool → ℕ → ℕ → Prop) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Chain P m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Chain P m T k t (insert (a ^^^ m) U) →
      Chain P m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → P d a b → Chain P m T k t (insert (op d a b) U) →
      Chain P m T (k + 1) t (insert a (insert b U))

lemma Chain.rebind {P R : Bool → ℕ → ℕ → Prop} {m T k t S} (h : Chain P m T k t S)
    (hr : ∀ d a b, a ≠ b → P d a b → R d a b) : Chain R m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hne hp) ih

lemma Chain.intoLive {P : Bool → ℕ → ℕ → Prop} {R : ℕ → ℕ} {m T k t S} (h : Chain P m T k t S)
    (hr : ∀ d a b, a ≠ b → P d a b → Al R d a b) : Live R m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hne hp) ih

lemma Chain.intoSol {P : Bool → ℕ → ℕ → Prop} {m T k t S} (h : Chain P m T k t S) :
    Sol Z0 m T k (S : Set ℕ) := (h.intoLive fun d a b _ _ => al0 d a b).sol

lemma Live.intoChain {P : Bool → ℕ → ℕ → Prop} {R : ℕ → ℕ} {m T k t S} (h : Live R m T k t S)
    (hr : ∀ d a b, Al R d a b → P d a b) : Chain P m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hp) ih

lemma filteredFront {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ}
    {P R D : Bool → ℕ → ℕ → Prop}
    (endpoints : ∀ d a b, D d a b → a ∈ Q ∧ b ∈ Q)
    (allowed : ∀ d a b, P d a b → ¬ D d a b → R d a b)
    (hl : Chain P m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ (S : Set ℕ)))) :
    Chain R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ D d a b ∧ P d a b ∧
      Bi Z0 d a b S S1 ∧ Chain P m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.intoSol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : a ^^^ m ∉ Q := fun h => hfr (Or.inl (Or.inl h))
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
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hxyD, hxyP, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).1)
      have ny : y ≠ a ^^^ m := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).2)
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hxyD, hxyP,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    by_cases hW : D d0 a b
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW, hal0, hb0, hl⟩
    have hal : R d0 a b := allowed _ _ _ hal0 hW
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.intoSol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : op d0 a b ∉ Q := fun h => hfr (Or.inl (Or.inl h))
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
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hxyD, hxyP, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).1)
      have ny : y ≠ o := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).2)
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hxyD, hxyP,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1

def RawLimit (R : ℕ → ℕ) (key : ℕ → ℕ → ℕ) (lo : ℕ) (_ : Bool) (a b : ℕ) : Prop :=
  R a ≠ 0 → R b ≠ 0 → lo ≤ key a b

lemma rankedFront {m T k t : ℕ} {S : Finset ℕ} {R : ℕ → ℕ} {key : ℕ → ℕ → ℕ} {lo cap : ℕ}
    (keyBound : ∀ a b, key a b < cap)
    (mixed : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b)
    (bound : lo ≤ cap) (hl : Chain (RawLimit R key lo) m T k t S)
    (hm : ∀ j < k, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lo ≤ key a b ∧
      Bi Z0 d a b S S1 ∧ Chain (RawLimit R key (key a b)) m T k0 t S1 := by
  classical
  let valid := (Finset.range (cap + 1)).filter (fun i => Chain (RawLimit R key i) m T k t S)
  have hmlo : lo ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩
  let r := valid.max' ⟨lo, hmlo⟩
  have hrm : r ∈ valid := Finset.max'_mem _ _
  have hlo : lo ≤ r := Finset.le_max' _ _ hmlo
  obtain ⟨hrb, hr⟩ := Finset.mem_filter.mp hrm
  have hrcap : r ≤ cap := by have := Finset.mem_range.mp hrb; omega
  by_cases htop : r = cap
  · apply Or.inl
    apply hr.intoLive
    intro d a b _ hp
    apply mixed
    by_contra h
    push Not at h
    have hle := hp h.1 h.2
    have hlt := keyBound a b
    omega
  · have hnext : ¬ Chain (RawLimit R key (r+1)) m T k t S := by
      intro h
      have hh : r+1 ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have hn : r+1 ≤ r := Finset.le_max' _ _ hh
      omega
    have hsplit := filteredFront (Q := {w | R w ≠ 0})
      (P := RawLimit R key r) (R := RawLimit R key (r+1))
      (D := fun _ a b => R a ≠ 0 ∧ R b ≠ 0 ∧ key a b = r)
      (fun _ _ _ h => ⟨h.1,h.2.1⟩) (by
        intro d a b hp hn ha hb
        have he : key a b ≠ r := fun e => hn ⟨ha,hb,e⟩
        have hge := hp ha hb
        omega) hr hm
    rcases hsplit with h | ⟨j,d,a,b,U,he,⟨ha,hb,hkey⟩,_,hbi,hrest⟩
    · exact False.elim (hnext h)
    · exact Or.inr ⟨j,d,a,b,U,he,ha,hb,hkey.symm ▸ hlo,hbi,hkey.symm ▸ hrest⟩

def gateLabel (a : ℕ) : ℕ :=
  bif a.testBit 1 then 0 else bif a.testBit 2 then 1 else bif a.testBit 4 then 2 else
  bif a.testBit 8 then 3 else bif a.testBit 16 then 4 else bif a.testBit 32 then 5 else
  bif a.testBit 64 then 6 else 7

def gateRank (a b : ℕ) : ℕ :=
  8 * max (gateLabel a % 8) (gateLabel b % 8) + min (gateLabel a % 8) (gateLabel b % 8)

lemma gateRank_symm (a b : ℕ) : gateRank a b = gateRank b a := by
  simp only [gateRank, max_comm (gateLabel a % 8) _, min_comm (gateLabel a % 8) _]

lemma gateRank_lt (a b : ℕ) : gateRank a b < 64 := by
  unfold gateRank
  have ha := Nat.mod_lt (gateLabel a) (by decide : 0 < 8)
  have hb := Nat.mod_lt (gateLabel b) (by decide : 0 < 8)
  rcases le_total (gateLabel a % 8) (gateLabel b % 8) with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

def rootRanks : ℕ := (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord 0x62f58ad3a002d4 0x8291b00019798b3) 20) 0x70832000000106d) 20) 0xc0000000007) 40)
def scRank (m a b : ℕ) : ℕ :=
  if m.testBit 255 then (rootRanks >>> (5 * gateRank a b)) % 32 else gateRank a b
def okPair (_ _ _ : ℕ) : Bool := true
lemma scRank_lt (m a b : ℕ) : scRank m a b < 64 := by
  unfold scRank
  split
  · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 32)) (by decide : 32 < 64)
  · exact gateRank_lt a b
lemma scRank_symm (m a b : ℕ) : scRank m a b = scRank m b a := by
  unfold scRank
  rw [gateRank_symm a b]
lemma okPair_symm (m a b : ℕ) : okPair m a b = okPair m b a := rfl

def HasFront (R : ℕ → ℕ) (m T k t lo : ℕ) (S : Finset ℕ) (side : ℕ → ℕ → Prop) : Prop :=
  Live R m T k t S ∨ ∃ k0 d a b U, k = k0 + 1 ∧ side a b ∧ R a ≠ 0 ∧ R b ≠ 0 ∧
    lo ≤ scRank m a b ∧ Bi Z0 d a b S U ∧ Chain (RawLimit R (scRank m) (scRank m a b)) m T k0 t U
lemma plainFront (hR2 : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b) {m T k t S lo}
    (hrank : lo ≤ 64) (hchain : Chain (RawLimit R (scRank m) lo) m T k t S)
    (hmW : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    HasFront R m T k t lo S (fun _ _ => True) := by
  rcases rankedFront (scRank_lt m) hR2 hrank hchain hmW with h | ⟨j,d,a,b,U,he,ha,hb,rest⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,d,a,b,U,he,True.intro,ha,hb,rest⟩

lemma boardFront {Z k t : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S) (floor : Imp [] Z k) :
    HasFront (rIdx (mz Z)) (mz Z) (tz Z) k t 0 S (fun a b => okPair (mz Z) a b = true) := by
  have hf : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) ({w | rIdx (mz Z) w ≠ 0} ∪ (S : Set ℕ))) := by
    intro j hj h
    apply floor j hj
    rw [rIdx_WZ] at h
    exact h.mono le_rfl (C_mono (Set.union_subset (fun _ hx => hx) hs))
  have front := plainFront (fun _ _ _ h => h) (lo := 0) (by decide)
    (hl.intoChain (fun _ _ _ _ _ _ => Nat.zero_le _)) hf
  simpa only [okPair, true_and] using front

noncomputable def rankedPair (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) (a c : X) : Bool :=
  if lo ≤ (scRank m) a.s c.s ∧ (H = 0 ∨ hb H (a.s+c.s) = true ∧ okPair m a.s c.s = true) then
    node (F ((scRank m) a.s c.s)) d l m g e n z v (fun h _ => h a c)
  else false

noncomputable def rankedNode (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) : Bool :=
  pairs (rankedPair F d l m g e n z v lo H) (fs (mkX d l (wst d l v) v))

lemma rankedNode_get {F : ℕ → ℕ → List W → Bool} {d : Bool}
    {l m g e n z : ℕ} {v : List W} {lo H : ℕ} (a c : W)
    (h : rankedNode F d l m g e n z v lo H = false)
    (ha : a ∈ v) (hc : c ∈ v) (hne : a.s ≠ c.s) (har : a.r ≠ 0) (hcr : c.r ≠ 0)
    (hle : lo ≤ (scRank m) a.s c.s) (side : H = 0 ∨ hb H (a.s+c.s) = true ∧ okPair m a.s c.s = true) :
    ∃ go : (X → X → Bool) → List X → Bool,
      node (F ((scRank m) a.s c.s)) d l m g e n z v go = false ∧
      ∀ f, go f (v.map (mkx d l (wst d l v))) = false →
        f (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
        f (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false := by
  let A := mkx d l (wst d l v) a
  let B := mkx d l (wst d l v) c
  have hA : A ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem ha) har
  have hB : B ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem hc) hcr
  have hne' : A ≠ B := fun h => hne (congrArg X.s h)
  rcases pairs_any h hA hB hne' with hab | hba
  · refine ⟨fun f _ => f A B, ?_, fun _ hp => Or.inl hp⟩
    change (if lo ≤ (scRank m) a.s c.s ∧ (H = 0 ∨ hb H (a.s+c.s) = true ∧ okPair m a.s c.s = true) then _ else false) = false at hab
    rw [if_pos ⟨hle,side⟩] at hab
    exact hab
  · refine ⟨fun f _ => f B A, ?_, fun _ hp => Or.inr hp⟩
    change (if lo ≤ (scRank m) c.s a.s ∧ (H = 0 ∨ hb H (c.s+a.s) = true ∧ okPair m c.s a.s = true) then _ else false) = false at hba
    have hle' : lo ≤ (scRank m) c.s a.s := (scRank_symm m _ _) ▸ hle
    rw [if_pos ⟨hle',by simpa only [okPair_symm m c.s a.s,Nat.add_comm c.s a.s] using side⟩] at hba
    change node (F ((scRank m) c.s a.s)) d l m g e n z v (fun f _ => f B A) = false at hba
    rw [scRank_symm m c.s a.s] at hba
    exact hba

namespace BinarySearch.Ordered

noncomputable def grow (l m g K : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lo z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (rankedNode (ih (k-1) t) (pos t) l m g (k-t-y) v.length z v lo 0))) true (Nat.ble v.length 1)) fuel

section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma stepSorted (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lo z : ℕ) (v : List W) (S : Finset ℕ), f k t lo z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, lo ≤ 64 → Chain (RawLimit R (scRank m) lo) m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' lo : ℕ} (hk : k' ≤ k) (hrank : lo ≤ 64) (hchain : Chain (RawLimit R (scRank m) lo) m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    {side : ℕ → ℕ → Prop} (front : HasFront R m T k' t lo S side)
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → lo ≤ (scRank m) a.s c.s → side a.s c.s → ∃ go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool,
      node (f (k - 1) t ((scRank m) a.s c.s)) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hl := hchain.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front with hlR | ⟨k0, d, a, b, S1, rfl, hside, ha, hb', hr, hb, chain1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · have hl1 := chain1.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb') hr hside
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (Nat.le_of_lt (scRank_lt m _ _)) chain1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem grow_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t lo z : ℕ) (v : List W) (S : Finset ℕ),
    grow l m g K fuel k t lo z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, lo ≤ 64 → Chain (RawLimit R (scRank m) lo) m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lo z v S h; simp [grow] at h
  | succ fuel ih =>
    intro k t lo z v S h hs hcod k' hk hrank hchain hmW
    have hl := hchain.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (rankedNode (grow l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v lo 0))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine stepSorted X hR hR2 ih hs hcod hlen hk hrank hchain hmW (plainFront hR2 hrank hchain hmW) hyk hy2 ?_
      intro a ha c hc hne har hcr hle hside
      exact rankedNode_get a c hy1 ha hc hne har hcr hle (Or.inl rfl)

end sound
noncomputable def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (rankedNode (grow l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v 0 H))) true (Nat.ble v.length 1)
noncomputable def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (front : HasFront R m T k' t 0 S (fun a b => okPair m a b = true)) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (rankedNode (grow l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v 0 p.1)) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (rankedNode (grow l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v 0 p.1))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine stepSorted X hR hR2 (K := K) (f := grow l m g K K) (grow_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk (by decide : 0 ≤ 64) (hl.intoChain (fun _ _ _ _ _ _ => Nat.zero_le _)) hmW front hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr hle hside
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    exact rankedNode_get a c (or_false' X (un2 p hpM)).1 ha hc hne har hcr hle (Or.inr ⟨hpb,hside⟩)

end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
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
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw)
    rfl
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
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (fun _ _ _ h => h) hMf all hst hcod (by omega) hl (boardFront hSW hl lower) ?_
  intro q hq hs
  rw [rIdx_WZ] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
end BinarySearch.Ordered

lemma gradeByOrdered {z h : ℕ} {Q M : List (ℕ × ℕ)} (floor : Imp [] z h)
    (prior : ∀ e ∈ Q, HasGrade 1 e) (hp : pOk z Q = true) (limit : h+1 ≤ 16)
    (nonzero : tz z ≠ 0) (nonfull : tz z ≠ mz z) (cover : mFull M = true)
    (checked : ∀ p ∈ M, BinarySearch.Ordered.chk [] Q z h 1 p.1 p.2 = false) : HasGrade 1 (z,h) := by
  have cert := @gradeFromFloor z h 1 floor nonzero nonfull (by
    intro S incl live
    exact BinarySearch.Ordered.rejectMinimum (Q := Q) (L := h+1) hp limit (by omega)
      prior incl live floor M cover (by simpa using checked))
  simpa [gradedRow] using cert

def projF1 : List (ℕ × ℕ) := pr P2 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF1Ok : ∀ e ∈ projF1, Imp [] e.1 e.2 := by
  intro e he
  unfold projF1 pr at he
  exact P2ok e (List.mem_of_mem_filter he)

def projA1 : List (ℕ × ℕ) := pr G2 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA1Ok : ∀ e ∈ projA1, HasGrade 1 e := by
  intro e he
  unfold projA1 pr at he
  exact G2ok e (List.mem_of_mem_filter he)

def projB1 : List (ℕ × ℕ) := pr G2 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projB1Ok : ∀ e ∈ projB1, HasGrade 1 e := by
  intro e he
  unfold projB1 pr at he
  exact G2ok e (List.mem_of_mem_filter he)

noncomputable def scan1F (p : ℕ × ℕ) : Bool := !chk [] projF1 1 11 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx0 : scan1F (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx1 : scan1F (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx2 : scan1F (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx3 : scan1F (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx4 : scan1F (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx5 : scan1F (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Fx6 : scan1F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1FAll : ∀ p ∈ pieces36, scan1F p = true := consCheck scan1Fx0 (consCheck scan1Fx1 (consCheck scan1Fx2 (consCheck scan1Fx3 (consCheck scan1Fx4 (consCheck scan1Fx5 (consCheck scan1Fx6 (by simp)))))))

noncomputable def scan1A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA1 1 11 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax0 : scan1A (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax1 : scan1A (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax2 : scan1A (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax3 : scan1A (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax4 : scan1A (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax5 : scan1A (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Ax6 : scan1A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1AAll : ∀ p ∈ pieces36, scan1A p = true := consCheck scan1Ax0 (consCheck scan1Ax1 (consCheck scan1Ax2 (consCheck scan1Ax3 (consCheck scan1Ax4 (consCheck scan1Ax5 (consCheck scan1Ax6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_1 : Imp [] 1 12 := by
  apply floorBySlices projF1Ok projA1Ok (by decide +kernel) (by decide +kernel) (by decide) cover36
  · intro p hp; simpa only [scan1F, Bool.not_eq_true'] using scan1FAll p hp
  · intro p hp; simpa only [scan1A, Bool.not_eq_true'] using scan1AAll p hp
  · decide +kernel

noncomputable def scan1B (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projB1 1 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx0 : scan1B (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx1 : scan1B (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx2 : scan1B (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx3 : scan1B (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx4 : scan1B (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx5 : scan1B (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1Bx6 : scan1B (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan1BAll : ∀ p ∈ pieces36, scan1B p = true := consCheck scan1Bx0 (consCheck scan1Bx1 (consCheck scan1Bx2 (consCheck scan1Bx3 (consCheck scan1Bx4 (consCheck scan1Bx5 (consCheck scan1Bx6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_1 : HasGrade 1 (1,12) := by
  apply gradeBySlices  p_1 projB1Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) cover36
  intro p hp; simpa only [scan1B, Bool.not_eq_true'] using scan1BAll p hp

def projF2 : List (ℕ × ℕ) := pr P2 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF2Ok : ∀ e ∈ projF2, Imp [] e.1 e.2 := by
  intro e he
  unfold projF2 pr at he
  exact P2ok e (List.mem_of_mem_filter he)

def projA2 : List (ℕ × ℕ) := pr G2 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA2Ok : ∀ e ∈ projA2, HasGrade 1 e := by
  intro e he
  unfold projA2 pr at he
  exact G2ok e (List.mem_of_mem_filter he)

def projB2 : List (ℕ × ℕ) := pr G2 2
noncomputable def scan2F (p : ℕ × ℕ) : Bool := !chk [] projF2 2 12 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx0 : scan2F (sliceMask 18 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx1 : scan2F (sliceMask 18 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx2 : scan2F (sliceMask 18 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx3 : scan2F (sliceMask 18 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx4 : scan2F (sliceMask 18 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx5 : scan2F (sliceMask 18 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx6 : scan2F (sliceMask 18 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx7 : scan2F (sliceMask 18 7,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx8 : scan2F (sliceMask 18 8,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx9 : scan2F (sliceMask 18 9,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx10 : scan2F (sliceMask 18 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx11 : scan2F (sliceMask 18 11,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Fx12 : scan2F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2FAll : ∀ p ∈ pieces18, scan2F p = true := consCheck scan2Fx0 (consCheck scan2Fx1 (consCheck scan2Fx2 (consCheck scan2Fx3 (consCheck scan2Fx4 (consCheck scan2Fx5 (consCheck scan2Fx6 (consCheck scan2Fx7 (consCheck scan2Fx8 (consCheck scan2Fx9 (consCheck scan2Fx10 (consCheck scan2Fx11 (consCheck scan2Fx12 (by simp)))))))))))))

noncomputable def scan2A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA2 2 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax0 : scan2A (sliceMask 18 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax1 : scan2A (sliceMask 18 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax2 : scan2A (sliceMask 18 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax3 : scan2A (sliceMask 18 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax4 : scan2A (sliceMask 18 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax5 : scan2A (sliceMask 18 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax6 : scan2A (sliceMask 18 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax7 : scan2A (sliceMask 18 7,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax8 : scan2A (sliceMask 18 8,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax9 : scan2A (sliceMask 18 9,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax10 : scan2A (sliceMask 18 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax11 : scan2A (sliceMask 18 11,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Ax12 : scan2A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2AAll : ∀ p ∈ pieces18, scan2A p = true := consCheck scan2Ax0 (consCheck scan2Ax1 (consCheck scan2Ax2 (consCheck scan2Ax3 (consCheck scan2Ax4 (consCheck scan2Ax5 (consCheck scan2Ax6 (consCheck scan2Ax7 (consCheck scan2Ax8 (consCheck scan2Ax9 (consCheck scan2Ax10 (consCheck scan2Ax11 (consCheck scan2Ax12 (by simp)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_2 : Imp [] 2 13 := by
  apply floorBySlices projF2Ok projA2Ok (by decide +kernel) (by decide +kernel) (by decide) cover18
  · intro p hp; simpa only [scan2F, Bool.not_eq_true'] using scan2FAll p hp
  · intro p hp; simpa only [scan2A, Bool.not_eq_true'] using scan2AAll p hp
  · decide +kernel

noncomputable def scan2B (p : ℕ × ℕ) : Bool := !BinarySearch.Ordered.chk [] stronger2 2 13 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx4 : scan2B (sliceMask 6 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx5 : scan2B (sliceMask 6 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx6 : scan2B (sliceMask 6 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx10 : scan2B (sliceMask 6 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx11 : scan2B (sliceMask 6 11,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx13 : scan2B (sliceMask 6 13,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx14 : scan2B (sliceMask 6 14,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx19 : scan2B (sliceMask 6 19,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx20 : scan2B (sliceMask 6 20,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx27 : scan2B (sliceMask 3 51,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx30 : scan2B (sliceMask 3 54,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx32 : scan2B (sliceMask 1 168,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx34 : scan2B (sliceMask 1 170,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx41 : scan2B (sliceMask 3 66,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx44 : scan2B (sliceMask 3 69,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2Bx45 : scan2B (sliceMask 1 210,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2BRemaining : scan2B ((appendWord (Nat.shiftLeft (appendWord (appendWord 0x387e3f 0xfffffae3f1fffff) 0xfc003fffffc003f) 12) 0xffffc0000ffffff),1) = true := by decide +kernel

def scan2BPieces : List (ℕ × ℕ) := [(sliceMask 6 4,0), (sliceMask 6 5,0), (sliceMask 6 6,0), (sliceMask 6 10,0), (sliceMask 6 11,0), (sliceMask 6 13,0), (sliceMask 6 14,0), (sliceMask 6 19,0), (sliceMask 6 20,0), (sliceMask 3 51,0), (sliceMask 3 54,0), (sliceMask 1 168,0), (sliceMask 1 170,0), (sliceMask 3 66,0), (sliceMask 3 69,0), (sliceMask 1 210,0), ((appendWord (Nat.shiftLeft (appendWord (appendWord 0x387e3f 0xfffffae3f1fffff) 0xfc003fffffc003f) 12) 0xffffc0000ffffff),1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan2BAll : ∀ p ∈ scan2BPieces, scan2B p = true := consCheck scan2Bx4 (consCheck scan2Bx5 (consCheck scan2Bx6 (consCheck scan2Bx10 (consCheck scan2Bx11 (consCheck scan2Bx13 (consCheck scan2Bx14 (consCheck scan2Bx19 (consCheck scan2Bx20 (consCheck scan2Bx27 (consCheck scan2Bx30 (consCheck scan2Bx32 (consCheck scan2Bx34 (consCheck scan2Bx41 (consCheck scan2Bx44 (consCheck scan2Bx45 (consCheck scan2BRemaining (by simp)))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_2 : HasGrade 1 (2,13) := by
  apply gradeByOrdered (M := scan2BPieces) p_2 stronger2Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp; simpa only [scan2B, Bool.not_eq_true'] using scan2BAll p hp

def projF4 : List (ℕ × ℕ) := pr P2 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF4Ok : ∀ e ∈ projF4, Imp [] e.1 e.2 := by
  intro e he
  unfold projF4 pr at he
  exact P2ok e (List.mem_of_mem_filter he)

def projA4 : List (ℕ × ℕ) := pr G2 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA4Ok : ∀ e ∈ projA4, HasGrade 1 e := by
  intro e he
  unfold projA4 pr at he
  exact G2ok e (List.mem_of_mem_filter he)

def projB4 : List (ℕ × ℕ) := pr G2 4
noncomputable def scan4F (p : ℕ × ℕ) : Bool := !chk [] projF4 4 12 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx0 : scan4F (sliceMask 18 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx1 : scan4F (sliceMask 18 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx2 : scan4F (sliceMask 18 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx3 : scan4F (sliceMask 18 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx4 : scan4F (sliceMask 18 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx5 : scan4F (sliceMask 18 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx6 : scan4F (sliceMask 18 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx7 : scan4F (sliceMask 18 7,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx8 : scan4F (sliceMask 18 8,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx9 : scan4F (sliceMask 18 9,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx10 : scan4F (sliceMask 18 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx11 : scan4F (sliceMask 18 11,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Fx12 : scan4F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4FAll : ∀ p ∈ pieces18, scan4F p = true := consCheck scan4Fx0 (consCheck scan4Fx1 (consCheck scan4Fx2 (consCheck scan4Fx3 (consCheck scan4Fx4 (consCheck scan4Fx5 (consCheck scan4Fx6 (consCheck scan4Fx7 (consCheck scan4Fx8 (consCheck scan4Fx9 (consCheck scan4Fx10 (consCheck scan4Fx11 (consCheck scan4Fx12 (by simp)))))))))))))

noncomputable def scan4A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA4 4 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax0 : scan4A (sliceMask 18 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax1 : scan4A (sliceMask 18 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax2 : scan4A (sliceMask 18 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax3 : scan4A (sliceMask 18 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax4 : scan4A (sliceMask 18 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax5 : scan4A (sliceMask 18 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax6 : scan4A (sliceMask 18 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax7 : scan4A (sliceMask 18 7,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax8 : scan4A (sliceMask 18 8,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax9 : scan4A (sliceMask 18 9,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax10 : scan4A (sliceMask 18 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax11 : scan4A (sliceMask 18 11,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Ax12 : scan4A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4AAll : ∀ p ∈ pieces18, scan4A p = true := consCheck scan4Ax0 (consCheck scan4Ax1 (consCheck scan4Ax2 (consCheck scan4Ax3 (consCheck scan4Ax4 (consCheck scan4Ax5 (consCheck scan4Ax6 (consCheck scan4Ax7 (consCheck scan4Ax8 (consCheck scan4Ax9 (consCheck scan4Ax10 (consCheck scan4Ax11 (consCheck scan4Ax12 (by simp)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_4 : Imp [] 4 13 := by
  apply floorBySlices projF4Ok projA4Ok (by decide +kernel) (by decide +kernel) (by decide) cover18
  · intro p hp; simpa only [scan4F, Bool.not_eq_true'] using scan4FAll p hp
  · intro p hp; simpa only [scan4A, Bool.not_eq_true'] using scan4AAll p hp
  · decide +kernel

noncomputable def scan4B (p : ℕ × ℕ) : Bool := !BinarySearch.Ordered.chk [] stronger4 4 13 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx0 : scan4B (sliceMask 6 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx3 : scan4B (sliceMask 6 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx4 : scan4B (sliceMask 6 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx6 : scan4B (sliceMask 6 6,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx7 : scan4B (sliceMask 6 7,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx9 : scan4B (sliceMask 6 9,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx10 : scan4B (sliceMask 6 10,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx14 : scan4B (sliceMask 6 14,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx15 : scan4B (sliceMask 6 15,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx16 : scan4B (sliceMask 6 16,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx18 : scan4B (sliceMask 6 18,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx22 : scan4B (sliceMask 6 22,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx26 : scan4B (sliceMask 3 50,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx32 : scan4B (sliceMask 1 168,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx38 : scan4B (sliceMask 6 30,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4Bx43 : scan4B (sliceMask 3 68,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4BRemaining : scan4B ((appendWord (appendWord (appendWord 0x3f8ffffc0 0xffefffe3ffc0fff) 0xfc0fc0000ffffc0) 0x3f000fc003ffc0),1) = true := by decide +kernel

def scan4BPieces : List (ℕ × ℕ) := [(sliceMask 6 0,0), (sliceMask 6 3,0), (sliceMask 6 4,0), (sliceMask 6 6,0), (sliceMask 6 7,0), (sliceMask 6 9,0), (sliceMask 6 10,0), (sliceMask 6 14,0), (sliceMask 6 15,0), (sliceMask 6 16,0), (sliceMask 6 18,0), (sliceMask 6 22,0), (sliceMask 3 50,0), (sliceMask 1 168,0), (sliceMask 6 30,0), (sliceMask 3 68,0), ((appendWord (appendWord (appendWord 0x3f8ffffc0 0xffefffe3ffc0fff) 0xfc0fc0000ffffc0) 0x3f000fc003ffc0),1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan4BAll : ∀ p ∈ scan4BPieces, scan4B p = true := consCheck scan4Bx0 (consCheck scan4Bx3 (consCheck scan4Bx4 (consCheck scan4Bx6 (consCheck scan4Bx7 (consCheck scan4Bx9 (consCheck scan4Bx10 (consCheck scan4Bx14 (consCheck scan4Bx15 (consCheck scan4Bx16 (consCheck scan4Bx18 (consCheck scan4Bx22 (consCheck scan4Bx26 (consCheck scan4Bx32 (consCheck scan4Bx38 (consCheck scan4Bx43 (consCheck scan4BRemaining (by simp)))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_4 : HasGrade 1 (4,13) := by
  apply gradeByOrdered (M := scan4BPieces) p_4 stronger4Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp; simpa only [scan4B, Bool.not_eq_true'] using scan4BAll p hp

def projF8 : List (ℕ × ℕ) := [(9,10), (12,9), (72,9), (40,9), (24,8), (136,9), (13,7), (11,7), (14,8), (76,6), (74,7), (44,8), (42,8), (104,6), (25,6), (28,7), (26,7), (88,5), (56,5), (140,6), (138,7), (200,5), (168,6), (152,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF8Ok : ∀ e ∈ projF8, Imp [] e.1 e.2 := consFloor p_9 (consFloor p_12 (consFloor p_72 (consFloor p_40 (consFloor p_24 (consFloor p_136 (consFloor p_13 (consFloor p_11 (consFloor p_14 (consFloor p_76 (consFloor p_74 (consFloor p_44 (consFloor p_42 (consFloor p_104 (consFloor p_25 (consFloor p_28 (consFloor p_26 (consFloor p_88 (consFloor p_56 (consFloor p_140 (consFloor p_138 (consFloor p_200 (consFloor p_168 (consFloor p_152 (P5ok))))))))))))))))))))))))

def projA8 : List (ℕ × ℕ) := [(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA8Ok : ∀ e ∈ projA8, HasGrade 1 e := consGrade g_9 (G5ok)

def projB8 : List (ℕ × ℕ) := [(9,10), (12,9), (72,9), (40,9), (24,8), (136,9), (13,7), (11,7), (14,8), (76,6), (74,7), (44,8), (42,8), (104,6), (25,6), (28,7), (26,7), (88,5), (56,5), (140,6), (138,7), (200,5), (168,6), (152,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projB8Ok : ∀ e ∈ projB8, HasGrade 1 e := consGrade g_9 (consGrade g_12 (consGrade g_72 (consGrade g_40 (consGrade g_24 (consGrade g_136 (consGrade g_13 (consGrade g_11 (consGrade g_14 (consGrade g_76 (consGrade g_74 (consGrade g_44 (consGrade g_42 (consGrade g_104 (consGrade g_25 (consGrade g_28 (consGrade g_26 (consGrade g_88 (consGrade g_56 (consGrade g_140 (consGrade g_138 (consGrade g_200 (consGrade g_168 (consGrade g_152 (G5ok))))))))))))))))))))))))

noncomputable def scan8F (p : ℕ × ℕ) : Bool := !chk [] projF8 8 11 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx0 : scan8F (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx1 : scan8F (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx2 : scan8F (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx3 : scan8F (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx4 : scan8F (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx5 : scan8F (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Fx6 : scan8F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8FAll : ∀ p ∈ pieces36, scan8F p = true := consCheck scan8Fx0 (consCheck scan8Fx1 (consCheck scan8Fx2 (consCheck scan8Fx3 (consCheck scan8Fx4 (consCheck scan8Fx5 (consCheck scan8Fx6 (by simp)))))))

noncomputable def scan8A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA8 8 11 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax0 : scan8A (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax1 : scan8A (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax2 : scan8A (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax3 : scan8A (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax4 : scan8A (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax5 : scan8A (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Ax6 : scan8A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8AAll : ∀ p ∈ pieces36, scan8A p = true := consCheck scan8Ax0 (consCheck scan8Ax1 (consCheck scan8Ax2 (consCheck scan8Ax3 (consCheck scan8Ax4 (consCheck scan8Ax5 (consCheck scan8Ax6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_8 : Imp [] 8 12 := by
  apply floorBySlices projF8Ok projA8Ok (by decide +kernel) (by decide +kernel) (by decide) cover36
  · intro p hp; simpa only [scan8F, Bool.not_eq_true'] using scan8FAll p hp
  · intro p hp; simpa only [scan8A, Bool.not_eq_true'] using scan8AAll p hp
  · decide +kernel

noncomputable def scan8B (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projB8 8 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx0 : scan8B (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx1 : scan8B (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx2 : scan8B (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx3 : scan8B (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx4 : scan8B (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx5 : scan8B (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8Bx6 : scan8B (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan8BAll : ∀ p ∈ pieces36, scan8B p = true := consCheck scan8Bx0 (consCheck scan8Bx1 (consCheck scan8Bx2 (consCheck scan8Bx3 (consCheck scan8Bx4 (consCheck scan8Bx5 (consCheck scan8Bx6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_8 : HasGrade 1 (8,12) := by
  apply gradeBySlices  p_8 projB8Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) cover36
  intro p hp; simpa only [scan8B, Bool.not_eq_true'] using scan8BAll p hp

def projF16 : List (ℕ × ℕ) := [(22,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF16Ok : ∀ e ∈ projF16, Imp [] e.1 e.2 := consFloor p_22 (P5ok)

def projA16 : List (ℕ × ℕ) := [(17,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA16Ok : ∀ e ∈ projA16, HasGrade 1 e := consGrade g_17 (G5ok)

def projB16 : List (ℕ × ℕ) := pr G2 16
noncomputable def scan16F (p : ℕ × ℕ) : Bool := !chk [] projF16 16 9 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Fx0 : scan16F (sliceMask 72 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Fx1 : scan16F (sliceMask 72 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Fx2 : scan16F (sliceMask 72 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Fx3 : scan16F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16FAll : ∀ p ∈ pieces72, scan16F p = true := consCheck scan16Fx0 (consCheck scan16Fx1 (consCheck scan16Fx2 (consCheck scan16Fx3 (by simp))))

noncomputable def scan16A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA16 16 9 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Ax0 : scan16A (sliceMask 72 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Ax1 : scan16A (sliceMask 72 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Ax2 : scan16A (sliceMask 72 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16Ax3 : scan16A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan16AAll : ∀ p ∈ pieces72, scan16A p = true := consCheck scan16Ax0 (consCheck scan16Ax1 (consCheck scan16Ax2 (consCheck scan16Ax3 (by simp))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_16 : Imp [] 16 10 := by
  apply floorBySlices projF16Ok projA16Ok (by decide +kernel) (by decide +kernel) (by decide) cover72
  · intro p hp; simpa only [scan16F, Bool.not_eq_true'] using scan16FAll p hp
  · intro p hp; simpa only [scan16A, Bool.not_eq_true'] using scan16AAll p hp
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_16 : HasGrade 1 (16,9) := gradeWeak (t := 1) p_16

def projF32 : List (ℕ × ℕ) := pr P2 32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF32Ok : ∀ e ∈ projF32, Imp [] e.1 e.2 := by
  intro e he
  unfold projF32 pr at he
  exact P2ok e (List.mem_of_mem_filter he)

def projA32 : List (ℕ × ℕ) := pr G2 32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA32Ok : ∀ e ∈ projA32, HasGrade 1 e := by
  intro e he
  unfold projA32 pr at he
  exact G2ok e (List.mem_of_mem_filter he)

def projB32 : List (ℕ × ℕ) := pr G2 32
noncomputable def scan32F (p : ℕ × ℕ) : Bool := !chk [] projF32 32 11 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx0 : scan32F (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx1 : scan32F (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx2 : scan32F (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx3 : scan32F (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx4 : scan32F (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx5 : scan32F (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Fx6 : scan32F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32FAll : ∀ p ∈ pieces36, scan32F p = true := consCheck scan32Fx0 (consCheck scan32Fx1 (consCheck scan32Fx2 (consCheck scan32Fx3 (consCheck scan32Fx4 (consCheck scan32Fx5 (consCheck scan32Fx6 (by simp)))))))

noncomputable def scan32A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA32 32 11 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax0 : scan32A (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax1 : scan32A (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax2 : scan32A (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax3 : scan32A (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax4 : scan32A (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax5 : scan32A (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32Ax6 : scan32A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan32AAll : ∀ p ∈ pieces36, scan32A p = true := consCheck scan32Ax0 (consCheck scan32Ax1 (consCheck scan32Ax2 (consCheck scan32Ax3 (consCheck scan32Ax4 (consCheck scan32Ax5 (consCheck scan32Ax6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_32 : Imp [] 32 12 := by
  apply floorBySlices projF32Ok projA32Ok (by decide +kernel) (by decide +kernel) (by decide) cover36
  · intro p hp; simpa only [scan32F, Bool.not_eq_true'] using scan32FAll p hp
  · intro p hp; simpa only [scan32A, Bool.not_eq_true'] using scan32AAll p hp
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_32 : HasGrade 1 (32,11) := gradeWeak (t := 1) p_32

def projF64 : List (ℕ × ℕ) := [(65,9), (66,10), (68,10), (72,9), (80,8), (96,9), (192,8), (67,7), (69,7), (73,7), (81,5), (82,7), (84,7), (88,5), (97,6), (104,6), (112,5), (193,5), (194,7), (200,5), (208,5), (224,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF64Ok : ∀ e ∈ projF64, Imp [] e.1 e.2 := consFloor p_65 (consFloor p_66 (consFloor p_68 (consFloor p_72 (consFloor p_80 (consFloor p_96 (consFloor p_192 (consFloor p_67 (consFloor p_69 (consFloor p_73 (consFloor p_81 (consFloor p_82 (consFloor p_84 (consFloor p_88 (consFloor p_97 (consFloor p_104 (consFloor p_112 (consFloor p_193 (consFloor p_194 (consFloor p_200 (consFloor p_208 (consFloor p_224 (P5ok))))))))))))))))))))))

def projA64 : List (ℕ × ℕ) := [(66,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA64Ok : ∀ e ∈ projA64, HasGrade 1 e := consGrade g_66 (G5ok)

def projB64 : List (ℕ × ℕ) := [(65,9), (66,10), (68,10), (72,9), (80,8), (96,9), (192,8), (67,7), (69,7), (73,7), (81,5), (82,7), (84,7), (88,5), (97,6), (104,6), (112,5), (193,5), (194,7), (196,6), (200,5), (208,5), (224,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projB64Ok : ∀ e ∈ projB64, HasGrade 1 e := consGrade g_65 (consGrade g_66 (consGrade g_68 (consGrade g_72 (consGrade g_80 (consGrade g_96 (consGrade g_192 (consGrade g_67 (consGrade g_69 (consGrade g_73 (consGrade g_81 (consGrade g_82 (consGrade g_84 (consGrade g_88 (consGrade g_97 (consGrade g_104 (consGrade g_112 (consGrade g_193 (consGrade g_194 (consGrade g_196 (consGrade g_200 (consGrade g_208 (consGrade g_224 (G5ok)))))))))))))))))))))))

noncomputable def scan64F (p : ℕ × ℕ) : Bool := !chk [] projF64 64 11 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx0 : scan64F (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx1 : scan64F (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx2 : scan64F (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx3 : scan64F (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx4 : scan64F (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx5 : scan64F (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Fx6 : scan64F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64FAll : ∀ p ∈ pieces36, scan64F p = true := consCheck scan64Fx0 (consCheck scan64Fx1 (consCheck scan64Fx2 (consCheck scan64Fx3 (consCheck scan64Fx4 (consCheck scan64Fx5 (consCheck scan64Fx6 (by simp)))))))

noncomputable def scan64A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA64 64 11 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax0 : scan64A (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax1 : scan64A (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax2 : scan64A (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax3 : scan64A (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax4 : scan64A (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax5 : scan64A (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Ax6 : scan64A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64AAll : ∀ p ∈ pieces36, scan64A p = true := consCheck scan64Ax0 (consCheck scan64Ax1 (consCheck scan64Ax2 (consCheck scan64Ax3 (consCheck scan64Ax4 (consCheck scan64Ax5 (consCheck scan64Ax6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_64 : Imp [] 64 12 := by
  apply floorBySlices projF64Ok projA64Ok (by decide +kernel) (by decide +kernel) (by decide) cover36
  · intro p hp; simpa only [scan64F, Bool.not_eq_true'] using scan64FAll p hp
  · intro p hp; simpa only [scan64A, Bool.not_eq_true'] using scan64AAll p hp
  · decide +kernel

noncomputable def scan64B (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projB64 64 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx0 : scan64B (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx1 : scan64B (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx2 : scan64B (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx3 : scan64B (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx4 : scan64B (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx5 : scan64B (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64Bx6 : scan64B (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan64BAll : ∀ p ∈ pieces36, scan64B p = true := consCheck scan64Bx0 (consCheck scan64Bx1 (consCheck scan64Bx2 (consCheck scan64Bx3 (consCheck scan64Bx4 (consCheck scan64Bx5 (consCheck scan64Bx6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_64 : HasGrade 1 (64,12) := by
  apply gradeBySlices  p_64 projB64Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) cover36
  intro p hp; simpa only [scan64B, Bool.not_eq_true'] using scan64BAll p hp

def projF128 : List (ℕ × ℕ) := [(129,9), (130,10), (132,10), (136,9), (144,8), (160,9), (192,8), (131,7), (133,7), (137,7), (145,5), (146,7), (148,7), (152,5), (161,6), (168,6), (176,5), (193,5), (194,7), (200,5), (208,5), (224,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projF128Ok : ∀ e ∈ projF128, Imp [] e.1 e.2 := consFloor p_129 (consFloor p_130 (consFloor p_132 (consFloor p_136 (consFloor p_144 (consFloor p_160 (consFloor p_192 (consFloor p_131 (consFloor p_133 (consFloor p_137 (consFloor p_145 (consFloor p_146 (consFloor p_148 (consFloor p_152 (consFloor p_161 (consFloor p_168 (consFloor p_176 (consFloor p_193 (consFloor p_194 (consFloor p_200 (consFloor p_208 (consFloor p_224 (P5ok))))))))))))))))))))))

def projA128 : List (ℕ × ℕ) := [(130,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projA128Ok : ∀ e ∈ projA128, HasGrade 1 e := consGrade g_130 (G5ok)

def projB128 : List (ℕ × ℕ) := [(129,9), (130,10), (132,10), (136,9), (144,8), (160,9), (192,8), (131,7), (133,7), (137,7), (145,5), (146,7), (148,7), (152,5), (161,6), (168,6), (176,5), (193,5), (194,7), (196,6), (200,5), (208,5), (224,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projB128Ok : ∀ e ∈ projB128, HasGrade 1 e := consGrade g_129 (consGrade g_130 (consGrade g_132 (consGrade g_136 (consGrade g_144 (consGrade g_160 (consGrade g_192 (consGrade g_131 (consGrade g_133 (consGrade g_137 (consGrade g_145 (consGrade g_146 (consGrade g_148 (consGrade g_152 (consGrade g_161 (consGrade g_168 (consGrade g_176 (consGrade g_193 (consGrade g_194 (consGrade g_196 (consGrade g_200 (consGrade g_208 (consGrade g_224 (G5ok)))))))))))))))))))))))

noncomputable def scan128F (p : ℕ × ℕ) : Bool := !chk [] projF128 128 11 0 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx0 : scan128F (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx1 : scan128F (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx2 : scan128F (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx3 : scan128F (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx4 : scan128F (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx5 : scan128F (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Fx6 : scan128F (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128FAll : ∀ p ∈ pieces36, scan128F p = true := consCheck scan128Fx0 (consCheck scan128Fx1 (consCheck scan128Fx2 (consCheck scan128Fx3 (consCheck scan128Fx4 (consCheck scan128Fx5 (consCheck scan128Fx6 (by simp)))))))

noncomputable def scan128A (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projA128 128 11 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax0 : scan128A (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax1 : scan128A (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax2 : scan128A (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax3 : scan128A (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax4 : scan128A (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax5 : scan128A (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Ax6 : scan128A (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128AAll : ∀ p ∈ pieces36, scan128A p = true := consCheck scan128Ax0 (consCheck scan128Ax1 (consCheck scan128Ax2 (consCheck scan128Ax3 (consCheck scan128Ax4 (consCheck scan128Ax5 (consCheck scan128Ax6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_128 : Imp [] 128 12 := by
  apply floorBySlices projF128Ok projA128Ok (by decide +kernel) (by decide +kernel) (by decide) cover36
  · intro p hp; simpa only [scan128F, Bool.not_eq_true'] using scan128FAll p hp
  · intro p hp; simpa only [scan128A, Bool.not_eq_true'] using scan128AAll p hp
  · decide +kernel

noncomputable def scan128B (p : ℕ × ℕ) : Bool := !BinarySearch.chk [] projB128 128 12 1 p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx0 : scan128B (sliceMask 36 0,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx1 : scan128B (sliceMask 36 1,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx2 : scan128B (sliceMask 36 2,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx3 : scan128B (sliceMask 36 3,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx4 : scan128B (sliceMask 36 4,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx5 : scan128B (sliceMask 36 5,0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128Bx6 : scan128B (0,1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan128BAll : ∀ p ∈ pieces36, scan128B p = true := consCheck scan128Bx0 (consCheck scan128Bx1 (consCheck scan128Bx2 (consCheck scan128Bx3 (consCheck scan128Bx4 (consCheck scan128Bx5 (consCheck scan128Bx6 (by simp)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_128 : HasGrade 1 (128,12) := by
  apply gradeBySlices  p_128 projB128Ok (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) cover36
  intro p hp; simpa only [scan128B, Bool.not_eq_true'] using scan128BAll p hp

def P1 : List (ℕ × ℕ) := [(1, 12), (2, 13), (4, 13), (8, 12), (16, 10), (32, 12), (64, 12), (128, 12)] ++ P2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P1ok : ∀ e ∈ P1, Imp [] e.1 e.2 := consFloor p_1 (consFloor p_2 (consFloor p_4 (consFloor p_8 (consFloor p_16 (consFloor p_32 (consFloor p_64 (consFloor p_128 (P2ok))))))))

def G1 : List (ℕ × ℕ) := [(1, 12), (2, 13), (4, 13), (8, 12), (16, 9), (32, 11), (64, 12), (128, 12)] ++ G2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G1ok : ∀ e ∈ G1, HasGrade 1 e := consGrade g_1 (consGrade g_2 (consGrade g_4 (consGrade g_8 (consGrade g_16 (consGrade g_32 (consGrade g_64 (consGrade g_128 (G2ok))))))))

def positive3x0 : List (ℕ × ℕ) := [(533,5), (537,5), (540,5), (549,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x0Ok : ∀ e ∈ positive3x0, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x4 : List (ℕ × ℕ) := [(553,5), (556,5), (564,7), (596,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x4Ok : ∀ e ∈ positive3x4, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x8 : List (ℕ × ℕ) := [(612,5), (660,5), (676,5), (1106,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x8Ok : ∀ e ∈ positive3x8, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x12 : List (ℕ × ℕ) := [(1170,5), (1218,5), (8199,5), (8203,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x12Ok : ∀ e ∈ positive3x12, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x16 : List (ℕ × ℕ) := [(8205,5), (8206,5), (8211,5), (8217,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x16Ok : ∀ e ∈ positive3x16, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x20 : List (ℕ × ℕ) := [(8218,5), (8259,5), (8265,5), (8266,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x20Ok : ∀ e ∈ positive3x20, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positive3x24 : List (ℕ × ℕ) := [(8323,5), (8329,5), (8330,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive3x24Ok : ∀ e ∈ positive3x24, PositiveBound e :=
  positiveRows (before := []) (by simp) (by decide +kernel)

def positiveLevel3 : List (ℕ × ℕ) := positive3x0 ++ (positive3x4 ++ (positive3x8 ++ (positive3x12 ++ (positive3x16 ++ (positive3x20 ++ (positive3x24 ++ ([])))))))

lemma positiveLevel3Ok : ∀ e ∈ positiveLevel3, PositiveBound e := (positiveAppend positive3x0Ok (positiveAppend positive3x4Ok (positiveAppend positive3x8Ok (positiveAppend positive3x12Ok (positiveAppend positive3x16Ok (positiveAppend positive3x20Ok (positiveAppend positive3x24Ok (by simp))))))))

def positive2x0 : List (ℕ × ℕ) := [(517,6), (521,6), (524,6), (529,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x0Ok : ∀ e ∈ positive2x0, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x4 : List (ℕ × ℕ) := [(532,8), (536,6), (545,6), (548,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x4Ok : ∀ e ∈ positive2x4, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x8 : List (ℕ × ℕ) := [(552,6), (560,8), (580,6), (592,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x8Ok : ∀ e ∈ positive2x8, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x12 : List (ℕ × ℕ) := [(608,6), (644,6), (656,6), (672,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x12Ok : ∀ e ∈ positive2x12, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x16 : List (ℕ × ℕ) := [(1042,6), (1090,6), (1154,6), (8195,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x16Ok : ∀ e ∈ positive2x16, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x20 : List (ℕ × ℕ) := [(8197,6), (8198,6), (8201,8), (8202,8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x20Ok : ∀ e ∈ positive2x20, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x24 : List (ℕ × ℕ) := [(8204,6), (8209,6), (8210,6), (8216,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x24Ok : ∀ e ∈ positive2x24, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x28 : List (ℕ × ℕ) := [(8257,6), (8258,6), (8264,6), (8321,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x28Ok : ∀ e ∈ positive2x28, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positive2x32 : List (ℕ × ℕ) := [(8322,6), (8328,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive2x32Ok : ∀ e ∈ positive2x32, PositiveBound e :=
  positiveRows (before := positiveLevel3) positiveLevel3Ok (by decide +kernel)

def positiveLevel2 : List (ℕ × ℕ) := positive2x0 ++ (positive2x4 ++ (positive2x8 ++ (positive2x12 ++ (positive2x16 ++ (positive2x20 ++ (positive2x24 ++ (positive2x28 ++ (positive2x32 ++ (positiveLevel3)))))))))

lemma positiveLevel2Ok : ∀ e ∈ positiveLevel2, PositiveBound e := (positiveAppend positive2x0Ok (positiveAppend positive2x4Ok (positiveAppend positive2x8Ok (positiveAppend positive2x12Ok (positiveAppend positive2x16Ok (positiveAppend positive2x20Ok (positiveAppend positive2x24Ok (positiveAppend positive2x28Ok (positiveAppend positive2x32Ok positiveLevel3Ok)))))))))

def positive1x0 : List (ℕ × ℕ) := [(513,7), (516,9), (520,7), (528,9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive1x0Ok : ∀ e ∈ positive1x0, PositiveBound e :=
  positiveRows (before := positiveLevel2) positiveLevel2Ok (by decide +kernel)

def positive1x4 : List (ℕ × ℕ) := [(544,9), (576,7), (640,7), (1026,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive1x4Ok : ∀ e ∈ positive1x4, PositiveBound e :=
  positiveRows (before := positiveLevel2) positiveLevel2Ok (by decide +kernel)

def positive1x8 : List (ℕ × ℕ) := [(8193,9), (8194,9), (8196,7), (8200,9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive1x8Ok : ∀ e ∈ positive1x8, PositiveBound e :=
  positiveRows (before := positiveLevel2) positiveLevel2Ok (by decide +kernel)

def positive1x12 : List (ℕ × ℕ) := [(8208,7), (8256,7), (8320,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive1x12Ok : ∀ e ∈ positive1x12, PositiveBound e :=
  positiveRows (before := positiveLevel2) positiveLevel2Ok (by decide +kernel)

def positiveLevel1 : List (ℕ × ℕ) := positive1x0 ++ (positive1x4 ++ (positive1x8 ++ (positive1x12 ++ (positiveLevel2))))

lemma positiveLevel1Ok : ∀ e ∈ positiveLevel1, PositiveBound e := (positiveAppend positive1x0Ok (positiveAppend positive1x4Ok (positiveAppend positive1x8Ok (positiveAppend positive1x12Ok positiveLevel2Ok))))

def positive0x0 : List (ℕ × ℕ) := [(512,10), (1024,8), (2048,6), (4096,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive0x0Ok : ∀ e ∈ positive0x0, PositiveBound e :=
  positiveRows (before := positiveLevel1) positiveLevel1Ok (by decide +kernel)

def positive0x4 : List (ℕ × ℕ) := [(8192,10), (16384,6), (32768,6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma positive0x4Ok : ∀ e ∈ positive0x4, PositiveBound e :=
  positiveRows (before := positiveLevel1) positiveLevel1Ok (by decide +kernel)

def positiveLevel0 : List (ℕ × ℕ) := positive0x0 ++ (positive0x4 ++ (positiveLevel1))

lemma positiveLevel0Ok : ∀ e ∈ positiveLevel0, PositiveBound e := (positiveAppend positive0x0Ok (positiveAppend positive0x4Ok positiveLevel1Ok))

def positiveRoot : List (ℕ × ℕ) := positiveLevel0.filter (fun e => decide (7 ≤ e.2) || Nat.beq (e.1 % 256) 0)

lemma positiveRootOk (e : ℕ × ℕ) (he : e ∈ positiveRoot) : HasGrade 1 e := by
  unfold positiveRoot at he
  exact (positiveLevel0Ok e (List.mem_of_mem_filter he)).2

def basePAct : List (ℕ × ℕ) := pr P1 0

lemma basePActok : ∀ e ∈ basePAct, Imp [] e.1 e.2 := by
  intro e he
  unfold basePAct pr at he
  exact P1ok e (List.mem_of_mem_filter he)

def baseGAct : List (ℕ × ℕ) := [(4,13)]

lemma baseGActok : ∀ e ∈ baseGAct, HasGrade 1 e :=
  consGrade g_4 (by simp)

def rootGAct : List (ℕ × ℕ) := [(43,7), (46,7), (54,7)] ++ (pr G1 0 ++ positiveRoot)

lemma rootGActok : ∀ e ∈ rootGAct, HasGrade 1 e := by
  apply consGrade tg_43
  apply consGrade tg_46
  apply consGrade tg_54
  intro e he
  change e ∈ pr G1 0 ++ positiveRoot at he
  rcases List.mem_append.mp he with hin | hin
  · unfold pr at hin
    exact G1ok e (List.mem_of_mem_filter hin)
  · exact positiveRootOk e hin

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_1 : BinarySearch.chk [] (baseGAct) 0 14 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_2 : chk [] (basePAct) 0 14 2 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_3 : chk [] (basePAct) 0 14 3 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_4 : chk [] (basePAct) 0 14 4 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_5 : chk [] (basePAct) 0 14 5 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_6 : chk [] (basePAct) 0 14 6 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_7 : chk [] (basePAct) 0 14 7 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_8 : chk [] (basePAct) 0 14 8 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_9 : chk [] (basePAct) 0 14 9 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_10 : chk [] (basePAct) 0 14 10 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_11 : chk [] (basePAct) 0 14 11 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_12 : chk [] (basePAct) 0 14 12 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_13 : chk [] (basePAct) 0 14 13 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseT_14 : chk [] (basePAct) 0 14 14 FF 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minimumOrFloor : Imp [] 0 15 ∨ ∃ k, monoResult k ∧ Imp [] 0 k := by
  classical
  by_cases small : ∃ q < 15, Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))
  · obtain ⟨q,hq,sol⟩ := small
    obtain ⟨k,hk,t,S,hs,live,lower⟩ :=
      minimumInputLive (by decide +kernel : tz 0 ≠ 0) (by decide +kernel) sol
    by_cases zero : t = 0
    · subst t
      exact Or.inr ⟨k,initialMono hs live,lower⟩
    · exfalso
      have minLive : Min Z0 (mz 0) (tz 0) k t S :=
        ⟨live,fun j hj v => lower j hj (v.mono le_rfl (C_mono hs))⟩
      have ht : t < 15 := lt_of_le_of_lt minLive.size.2 (lt_of_le_of_lt hk hq)
      by_cases one : t = 1
      · subst t
        apply BinarySearch.rejectMinimum (Q := baseGAct) (L := 15) (by decide +kernel)
          (by decide) (by omega) baseGActok hs live lower [(FF,1)] ffull
        intro p inp
        simp only [List.mem_singleton] at inp
        subst p
        exact baseT_1
      · apply imp_reject0 (Q := basePAct) (L := 15) (by decide +kernel)
          (by decide) (by omega) basePActok hs live lower [(FF,1)] ffull
        intro p inp
        simp only [List.mem_singleton] at inp
        subst p
        have two : 2 ≤ t := by omega
        interval_cases t
        · exact baseT_2
        · exact baseT_3
        · exact baseT_4
        · exact baseT_5
        · exact baseT_6
        · exact baseT_7
        · exact baseT_8
        · exact baseT_9
        · exact baseT_10
        · exact baseT_11
        · exact baseT_12
        · exact baseT_13
        · exact baseT_14
  · exact Or.inl (fun q hq sol => small ⟨q,hq,sol⟩)

lemma compareViaMinimum {q u budget : ℕ} (hbudget : budget < 16) (hq : q ≤ budget)
    (hu : u ≤ 1) (st : Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)))
    (either : Imp [] 0 15 ∨ ∃ k, monoResult k ∧ Imp [] 0 k)
    (no : Imp [] 0 15 → ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] 0 →
      Live Z0 (mz 0) (tz 0) 15 1 S → False) : monoResult budget := by
  rcases either with floor | ⟨k,mono,lower⟩
  · exact compareShort hbudget hq hu st floor (no floor)
  · obtain ⟨j,t,S,hj,_,_,hS,hl⟩ := st.liveCount
    have enough : k ≤ budget := by
      by_contra bad
      exact lower j (by omega) (hl.sol.mono le_rfl hS)
    obtain ⟨gs,out,allowed,size,eval⟩ := mono
    exact ⟨gs,out,allowed,size.trans enough,eval⟩

def earlyQ : List (ℕ × ℕ) := [(43,7), (46,7), (54,7), (1,12), (2,13), (4,13), (8,12), (16,9), (32,11), (64,12), (128,12), (3,10), (5,10), (6,10), (9,10), (10,10), (12,9), (17,8), (18,10), (20,10), (24,8), (33,9), (34,10), (36,10), (40,9), (48,8), (65,9), (66,10), (68,10), (72,9), (80,8), (96,9), (129,9), (130,10), (132,10), (136,9), (144,8), (160,9), (192,8), (7,7), (11,7), (13,7), (14,8), (19,7), (21,7), (22,8), (25,6), (26,7), (28,7), (35,8), (37,7), (38,8), (41,8), (42,8), (44,8), (49,5), (50,8), (52,7), (56,5), (67,7), (69,7), (70,7), (73,7), (74,7), (76,6), (81,5), (82,7), (84,7), (88,5), (97,6), (98,7), (100,7), (104,6), (112,5), (131,7), (133,7), (134,7), (137,7), (138,7), (140,6), (145,5), (146,7), (148,7), (152,5), (161,6), (162,7), (164,7), (168,6), (176,5), (193,5), (194,7), (196,6), (200,5), (208,5), (224,5), (512,10), (1024,8), (2048,6), (4096,6), (8192,10), (16384,6), (32768,6), (513,7), (516,9), (520,7), (528,9), (544,9), (576,7), (640,7), (1026,7), (8193,9), (8194,9), (8196,7), (8200,9), (8208,7), (8256,7), (8320,7), (532,8), (548,8), (560,8), (8195,8), (8201,8), (8202,8), (564,7), (8203,7)]

def firstPool : List ℕ := (rawL []).map (fun w => w &&& mz 0)

def distinguishesWire (pool : List ℕ) (w i : ℕ) : Bool :=
  (mz 0).testBit i && (mz 0).testBit (NN+i) && (tz 0).testBit i && !(tz 0).testBit (NN+i) &&
  pool.all (fun v => !(sepb NN true v i) || decide (v=w))

lemma neededAfterGate {pool : List ℕ} {S : Finset ℕ} {k w i : ℕ}
    (cert : distinguishesWire pool w i = true)
    (available : ∀ v ∈ S, v ∈ pool) (live : Live Z0 (mz 0) (tz 0) k 1 S) : w ∈ S := by
  simp only [distinguishesWire,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at cert
  obtain ⟨⟨⟨⟨m1,m2⟩,t1⟩,t2⟩,rows⟩ := cert
  obtain ⟨v,hv,sep⟩ := live.cov m1 m2 t1 t2
  have selected := rows v (available v hv)
  change sepb NN true v i = true at sep
  have eq : v=w := by simpa [sep] using selected
  exact eq ▸ hv

def availableOn (z w : ℕ) : Bool :=
  decide (Cst (mz z) w) || (rawL []).any (fun v => Nat.beq (w &&& mz z) (v &&& mz z))

lemma availableOn_sound {z w : ℕ} (found : availableOn z w = true) :
    w &&& mz z ∈ C (mz z) (WZ [] z) := by
  simp only [availableOn,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at found
  rcases found with constant | ⟨v,hv,eq⟩
  · exact Cst_mem constant
  · exact Or.inl ⟨v,hv,Nat.eq_of_beq_eq_true eq⟩

def pinAfterGate (w z g : ℕ) (required : List (ℕ × ℕ)) : Bool :=
  decide (mz z &&& mz 0 = mz z) && decide (tz z ≠ 0 ∧ tz z ≠ mz z) && availableOn z w &&
  decide (required.map Prod.fst).Nodup &&
  required.all (fun e => decide (Cst (mz z) e.1) &&
    (Nat.beq e.1 w || distinguishesWire (w :: firstPool) e.1 e.2)) &&
  decide (14 < g + required.length + 1)

lemma excludeFirstGate {z g a b : ℕ} {d : Bool} {S U : Finset ℕ} {required : List (ℕ × ℕ)}
    (cert : pinAfterGate (op d a b) z g required = true)
    (grade : HasGrade 1 (z,g)) (initial : (S : Set ℕ) ⊆ WZ [] 0)
    (floor : Imp [] 0 15) (first : Bi Z0 d a b S U)
    (live : Live Z0 (mz 0) (tz 0) 14 1 U) : False := by
  simp only [pinAfterGate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨sub,proper⟩,free⟩,distinct⟩,items⟩,height⟩ := cert
  have gmem : op d a b ∈ U := by obtain ⟨_,V,_,rfl,_⟩ := first; simp
  have pool : ∀ v ∈ U, v ∈ op d a b :: firstPool := by
    intro v hv
    rcases Finset.mem_insert.mp (first.sub.2.2 hv) with eq | old
    · exact List.mem_cons.mpr (Or.inl eq)
    · obtain ⟨x,hx,eq⟩ := initial old
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨x,hx,eq.symm⟩))
  have count : required.length ≤ (U.filter (Cst (mz z))).card := by
    have incl : (required.map Prod.fst).toFinset ⊆ U.filter (Cst (mz z)) := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      obtain ⟨killed,needed⟩ := items e he
      refine Finset.mem_filter.mpr ⟨?_,killed⟩
      simp only [Bool.or_eq_true] at needed
      rcases needed with equal | sep
      · exact (Nat.eq_of_beq_eq_true equal).symm ▸ gmem
      · exact neededAfterGate sep pool live
    simpa only [List.toFinset_card_of_nodup distinct,List.length_map] using Finset.card_le_card incl
  have low : ∀ j < 14+1, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) S) := by
    intro j hj v
    exact floor j hj (v.mono le_rfl (C_mono initial))
  have n0 : tz 0 &&& mz z ≠ 0 := by simpa only [tz_sub sub] using proper.1
  have n1 : tz 0 &&& mz z ≠ mz z := by simpa only [tz_sub sub] using proper.2
  obtain ⟨q,u,hu,hq,tail⟩ := (first.min live low).projectCount sub n0 n1
  rw [tz_sub sub] at tail
  refine grade q u hu (by omega) (tail.widen ?_)
  exact C_Im_sub first.sub.2.2 (availableOn_sound free) (C_mono (Im_WZ sub initial))

abbrev RawCutEntry := Bool × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)

def rawGateInput (i : ℕ) : ℕ := rawP.getD i 0 &&& mz 0

def tableFirstValue (d : Bool) (i j : ℕ) : ℕ := op d (rawGateInput i) (rawGateInput j)

def tableRequired (w : ℕ) (req : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  req.map (fun e => (if e.1 = 8 then w else rawGateInput e.1,e.2))

def validFirstEntry (r : RawCutEntry) : Bool :=
  let (d,i,j,z,g,req) := r
  let w := tableFirstValue d i j
  decide ((z,g) ∈ G1) && pinAfterGate w z g (tableRequired w req)

def rawCuts : List RawCutEntry := [
  (false, 0, 1, 2, 13, [(1, 295), (8, 0)]),
  (false, 0, 2, 4, 13, [(2, 310), (8, 0)]),
  (false, 0, 3, 8, 12, [(3, 376), (8, 0)]),
  (false, 0, 4, 1, 12, [(0, 259), (8, 0)]),
  (false, 0, 5, 1, 12, [(0, 259), (8, 0)]),
  (false, 0, 6, 64, 12, [(6, 418), (8, 0)]),
  (false, 0, 7, 128, 12, [(7, 504), (8, 0)]),
  (false, 1, 2, 4, 13, [(2, 310), (8, 0)]),
  (true, 1, 2, 4, 13, [(2, 433)]),
  (false, 1, 3, 2, 13, [(1, 295), (8, 0)]),
  (true, 1, 3, 2, 13, [(1, 328)]),
  (false, 1, 4, 2, 13, [(1, 353), (8, 0)]),
  (true, 1, 4, 2, 13, [(1, 295)]),
  (false, 1, 5, 2, 13, [(1, 295), (8, 0)]),
  (true, 1, 5, 2, 13, [(1, 353)]),
  (false, 1, 6, 2, 13, [(1, 295), (8, 0)]),
  (true, 1, 6, 2, 13, [(1, 477)]),
  (false, 1, 7, 2, 13, [(1, 295), (8, 0)]),
  (true, 1, 7, 2, 13, [(1, 563)]),
  (false, 2, 3, 4, 13, [(2, 310), (8, 0)]),
  (true, 2, 3, 4, 13, [(2, 331)]),
  (false, 2, 4, 4, 13, [(2, 424), (8, 0)]),
  (true, 2, 4, 4, 13, [(2, 310)]),
  (false, 2, 5, 4, 13, [(2, 310), (8, 0)]),
  (true, 2, 5, 4, 13, [(2, 396)]),
  (false, 2, 6, 4, 13, [(2, 310), (8, 0)]),
  (true, 2, 6, 4, 13, [(2, 424)]),
  (false, 2, 7, 4, 13, [(2, 310), (8, 0)]),
  (true, 2, 7, 4, 13, [(2, 512)]),
  (false, 3, 4, 8, 12, [(3, 257), (8, 0)]),
  (false, 3, 5, 8, 12, [(3, 257), (8, 0)]),
  (false, 3, 6, 64, 12, [(6, 402), (8, 0)]),
  (false, 3, 7, 128, 12, [(7, 488), (8, 0)]),
  (false, 4, 6, 64, 12, [(6, 402), (8, 0)]),
  (false, 4, 7, 128, 12, [(7, 488), (8, 0)]),
  (false, 5, 6, 64, 12, [(6, 402), (8, 0)]),
  (false, 5, 7, 128, 12, [(7, 488), (8, 0)]),
  (false, 6, 7, 128, 12, [(7, 488), (8, 0)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawCutsChecked : rawCuts.all validFirstEntry = true := by decide +kernel

theorem ruledOutFirst {d : Bool} {i j z g : ℕ} {req : List (ℕ × ℕ)}
    (recorded : (d,i,j,z,g,req) ∈ rawCuts)
    {S U : Finset ℕ} (initial : (S : Set ℕ) ⊆ WZ [] 0) (floor : Imp [] 0 15)
    (first : Bi Z0 d (rawGateInput i) (rawGateInput j) S U)
    (tail : Live Z0 (mz 0) (tz 0) 14 1 U) : False := by
  have chk := List.all_eq_true.mp rawCutsChecked _ recorded
  simp only [validFirstEntry,Bool.and_eq_true,decide_eq_true_eq] at chk
  exact excludeFirstGate chk.2 (G1ok _ chk.1) initial floor first tail

def forbiddenRawGate (d : Bool) (a b : ℕ) : Prop :=
  ∃ i j z g req, (d,i,j,z,g,req) ∈ rawCuts ∧
    ((a=rawGateInput i ∧ b=rawGateInput j) ∨ (b=rawGateInput i ∧ a=rawGateInput j))

lemma rawCutIndices : rawCuts.all (fun r => decide (r.2.1 < rawP.length ∧ r.2.2.1 < rawP.length)) = true := by
  decide +kernel

lemma rawGateInput_mem {i : ℕ} (h : i < rawP.length) : rawGateInput i ∈ WZ [] 0 := by
  refine ⟨rawP.getD i 0,?_,rfl⟩
  have hh : rawP.getD i 0 = rawP[i] := by simp [List.getD_eq_getElem?_getD,h]
  simp only [rawL,List.map_nil,List.append_nil,hh]
  exact List.getElem_mem h

lemma permittedLayer {S : Finset ℕ} (initial : (S : Set ℕ) ⊆ WZ [] 0)
    (floor : Imp [] 0 15) (live : Live Z0 (mz 0) (tz 0) 15 1 S) :
    Chain (fun d a b => ¬ forbiddenRawGate d a b) (mz 0) (tz 0) 15 1 S := by
  have ends : ∀ d a b, forbiddenRawGate d a b → a ∈ WZ [] 0 ∧ b ∈ WZ [] 0 := by
    rintro d a b ⟨i,j,z,g,req,mem,ord⟩
    have bounds := List.all_eq_true.mp rawCutIndices _ mem
    change decide (i < rawP.length ∧ j < rawP.length) = true at bounds
    obtain ⟨hi,hj⟩ := of_decide_eq_true bounds
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨rawGateInput_mem hi,rawGateInput_mem hj⟩
    · exact ⟨rawGateInput_mem hj,rawGateInput_mem hi⟩
  have low : ∀ q < 15, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0 ∪ (S : Set ℕ))) := by
    intro q h v
    exact floor q h (v.mono le_rfl (C_mono (Set.union_subset (fun _ x => x) initial)))
  rcases filteredFront (P:=fun _ _ _ => True) ends (fun _ _ _ _ allow => allow)
    (live.intoChain (fun _ _ _ _ => True.intro)) low with result | ⟨k,d,a,b,U,eq,bad,_,first,tail⟩
  · exact result
  · have hk : k = 14 := by omega
    subst k
    have hl := tail.intoLive (R:=Z0) (fun d a b _ _ => al0 d a b)
    obtain ⟨i,j,z,g,req,mem,ord⟩ := bad
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (ruledOutFirst mem initial floor first hl)
    · exact False.elim (ruledOutFirst mem initial floor first.symm hl)

def limitedBy (P : Bool → ℕ → ℕ → Prop) (R : ℕ → ℕ) (key : ℕ → ℕ → ℕ)
    (lo : ℕ) (d : Bool) (a b : ℕ) : Prop := P d a b ∧ RawLimit R key lo d a b

lemma constrainedRankedFront {P : Bool → ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ} {R : ℕ → ℕ} {key : ℕ → ℕ → ℕ} {lo cap : ℕ}
    (keyBound : ∀ a b, key a b < cap)
    (mixed : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b)
    (bound : lo ≤ cap) (hl : Chain (limitedBy P R key lo) m T k t S)
    (hm : ∀ j < k, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lo ≤ key a b ∧
      P d a b ∧ Bi Z0 d a b S S1 ∧ Chain (limitedBy P R key (key a b)) m T k0 t S1 := by
  classical
  let valid := (Finset.range (cap + 1)).filter (fun i => Chain (limitedBy P R key i) m T k t S)
  have hmlo : lo ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩
  let r := valid.max' ⟨lo, hmlo⟩
  have hrm : r ∈ valid := Finset.max'_mem _ _
  have hlo : lo ≤ r := Finset.le_max' _ _ hmlo
  obtain ⟨hrb, hr⟩ := Finset.mem_filter.mp hrm
  have hrcap : r ≤ cap := by have := Finset.mem_range.mp hrb; omega
  by_cases htop : r = cap
  · apply Or.inl
    apply hr.intoLive
    intro d a b _ hp
    apply mixed
    by_contra h
    push Not at h
    have hle := hp.2 h.1 h.2
    have hlt := keyBound a b
    omega
  · have hnext : ¬ Chain (limitedBy P R key (r+1)) m T k t S := by
      intro h
      have hh : r+1 ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have hn : r+1 ≤ r := Finset.le_max' _ _ hh
      omega
    have hsplit := filteredFront (Q := {w | R w ≠ 0})
      (P := limitedBy P R key r) (R := limitedBy P R key (r+1))
      (D := fun _ a b => R a ≠ 0 ∧ R b ≠ 0 ∧ key a b = r)
      (fun _ _ _ h => ⟨h.1,h.2.1⟩) (by
        intro d a b hp hn
        refine ⟨hp.1,?_⟩
        intro ha hb
        have he : key a b ≠ r := fun e => hn ⟨ha,hb,e⟩
        have hge := hp.2 ha hb
        omega) hr hm
    rcases hsplit with h | ⟨j,d,a,b,U,he,⟨ha,hb,hkey⟩,hp,hbi,hrest⟩
    · exact False.elim (hnext h)
    · exact Or.inr ⟨j,d,a,b,U,he,ha,hb,hkey.symm ▸ hlo,hp.1,hbi,hkey.symm ▸ hrest⟩

namespace TailCounter

open BinarySearch

def tailOrder : ℕ := (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord (Nat.shiftLeft (appendWord 0x55b9ba8b4001d8 0xd24930000c5a06f) 16) 0xb1c5b000000183) 24) 0x120000000011) 40)
def pairedRank (_ a b : ℕ) : ℕ := (tailOrder >>> (5*gateRank a b)) % 32

def keepOr (h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a c : X) : Bool :=
  h a.w c.w (a.u &&& c.q) (c.u &&& a.q) (a.s ||| c.s) (a.w.a &&& c.w.a) (a.w.b ||| c.w.b)
def orNode (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (keepOr (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (keepOr (f1 h)) xs) (go (keepOr (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)

noncomputable def rankedPair (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) (a c : X) : Bool :=
  if lo ≤ (pairedRank m) a.s c.s ∧ (H = 0 ∨ hb H (pairedRank m a.s c.s) = true ∧ okPair m a.s c.s = true) then
    let i := gateRank a.s c.s
    if i=44 then node (F ((pairedRank m) a.s c.s)) d l m g e n z v (fun h _ => h a c)
    else if (8735040478724030720 : ℕ).testBit i then orNode (F ((pairedRank m) a.s c.s)) d l m g e n z v (fun h _ => h a c)
    else false
  else false

noncomputable def rankedNode (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) : Bool :=
  pairs (rankedPair F d l m g e n z v lo H) (fs (mkX d l (wst d l v) v))

def orPairs : ℕ := 8735040478724030720

def listedGate (d : Bool) (i j : ℕ) (r : RawCutEntry) : Bool :=
  decide (r.1=d ∧ ((r.2.1=i ∧ r.2.2.1=j) ∨ (r.2.1=j ∧ r.2.2.1=i)))

set_option maxHeartbeats 2000000 in
lemma classified : ∀ i j : Fin 8, i ≠ j → ∀ d : Bool,
    let g := gateRank (rawGateInput i) (rawGateInput j)
    (g = 44 ∨ (d=true ∧ orPairs.testBit g = true)) ∨ rawCuts.any (listedGate d i j) = true := by
  decide +kernel

lemma rawIndexOf {a : ℕ} (h : rIdx (mz 0) a ≠ 0) : ∃ i : Fin 8, rawGateInput i = a := by
  obtain ⟨w,hw,eq⟩ := (rIdx_iff _ _).mp h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  refine ⟨⟨i.val,by simpa only [rawP_len] using i.isLt⟩,?_⟩
  change rawP.getD i.val 0 &&& mz 0 = a
  have read : rawP.getD i.val 0 = w := by
    simpa [List.getD_eq_getElem?_getD,i.isLt] using hi
  rw [read,eq]

lemma classifyRaw {d : Bool} {a b : ℕ} (ha : rIdx (mz 0) a ≠ 0) (hb : rIdx (mz 0) b ≠ 0)
    (diff : a ≠ b) (permitted : ¬ forbiddenRawGate d a b) :
    gateRank a b = 44 ∨ (d=true ∧ orPairs.testBit (gateRank a b) = true) := by
  obtain ⟨i,rfl⟩ := rawIndexOf ha
  obtain ⟨j,rfl⟩ := rawIndexOf hb
  have distinct : i ≠ j := fun h => diff (congrArg (fun v : Fin 8 => rawGateInput v) h)
  rcases classified i j distinct d with ok | absent
  · exact ok
  · obtain ⟨⟨d',i',j',z,g,req⟩,mem,record⟩ := List.any_eq_true.mp absent
    change decide (d'=d ∧ ((i'=i.val ∧ j'=j.val) ∨ (i'=j.val ∧ j'=i.val))) = true at record
    obtain ⟨rfl,arr⟩ := of_decide_eq_true record
    exfalso
    apply permitted
    refine ⟨i',j',z,g,req,mem,?_⟩
    rcases arr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

lemma keepOrFalse {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : keepOr h (mkx d l o a) (mkx d l o c) = false) :
    h a c (dfc d true l o a c) (dfc d true l o c a) (opW true a c).s (opW true a c).a (opW true a c).b = false := hp

lemma orNode_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    orNode f d l m g e n z v go = go (keepOr (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]
  unfold orNode modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

noncomputable def selectNode (index : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ)
    (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  if index=44 then node f d l m g e n z v go else orNode f d l m g e n z v go

lemma pairedRank_symm (m a b : ℕ) : pairedRank m a b = pairedRank m b a := by
  unfold pairedRank
  rw [gateRank_symm a b]

lemma pairedRank_lt (m a b : ℕ) : pairedRank m a b < 64 :=
  lt_trans (Nat.mod_lt _ (by decide : 0 < 32)) (by decide : 32 < 64)

lemma selectedOfPair {F : ℕ → ℕ → List W → Bool} {sign : Bool}
    {l m g e n z lo H : ℕ} {v : List W} {a b : X}
    (hle : lo ≤ pairedRank m a.s b.s)
    (side : H=0 ∨ hb H (pairedRank m a.s b.s) = true ∧ okPair m a.s b.s = true)
    (allowed : gateRank a.s b.s = 44 ∨ orPairs.testBit (gateRank a.s b.s) = true)
    (check : rankedPair F sign l m g e n z v lo H a b = false) :
    selectNode (gateRank a.s b.s) (F (pairedRank m a.s b.s)) sign l m g e n z v (fun h _ => h a b) = false := by
  unfold rankedPair at check
  rw [if_pos ⟨hle,side⟩] at check
  by_cases both : gateRank a.s b.s = 44
  · simpa only [selectNode,if_pos both] using check
  · have hor := allowed.resolve_left both
    change (8735040478724030720 : ℕ).testBit (gateRank a.s b.s) = true at hor
    simpa only [selectNode,if_neg both,hor,if_true] using check

lemma selectedNode_get {F : ℕ → ℕ → List W → Bool} {d : Bool}
    {l m g e n z : ℕ} {v : List W} {lo H : ℕ} (a c : W)
    (h : rankedNode F d l m g e n z v lo H = false)
    (ha : a ∈ v) (hc : c ∈ v) (hne : a.s ≠ c.s) (har : a.r ≠ 0) (hcr : c.r ≠ 0)
    (allowed : gateRank a.s c.s = 44 ∨ orPairs.testBit (gateRank a.s c.s) = true)
    (hle : lo ≤ (pairedRank m) a.s c.s) (side : H = 0 ∨ hb H (pairedRank m a.s c.s) = true ∧ okPair m a.s c.s = true) :
    ∃ go : (X → X → Bool) → List X → Bool,
      selectNode (gateRank a.s c.s) (F ((pairedRank m) a.s c.s)) d l m g e n z v go = false ∧
      ∀ f, go f (v.map (mkx d l (wst d l v))) = false →
        f (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
        f (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false := by
  let A := mkx d l (wst d l v) a
  let B := mkx d l (wst d l v) c
  have hA : A ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem ha) har
  have hB : B ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem hc) hcr
  have hne' : A ≠ B := fun h => hne (congrArg X.s h)
  rcases pairs_any h hA hB hne' with hab | hba
  · refine ⟨fun f _ => f A B, ?_, fun _ hp => Or.inl hp⟩
    exact selectedOfPair (a:=A) (b:=B) hle side allowed hab
  · refine ⟨fun f _ => f B A, ?_, fun _ hp => Or.inr hp⟩
    have hle' : lo ≤ pairedRank m c.s a.s := (pairedRank_symm m c.s a.s) ▸ hle
    have side' : H=0 ∨ hb H (pairedRank m c.s a.s) = true ∧ okPair m c.s a.s = true := by
      simpa only [pairedRank_symm m c.s a.s,okPair_symm m c.s a.s] using side
    have allow' : gateRank c.s a.s = 44 ∨ orPairs.testBit (gateRank c.s a.s) = true := by
      simpa only [gateRank_symm c.s a.s] using allowed
    have result := selectedOfPair (a:=B) (b:=A) hle' side' allow' hba
    change selectNode (gateRank c.s a.s) (F (pairedRank m c.s a.s)) d l m g e n z v (fun f _ => f B A) = false at result
    simpa only [gateRank_symm c.s a.s,pairedRank_symm m c.s a.s] using result

section
variable {P : List ℕ} {l m g T : ℕ} {R : ℕ → ℕ} (X : Ctx P l m g T)
include X
lemma orNode_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ}
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
    (hs : BinarySearch.StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R true x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : orNode f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ BinarySearch.StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op true x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [orNode_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := BinarySearch.gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (keepOrFalse h)
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := BinarySearch.gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (keepOrFalse h)
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩

lemma selected_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60061.X → L_meta_60061.X → Bool) → List L_meta_60061.X → Bool}
    (hs : BinarySearch.StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (allow : gateRank x y = 44 ∨ d'=true) (hp : selectNode (gateRank x y) f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ BinarySearch.StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  by_cases both : gateRank x y = 44
  · exact BinarySearch.node_bi X hs hm hk hd hn hSe hb hl hgo (by simpa only [selectNode,if_pos both] using hp)
  · obtain rfl := allow.resolve_left both
    exact orNode_bi X hs hm hk hd hn hSe hb hl hgo (by simpa only [selectNode,if_neg both] using hp)

end

def permittedLimit (R : ℕ → ℕ) (m lo : ℕ) : Bool → ℕ → ℕ → Prop :=
  limitedBy (fun d a b => ¬ forbiddenRawGate d a b) R (pairedRank m) lo

def RawClass (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → a ≠ b → ¬ forbiddenRawGate d a b →
  gateRank a b = 44 ∨ (d=true ∧ orPairs.testBit (gateRank a b) = true)

def ConstrainedFront (R : ℕ → ℕ) (m T k t lo : ℕ) (S : Finset ℕ) (side : ℕ → ℕ → Prop) : Prop :=
  Live R m T k t S ∨ ∃ k0 d a b U, k=k0+1 ∧ side a b ∧ R a ≠ 0 ∧ R b ≠ 0 ∧
    lo ≤ pairedRank m a b ∧ ¬ forbiddenRawGate d a b ∧ Bi Z0 d a b S U ∧
    Chain (permittedLimit R m (pairedRank m a b)) m T k0 t U

lemma permittedFront {R : ℕ → ℕ} (hR2 : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b)
    {m T k t lo : ℕ} {S : Finset ℕ} (hrank : lo ≤ 64)
    (chain : Chain (permittedLimit R m lo) m T k t S)
    (low : ∀ j < k, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    ConstrainedFront R m T k t lo S (fun _ _ => True) := by
  rcases constrainedRankedFront (P:=fun d a b => ¬ forbiddenRawGate d a b)
    (pairedRank_lt m) hR2 hrank chain low with found | ⟨j,d,a,b,U,eq,ra,rb,rank,good,first,tail⟩
  · exact Or.inl found
  · exact Or.inr ⟨j,d,a,b,U,eq,True.intro,ra,rb,rank,good,first,tail⟩

noncomputable def growClean (l m g K : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lo z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) true
        (rankedNode (ih (k-1) t) (pos t) l m g (k-t-y) v.length z v lo 0))) true (Nat.ble v.length 1)) fuel

open BinarySearch

noncomputable def inspectLayer (next : ℕ → ℕ → List W → Bool)
    (l m g K H ph k t lo z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k+1-t) v (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (rankedNode next (pos t) l m g (k-t-y) v.length z v lo H))) true (Nat.ble v.length 1)

def relativeMinimum (R : ℕ → ℕ) (m T k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < k, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))

lemma restrictedMin {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (low : relativeMinimum R m T k S) (live : Live Z0 m T k t S) : Min Z0 m T k t S :=
  ⟨live, fun q hq s => low q hq (s.mono le_rfl (C_mono Set.subset_union_right))⟩

lemma suffixMinimum {R : ℕ → ℕ} {m T k a b : ℕ} {S U : Finset ℕ} {d : Bool}
    (first : Bi Z0 d a b S U) (low : relativeMinimum R m T (k+1) S) :
    relativeMinimum R m T k U := by
  intro q hq rem
  refine low (q+1) (by omega) (.bi (d:=d) (a:=a) (b:=b)
    (Or.inl (Or.inr first.sub.1)) (Or.inl (Or.inr first.sub.2.1)) (al0 _ _ _) (rem.mono le_rfl ?_))
  rintro w ((start | after) | constant)
  · exact Or.inr (Or.inl (Or.inl start))
  · rcases Finset.mem_insert.mp (first.sub.2.2 after) with rfl | old
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr old))
  · exact Or.inr (Or.inr constant)

section
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X

lemma openedDecision {K H ph k t lo z k' : ℕ} {v : List W} {S : Finset ℕ}
    {next : ℕ → ℕ → List W → Bool} (state : BinarySearch.StOk P T l k t z v S)
    (min : Min Z0 m T k' t S) (hk : k' ≤ k)
    (found : inspectLayer next l m g K H ph k t lo z v = false) :
    ∃ y, 2 ≤ v.length ∧ (y=0 ∨ (y=1 ∧ v.length+t=k ∧ NK Z0 m T k' t S)) ∧
      rankedNode next (pos' t) l m g (k-t-y) v.length z v lo H = false ∧
      (ph=1 → BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y = false) := by
  unfold inspectLayer at found
  rw [bR,pos_eq] at found
  cases len : Nat.ble v.length 1 with
  | true => rw [len] at found; simp at found
  | false =>
    rw [len,Bool.cond_false] at found
    have enough : 2 ≤ v.length := by
      by_contra small
      rw [Nat.ble_eq_true_of_le (by omega)] at len
      simp at len
    obtain ⟨y,chosen,why⟩ := BinarySearch.tst_sound X state min hk
    have result := (chosen _).symm.trans found
    beta_reduce at result
    obtain ⟨ranked,fallback⟩ := or_false' X result
    refine ⟨y,enough,why,ranked,?_⟩
    rintro rfl
    simpa only [bR,Nat.beq_refl,Bool.cond_true] using fallback

def hbFlag (H rank : ℕ) : Prop := hb H rank = true

lemma advanceSelected {R : ℕ → ℕ} (classes : RawClass R) {H k t lo z y k0 a b : ℕ}
    {v : List W} {S U : Finset ℕ} {d : Bool} {next : ℕ → ℕ → List W → Bool}
    (state : BinarySearch.StOk P T l k t z v S) (coding : ∀ w ∈ v, w.r = R w.s)
    (hk : k0+1 ≤ k) (first : Bi Z0 d a b S U) (tail : Live Z0 m T k0 t U)
    (low : relativeMinimum R m T (k0+1) S)
    (ha : R a ≠ 0) (hb : R b ≠ 0) (order : lo ≤ pairedRank m a b)
    (permitted : ¬ forbiddenRawGate d a b)
    (selected : H=0 ∨ hbFlag H (pairedRank m a b))
    (why : y=0 ∨ (y=1 ∧ v.length+t=k ∧ NK Z0 m T (k0+1) t S))
    (ranked : rankedNode next (pos' t) l m g (k-t-y) v.length z v lo H = false) :
    ∃ z' r, next (pairedRank m a b) z' r = false ∧
      BinarySearch.StOk P T l (k-1) t z' r U ∧ (∀ w ∈ r, w.r = R w.s) := by
  have parentLive := first.live tail
  have minimal := restrictedMin low parentLive
  have card := state.rep.card
  obtain ⟨k1,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  obtain ⟨wa,hwa,rfl⟩ := state.rep.mem.1 first.sub.1
  obtain ⟨wb,hwb,rfl⟩ := state.rep.mem.1 first.sub.2.1
  have allows := classes d wa.s wb.s ha hb first.1 permitted
  have sem : H=0 ∨ PEqualNP.Outside.L_meta_60061.hb H (pairedRank m wa.s wb.s) = true ∧ okPair m wa.s wb.s=true :=
    selected.imp id (fun bits => ⟨bits,rfl⟩)
  obtain ⟨go,ng,coverage⟩ := selectedNode_get wa wb ranked hwa hwb first.1
    (by rw [coding wa hwa];exact ha) (by rw [coding wb hwb];exact hb) (allows.imp id And.right) order sem
  obtain ⟨z',r,nextOff,st,member⟩ := selected_bi X state minimal (by omega) rfl rfl
    (NK.sizeB card minimal hk first tail why) first tail (fun h xs hp a c ha hc hax hcy same => by
      subst same
      rw [state.rep.inj ha hwa hax,state.rep.inj hc hwb hcy]
      exact coverage h hp) (allows.imp id And.left) ng
  have fresh : R (op d wa.s wb.s) = 0 := by
    by_contra nz
    apply low k0 (by omega)
    apply tail.sol.mono le_rfl
    intro w hw
    rcases Finset.mem_insert.mp (first.sub.2.2 hw) with rfl | was
    · exact Or.inl (Or.inl nz)
    · exact Or.inl (Or.inr was)
  refine ⟨z',r,nextOff,st,?_⟩
  intro w hw
  rcases member w hw with ⟨e1,e2⟩ | old
  · rw [e1,e2,fresh]
  · exact coding w old

end

open BinarySearch

lemma pickedPhase {M : List (ℕ × ℕ)} (cover : mFull M = true) :
    ∃ p ∈ M, p.2 = 1 := by
  simp only [mFull,Bool.and_eq_true,List.any_eq_true,Nat.beq_eq] at cover
  exact cover.2

lemma pickedRank {M : List (ℕ × ℕ)} (cover : mFull M = true) (rank : ℕ) :
    ∃ p ∈ M, hb p.1 rank = true := by
  simp only [mFull,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at cover
  obtain ⟨p,hp,bit⟩ := cover.1 (rank % MM) (Nat.mod_lt _ (by decide))
  exact ⟨p,hp,(hb_mod _ _).trans bit⟩

section
variable {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X

lemma noRawAction {next : ℕ → ℕ → List W → Bool} {K H ph k t lo z j : ℕ}
    {v : List W} {S : Finset ℕ} (hR : RR R)
    (state : BinarySearch.StOk P T l k t z v S) (coding : ∀ w ∈ v, w.r = R w.s)
    (hk : j ≤ k) (low : relativeMinimum R m T j S) (unrestricted : Live Z0 m T j t S)
    (onlyMixed : Live R m T j t S) (phase : ph=1)
    (checked : inspectLayer next l m g K H ph k t lo z v = false) : False := by
  have minimal := restrictedMin low unrestricted
  obtain ⟨y,enough,why,_,fallback⟩ := openedDecision X state minimal hk checked
  exact BinarySearch.mv_sound X hR (BinarySearch.look_sound X hR K) state
    (fun w hw => Or.inr (coding w hw)) enough (fallback phase) j hk
    ⟨onlyMixed,minimal.2⟩ (why.imp id fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3.toR⟩)

end

open BinarySearch

section
variable {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X

theorem growReduced_sound (classes : RawClass R) (hR : RR R)
    (hR2 : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b) {K : ℕ} :
    ∀ fuel k t lo z (v : List W) (S : Finset ℕ),
      growClean l m g K fuel k t lo z v = false → BinarySearch.StOk P T l k t z v S →
      (∀ w ∈ v, w.r=R w.s) → ∀ j ≤ k, lo ≤ 64 →
      Chain (permittedLimit R m lo) m T j t S → relativeMinimum R m T j S → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lo z v S off; simp [growClean] at off
  | succ fuel ih =>
    intro k t lo z v S off state cod j hk lim chain low
    have chk : inspectLayer (growClean l m g K fuel (k-1) t) l m g K 0 1 k t lo z v = false := off
    have live := chain.intoLive (R:=Z0) (fun d a b _ _ => al0 d a b)
    rcases permittedFront hR2 lim chain low with closed | ⟨j0,d,a,b,U,eq,_,ra,rb,order,allowed,first,rest⟩
    · exact noRawAction X hR state cod hk low live closed rfl chk
    · subst j
      obtain ⟨y,_,why,ranked,_⟩ := openedDecision X state (restrictedMin low live) hk chk
      obtain ⟨z',r,tailOff,st,coding⟩ := advanceSelected X classes state cod hk first
        (rest.intoLive (R:=Z0) (fun d a b _ _ => al0 d a b)) low ra rb order allowed (Or.inl rfl) why ranked
      exact ih (k-1) t (pairedRank m a b) z' r U tailOff st coding j0 (by omega)
        (Nat.le_of_lt (pairedRank_lt m _ _)) rest (suffixMinimum first low)
end

open BinarySearch

abbrev Masks := List (ℕ × ℕ)

def schedules (branch : Masks → Masks) : ℕ → Masks → List Masks
  | 0, _ => [[]]
  | fuel+1, history =>
    let options := branch history
    if options = [] then [[]]
    else options.flatMap (fun p => (schedules branch fuel (p::history)).map (List.cons p))

lemma extendSchedule {branch : Masks → Masks} {fuel : ℕ} {hist tail : Masks} {p : ℕ × ℕ}
    (mem : p ∈ branch hist) (inside : tail ∈ schedules branch fuel (p::hist)) :
    p::tail ∈ schedules branch (fuel+1) hist := by
  have ne : branch hist ≠ [] := by intro e;rw [e] at mem;simp at mem
  simp only [schedules,if_neg ne,List.mem_flatMap,List.mem_map]
  exact ⟨p,mem,tail,inside,rfl⟩

lemma scheduleExists (branch : Masks → Masks) (covers : ∀ h, branch h=[] ∨ mFull (branch h)=true) :
    ∀ fuel hist, ∃ tail ∈ schedules branch fuel hist, True := by
  intro fuel
  induction fuel with
  | zero => intro hist;exact ⟨[],by simp [schedules],True.intro⟩
  | succ fuel ih =>
    intro hist
    rcases covers hist with empty | full
    · exact ⟨[],by simp [schedules,empty],True.intro⟩
    · obtain ⟨p,mem,_⟩ := pickedPhase full
      obtain ⟨suffix,inside,_⟩ := ih (p::hist)
      exact ⟨p::suffix,extendSchedule mem inside,True.intro⟩

noncomputable def runPath (l m g K : ℕ) : Masks → ℕ → ℕ → ℕ → ℕ → List W → Bool
  | [], k,t,lo,z,v => growClean l m g K K k t lo z v
  | p::rest, k,t,lo,z,v =>
    inspectLayer (fun r z' v' => runPath l m g K rest (k-1) t r z' v')
      l m g K p.1 p.2 k t lo z v

section
variable {R : ℕ → ℕ} {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X

lemma witnessPath {K : ℕ} (classes : RawClass R) (hR : RR R)
    (hR2 : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b)
    (branch : Masks → Masks) (covers : ∀ h, branch h=[] ∨ mFull (branch h)=true) :
    ∀ fuel hist k0 t lo (S : Finset ℕ), lo ≤ 64 → Chain (permittedLimit R m lo) m T k0 t S →
      relativeMinimum R m T k0 S →
      ∃ path ∈ schedules branch fuel hist, ∀ k z (v : List W), k0 ≤ k →
        BinarySearch.StOk P T l k t z v S → (∀ w ∈ v,w.r=R w.s) →
        runPath l m g K path k t lo z v = false → False := by
  have stop {k0 t lo : ℕ} {S : Finset ℕ} (lim : lo≤64)
      (chain : Chain (permittedLimit R m lo) m T k0 t S) (low : relativeMinimum R m T k0 S) :
      ∀ k z (v : List W), k0 ≤ k → BinarySearch.StOk P T l k t z v S → (∀ w ∈ v,w.r=R w.s) →
        runPath l m g K [] k t lo z v = false → False := by
    intro k z v hk state cod checked
    exact growReduced_sound X classes hR hR2 (K:=K) K k t lo z v S checked state cod k0 hk lim chain low
  intro fuel
  induction fuel with
  | zero =>
    intro hist k0 t lo S lim chain low
    exact ⟨[],by simp [schedules],stop lim chain low⟩
  | succ fuel ih =>
    intro hist k0 t lo S lim chain low
    rcases covers hist with empty | full
    · exact ⟨[],by simp [schedules,empty],stop lim chain low⟩
    have live := chain.intoLive (R:=Z0) (fun d a b _ _ => al0 d a b)
    rcases permittedFront hR2 lim chain low with closed | ⟨j,d,a,b,U,eq,_,ra,rb,order,permitted,first,rest⟩
    · obtain ⟨p,mem,ph⟩ := pickedPhase full
      obtain ⟨suffix,inside,_⟩ := scheduleExists branch covers fuel (p::hist)
      refine ⟨p::suffix,extendSchedule mem inside,?_⟩
      intro k z v hk state coding checked
      exact noRawAction X hR state coding hk low live closed ph
        (next:=fun r z' v' => runPath l m g K suffix (k-1) t r z' v') checked
    · subst k0
      obtain ⟨p,mem,bit⟩ := pickedRank full (pairedRank m a b)
      obtain ⟨suffix,inside,deny⟩ := ih (p::hist) j t (pairedRank m a b) U
        (Nat.le_of_lt (pairedRank_lt m _ _)) rest (suffixMinimum first low)
      refine ⟨p::suffix,extendSchedule mem inside,?_⟩
      intro k z v hk state coding checked
      have chk : inspectLayer (fun r z' v' => runPath l m g K suffix (k-1) t r z' v')
          l m g K p.1 p.2 k t lo z v = false := checked
      obtain ⟨y,_,why,ranked,_⟩ := openedDecision X state (restrictedMin low live) hk chk
      obtain ⟨z',r,off,st,cod⟩ := advanceSelected X classes state coding hk first
        (rest.intoLive (R:=Z0) (fun d a b _ _ => al0 d a b)) low ra rb order permitted (Or.inr bit) why ranked
      exact deny (k-1) z' r (by omega) st cod off

end

open BinarySearch
noncomputable def startPath (path : Masks) (l m g B K t p : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => runPath l m g K path K t 0 z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

noncomputable def evaluatePath (path : Masks) (E Q : List (ℕ × ℕ)) (Z K t : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startPath path l m g B K t p r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
noncomputable def checkedPath (path : Masks) : Bool := !evaluatePath path [] earlyQ 0 15 1

lemma rejectPathCertificate {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (classes : RawClass (rIdx (mz Z)))
    (chain : Chain (permittedLimit (rIdx (mz Z)) (mz Z) 0) (mz Z) (tz Z) k t S)
    (fuel : ℕ) (branch : Masks → Masks) (covers : ∀ h, branch h=[] ∨ mFull (branch h)=true)
    (checks : ∀ path ∈ schedules branch fuel [], evaluatePath path [] Q Z (L-1) t = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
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
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw)
    rfl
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
  have hcl : BinarySearch.Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := BinarySearch.cnt_le X hrep hwok hcl hm (by omega)
  have hst : BinarySearch.StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have lowAll : relativeMinimum (rIdx (mz Z)) (mz Z) (tz Z) k S := by
    intro q hq hs
    rw [rIdx_WZ] at hs
    refine lower q hq (hs.mono le_rfl ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inl (hSW hx)
    · exact Or.inr hx
  obtain ⟨path,member,deny⟩ := witnessPath (K:=L-1) X classes (rIdx_R (mz Z)) (fun _ _ _ h => h)
    branch covers fuel [] k t 0 S (by decide) chain lowAll
  have hc := checks path member
  simp only [evaluatePath,frc_eq,st_eq] at hc
  have raw := anySub_false (by simp) hc v hsub hcov
  simp only [startPath,bR,hhas,hble,Bool.cond_true] at raw
  refine deny (L-1) _ v (by omega) hst hcod ?_
  exact BinarySearch.child_sound X
    (f:=fun z r => runPath (lz Z) (mz Z) _ (L-1) path (L-1) t 0 z r)
    (fun h => rfl) hst hm (by omega) raw

end TailCounter

def finalCover : List (ℕ × ℕ) := [(2048,0), (4096,0), (8192,0), (16384,0), (32768,0), (65536,0), (0x20000,0), (0x40000,0), (0x80000,0), (0x100000,0), (0x200000,0), (0x400000,0), (0x800000,0), (0x1000000,0), (0x2000000,0), (0x4000000,0), (0x8000000,0), (2047,0), ((Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 63 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 28),1)]

set_option maxHeartbeats 1000000 in
lemma coversEveryFirstGate : mFull finalCover = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradesUsedByRoot : ∀ e ∈ earlyQ, HasGrade 1 e := by
  have included : earlyQ.all (fun e => decide (e ∈ rootGAct)) = true := by decide +kernel
  intro e he
  exact rootGActok _ (of_decide_eq_true (List.all_eq_true.mp included _ he))

open TailCounter

def coverAfterRank (threshold : ℕ) : Masks :=
  let active := ((List.range 28).filter (fun i => decide (11 ≤ i ∧ threshold ≤ i))).map (fun i => (2^i,0))
  active ++ [(FF ^^^ active.foldl (fun mask e => mask ||| e.1) 0,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allRankCovers : ∀ j : Fin 29, mFull (coverAfterRank j.val) = true := by decide +kernel

def coverAfter : Masks → Masks
  | [] => finalCover
  | p::_ => coverAfterRank (min 28 p.1.log2)

lemma coverAfter_ok (h : Masks) : mFull (coverAfter h) = true := by
  cases h with
  | nil => exact coversEveryFirstGate
  | cons p _ =>
    have small : min 28 p.1.log2 < 29 := lt_of_le_of_lt (min_le_left _ _) (by decide)
    exact allRankCovers ⟨_,small⟩

def selectPaths (refinements : List Masks) (history : Masks) : Masks :=
  if history ∈ refinements then coverAfter history else []

lemma selectPaths_ok (refinements : List Masks) (h : Masks) :
    selectPaths refinements h = [] ∨ mFull (selectPaths refinements h) = true := by
  by_cases refineHere : h ∈ refinements
  · right;simpa [selectPaths,refineHere] using coverAfter_ok h
  · left;simp [selectPaths,refineHere]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludeWithPaths (fuel : ℕ) (refinements : List Masks)
    (checked : ∀ p ∈ schedules (selectPaths refinements) fuel [], checkedPath p = true)
    (floor : Imp [] 0 15) (S : Finset ℕ) (start : (S : Set ℕ) ⊆ WZ [] 0)
    (live : Live Z0 (mz 0) (tz 0) 15 1 S) : False := by
  have chain : Chain (permittedLimit (rIdx (mz 0)) (mz 0) 0) (mz 0) (tz 0) 15 1 S :=
    (permittedLayer start floor live).rebind (fun _ _ _ _ allow => ⟨allow,fun _ _ => Nat.zero_le _⟩)
  refine rejectPathCertificate (Q:=earlyQ) (L:=16) (by decide +kernel)
    (by decide) (by decide) gradesUsedByRoot start live floor
    (fun _ _ _ ha hb hne allowed => classifyRaw ha hb hne allowed)
    chain fuel (selectPaths refinements) (selectPaths_ok refinements) ?_
  intro path mem
  simpa only [checkedPath,Bool.not_eq_true'] using checked path mem

open TailCounter

def maskForCode (history : Masks) (code : ℕ) : ℕ × ℕ :=
  if code < 28 then (2^code,0)
  else if history = [] then
    if code = 28 then (2047,0) else (FF ^^^ ((2^28)-1),1)
  else (coverAfter history).getLastD (0,1)

def decodeMaskCodes : Masks → List ℕ → Masks
  | _, [] => []
  | history, code::tail =>
    let p := maskForCode history code
    p :: decodeMaskCodes (p::history) tail

def decodedPath (codes : List ℕ) : Masks := decodeMaskCodes [] codes

abbrev VerifiedCodes (codes : List (List ℕ)) : Prop :=
  ∀ c ∈ codes, checkedPath (decodedPath c) = true

def branchHistories (codes : List (List ℕ)) : List Masks :=
  codes.map (fun c => (decodedPath c).reverse)

lemma verifyNext {p : List ℕ} {ps : List (List ℕ)} (current : checkedPath (decodedPath p) = true)
    (tail : ∀ q ∈ ps, checkedPath (decodedPath q) = true) :
    ∀ q ∈ p::ps, checkedPath (decodedPath q) = true :=
  List.forall_mem_cons.mpr ⟨current,tail⟩

lemma verifyBoth {as bs : List (List ℕ)}
    (a : ∀ p ∈ as, checkedPath (decodedPath p) = true)
    (b : ∀ p ∈ bs, checkedPath (decodedPath p) = true) :
    ∀ p ∈ as ++ bs, checkedPath (decodedPath p) = true := by
  intro p h
  exact (List.mem_append.mp h).elim (a p) (b p)

lemma useDecoded {codes : List (List ℕ)} (proofs : ∀ c ∈ codes, checkedPath (decodedPath c) = true) :
    ∀ p ∈ codes.map decodedPath, checkedPath p = true := by
  rintro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact proofs c hc

open TailCounter

def refiningCodes : List (List ℕ) := [[], [12], [16], [17], [18], [18,19], [18,20], [18,21], [19], [20], [21], [21,22], [21,24], [22], [24], [25]]

def plannedPaths : List Masks := schedules (selectPaths (branchHistories refiningCodes)) 3 []

def batch0 : List (List ℕ) := [[11], [12,12], [12,13], [12,14], [12,15], [12,16], [12,17]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch0_ok : VerifiedCodes batch0 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch1 : List (List ℕ) := [[12,18], [12,19], [12,20], [12,21], [12,22], [12,23], [12,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch1_ok : VerifiedCodes batch1 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch2 : List (List ℕ) := [[12,25], [12,26], [12,27], [12,28], [13], [14], [15]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch2_ok : VerifiedCodes batch2 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch3 : List (List ℕ) := [[16,16], [16,17], [16,18], [16,19], [16,20], [16,21], [16,22]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch3_ok : VerifiedCodes batch3 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch4 : List (List ℕ) := [[16,23], [16,24], [16,25], [16,26], [16,27], [16,28], [17,17]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch4_ok : VerifiedCodes batch4 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch5 : List (List ℕ) := [[17,18], [17,19], [17,20], [17,21], [17,22], [17,23], [17,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch5_ok : VerifiedCodes batch5 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch6 : List (List ℕ) := [[17,25], [17,26], [17,27], [17,28], [18,18], [18,19,19], [18,19,20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch6_ok : VerifiedCodes batch6 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch7 : List (List ℕ) := [[18,19,21], [18,19,22], [18,19,23], [18,19,24], [18,19,25], [18,19,26], [18,19,27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch7_ok : VerifiedCodes batch7 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch8 : List (List ℕ) := [[18,19,28], [18,20,20], [18,20,21], [18,20,22], [18,20,23], [18,20,24], [18,20,25]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch8_ok : VerifiedCodes batch8 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch9 : List (List ℕ) := [[18,20,26], [18,20,27], [18,20,28], [18,21,21], [18,21,22], [18,21,23], [18,21,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch9_ok : VerifiedCodes batch9 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch10 : List (List ℕ) := [[18,21,25], [18,21,26], [18,21,27], [18,21,28], [18,22], [18,23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch10_ok : VerifiedCodes batch10 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))))

def batch11 : List (List ℕ) := [[18,24], [18,25], [18,26], [18,27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch11_ok : VerifiedCodes batch11 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))

def batch12 : List (List ℕ) := [[18,28], [19,19], [19,20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch12_ok : VerifiedCodes batch12 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))

def batch13 : List (List ℕ) := [[19,21], [19,22], [19,23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch13_ok : VerifiedCodes batch13 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))

def batch14 : List (List ℕ) := [[19,24], [19,25], [19,26], [19,27], [19,28], [20,20]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch14_ok : VerifiedCodes batch14 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))))

def batch15 : List (List ℕ) := [[20,21], [20,22], [20,23]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch15_ok : VerifiedCodes batch15 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))

def batch16 : List (List ℕ) := [[20,24], [20,25], [20,26], [20,27], [20,28], [21,21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch16_ok : VerifiedCodes batch16 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))))

def batch17 : List (List ℕ) := [[21,22,22], [21,22,23], [21,22,24], [21,22,25], [21,22,26], [21,22,27], [21,22,28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch17_ok : VerifiedCodes batch17 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))))

def batch18 : List (List ℕ) := [[21,23], [21,24,24], [21,24,25], [21,24,26], [21,24,27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch18_ok : VerifiedCodes batch18 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))

def batch19 : List (List ℕ) := [[21,24,28], [21,25], [21,26], [21,27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch19_ok : VerifiedCodes batch19 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))

def batch20 : List (List ℕ) := [[21,28], [22,22], [22,23], [22,24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch20_ok : VerifiedCodes batch20 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))

def batch21 : List (List ℕ) := [[22,25], [22,26], [22,27], [22,28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch21_ok : VerifiedCodes batch21 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))

def batch22 : List (List ℕ) := [[23], [24,24], [24,25], [24,26], [24,27]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch22_ok : VerifiedCodes batch22 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))

def batch23 : List (List ℕ) := [[24,28], [25,25], [25,26], [25,27], [25,28]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch23_ok : VerifiedCodes batch23 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp)))))

def batch24 : List (List ℕ) := [[26], [27], [28], [29]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma batch24_ok : VerifiedCodes batch24 :=
  verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (verifyNext (by decide +kernel) (by simp))))

def checkedCodes : List (List ℕ) := batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ (batch13 ++ (batch14 ++ (batch15 ++ (batch16 ++ (batch17 ++ (batch18 ++ (batch19 ++ (batch20 ++ (batch21 ++ (batch22 ++ (batch23 ++ (batch24 ++ ([])))))))))))))))))))))))))

set_option maxRecDepth 100000 in
lemma checkedCodes_ok : ∀ c ∈ checkedCodes, checkedPath (decodedPath c) = true :=
  verifyBoth batch0_ok (verifyBoth batch1_ok (verifyBoth batch2_ok (verifyBoth batch3_ok (verifyBoth batch4_ok (verifyBoth batch5_ok (verifyBoth batch6_ok (verifyBoth batch7_ok (verifyBoth batch8_ok (verifyBoth batch9_ok (verifyBoth batch10_ok (verifyBoth batch11_ok (verifyBoth batch12_ok (verifyBoth batch13_ok (verifyBoth batch14_ok (verifyBoth batch15_ok (verifyBoth batch16_ok (verifyBoth batch17_ok (verifyBoth batch18_ok (verifyBoth batch19_ok (verifyBoth batch20_ok (verifyBoth batch21_ok (verifyBoth batch22_ok (verifyBoth batch23_ok (verifyBoth batch24_ok (by simp)))))))))))))))))))))))))

def remainingPaths : List Masks := plannedPaths.filter (fun p => decide (p ∉ checkedCodes.map decodedPath))

lemma finishPaths (todo : ∀ p ∈ remainingPaths, checkedPath p = true) :
    ∀ p ∈ plannedPaths, checkedPath p = true := by
  intro p member
  by_cases done : p ∈ checkedCodes.map decodedPath
  · exact useDecoded checkedCodes_ok p done
  · exact todo p (List.mem_filter.mpr ⟨member,decide_eq_true done⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allScheduledProofs : ∀ p ∈ plannedPaths, checkedPath p = true := by
  apply finishPaths
  have finished : remainingPaths = [] := by decide +kernel
  simp [finished]

end PEqualNP.Outside.L_meta_60061

open PEqualNP.Outside.L_meta_60061 in
theorem PEqualNP.Outside.L_meta_60061 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg one hf
  by_cases size : 16 ≤ gates.length
  · exact ⟨CC, 23, by simp [CC], size, fun x => (CC_f x).trans (dec_f x).symm⟩
  · have hD : PEqualNP.MetaComplexity.FanInTwo ⟨gates, o⟩ := by
      intro g h
      refine ⟨?_, (hg g h).2⟩
      rcases (hg g h).1 with e | e | e <;> simp [e]
    obtain ⟨q, u, hq, hu, st⟩ := stepsBridge ⟨gates, o⟩ hD (fun x => (hf x).trans (dec_f x))
    change q ≤ gates.length at hq
    change u ≤ countNot gates at hu
    obtain ⟨gs, out, hm, hlen, eval⟩ := compareViaMinimum (by omega) hq (hu.trans (countNotAtMostOne gates one)) st minimumOrFloor (excludeWithPaths 3 (branchHistories refiningCodes) allScheduledProofs)
    exact ⟨gs, out, hm, hlen, fun x => (eval x).trans (dec_f x).symm⟩

