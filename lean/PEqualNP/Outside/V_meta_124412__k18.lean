import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124412__k18

def NR : ℕ := 6
def NC : ℕ := 6
def NCELLS : ℕ := 36
def FULL : ℕ := 0xfffffffff
def T : ℕ := 12658111608

def rawInputs : List (ℕ × ℕ) :=
  [(1, 0x3f), (2, 0xfc0), (3, 0x3f000), (4, 0xfc0000), (5, 0x3f000000), (6, 0xfc0000000),
   (7, 0x41041041), (8, 0x82082082), (9, 0x104104104), (10, 0x208208208), (11, 0x410410410), (12, 0x820820820)]

def rawP : List ℕ := rawInputs.map Prod.snd

def MAXR : ℕ := 12
def FF : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

section CoreTheory

variable {R : ℕ → ℕ}

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]

lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by
  cases d <;> simp [op]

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

lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool}
    (ha : ra ≤ 15) (hb : rb ≤ 15) (ha' : ra' ≤ 15) (hb' : rb' ≤ 15)
    (he : gkey ra rb d = gkey ra' rb' d') :
    d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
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

inductive Sol (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : tg ∈ S → Sol R m tg q S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m tg q (insert (op d a b) S) → Sol R m tg (q + 1) S

lemma Sol.mono {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m tg q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))

lemma Sol.rel {R' : ℕ → ℕ} {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S)
    (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m tg q S := by
  induction h with
  | done h => exact .done h
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih

lemma Sol.to0 {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) : Sol Z0 m tg q S :=
  h.rel fun d a b _ => al0 d a b

inductive Live (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Finset ℕ → Prop
  | stop : Live R m tg 0 {tg}
  | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b →
      Live R m tg k (insert (op d a b) U) → Live R m tg (k + 1) (insert a (insert b U))

inductive LiveL (R : ℕ → ℕ) (lb m tg : ℕ) : ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m tg 0 {tg}
  | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b →
      (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m tg k (insert (op d a b) U) → LiveL R lb m tg (k + 1) (insert a (insert b U))

lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m tg k : ℕ} {S : Finset ℕ}
    (h : LiveL R lb m tg k S) (hle : lb' ≤ lb) : LiveL R lb' m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih

lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
    (h : LiveL R lb m tg k S) : Live Z0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih

lemma LiveL.ofZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
    (h : Live Z0 m tg k S) : LiveL R 0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih

lemma LiveL.ofR {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
    (h : Live R m tg k S) : LiveL R lb m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih

lemma Live.toZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
    (h : Live R m tg k S) : Live Z0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih

lemma Live.sol {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) : Sol Z0 m tg k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @bi k d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto

lemma Sol.live {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m tg k S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, {tg}, by simpa using h, .stop⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩

def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left

def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b

lemma Bi.live {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m tg k S') :
    Live R m tg (k + 1) S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl

lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩

lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]

def Min (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : Prop :=
  Live R m tg k S ∧ ∀ q < k, ¬ Sol Z0 m tg q (C m S)

lemma Bi.sol {m tg a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Sol Z0 m tg q (C m S')) : Sol Z0 m tg (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)

lemma Bi.min {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : Min R m tg k S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩

lemma Bi.fresh {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'

lemma Min.size {m tg : ℕ} : ∀ {k : ℕ} {S : Finset ℕ}, Min R m tg k S → S.card ≤ k + 1 := by
  intro k S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @bi k d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega

inductive Canon (m tg : ℕ) (R : ℕ → ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop {ls k : ℕ} {S : Finset ℕ} : S.card ≤ 1 → Live Z0 m tg k S → Canon m tg R ls k S
  | bi {ls k : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
      Bi R d a b S S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b) →
      Canon m tg R (op d a b) k S1 → Canon m tg R ls (k + 1) S

lemma Canon.live {m tg : ℕ} {R : ℕ → ℕ} {ls k : ℕ} {S : Finset ℕ}
    (hc : Canon m tg R ls k S) : Live Z0 m tg k S := by
  induction hc with
  | stop _ hl => exact hl
  | bi hb _ _ ih =>
    obtain ⟨hab, U, rfl, rfl, _⟩ := hb
    exact .bi hab (al0 _ _ _) ih

lemma live_swap {R : ℕ → ℕ} {m tg k : ℕ} {d1 d2 : Bool} {a b c e : ℕ} {S S1 S2 : Finset ℕ}
    (hb1 : Bi R d1 a b S S1) (hb2 : Bi R d2 c e S1 S2) (hl : Live R m tg k S2)
    (hm : ∀ q < k + 2, ¬ Sol Z0 m tg q (C m S))
    (hc : c ≠ op d1 a b) (he : e ≠ op d1 a b) :
    ∃ S1', Bi R d2 c e S S1' ∧ Bi R d1 a b S1' S2 := by
  obtain ⟨hab, U1, rfl, rfl, hal1⟩ := hb1
  obtain ⟨hce, U2, e1, rfl, hal2⟩ := hb2
  have hfr1 : op d1 a b ∉ insert a (insert b U1) := fun h =>
    (Bi.fresh (⟨hab, U1, rfl, rfl, hal1⟩ : Bi R d1 a b _ _) (Bi.live ⟨hce, U2, e1, rfl, hal2⟩ hl) hm) (sub_C _ _ (by simpa using h))
  have ho1U1 : op d1 a b ∉ U1 := fun h => hfr1 (by simp [h])
  have ho1S1 : op d1 a b ∈ insert c (insert e U2) := by rw [← e1]; simp
  have ho1U2 : op d1 a b ∈ U2 := by
    simp only [Finset.mem_insert] at ho1S1
    rcases ho1S1 with h | h | h
    · exact absurd h.symm hc
    · exact absurd h.symm he
    · exact h
  set U := U2.erase (op d1 a b) with hU
  have hU2 : U2 = insert (op d1 a b) U := (Finset.insert_erase ho1U2).symm
  have ho1U : op d1 a b ∉ U := Finset.notMem_erase _ _
  have hU1_eq : U1 = insert c (insert e U) := by
    have h1 : (insert (op d1 a b) U1).erase (op d1 a b) = (insert c (insert e U2)).erase (op d1 a b) := congrArg (·.erase (op d1 a b)) e1
    rw [Finset.erase_insert ho1U1, hU2] at h1
    rw [h1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | hx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact ⟨hc, Or.inl rfl⟩
      · exact ⟨he, Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => ho1U (h ▸ hx), Or.inr (Or.inr (Or.inr hx))⟩
  refine ⟨insert (op d2 c e) (insert a (insert b U)), ⟨hce, insert a (insert b U), ?_, rfl, hal2⟩,
    ⟨hab, insert (op d2 c e) U, ?_, ?_, hal1⟩⟩
  · rw [hU1_eq]; ext x; simp only [Finset.mem_insert, or_left_comm]
  · ext x; simp only [Finset.mem_insert, or_left_comm]
  · rw [hU2]; ext x; simp only [Finset.mem_insert, or_left_comm]

def OK_ls (R : ℕ → ℕ) (m tg ls k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ k0 d a b S1, k = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b)

lemma ok_ls0 (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : OK_ls R m tg 0 k S :=
  fun _ _ _ _ _ _ _ _ => Or.inl rfl

lemma min_to_canon {m tg : ℕ} :
    ∀ (k : ℕ) (R : ℕ → ℕ) (ls : ℕ) (S : Finset ℕ),
    Min R m tg k S → OK_ls R m tg ls k S → Canon m tg R ls k S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R ls S hm hok
    by_cases hcard : 2 ≤ S.card
    · classical
      have hEx : ∃ o, ∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m tg k0 S1 ∧ op d a b = o := by
        cases hhl : hm.1 with
        | stop => simp at hcard
        | @bi k0 d a b U hab hal hl1 =>
          exact ⟨op d a b, k0, d, a, b, insert (op d a b) U, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl1, rfl⟩
      obtain ⟨k0, d, a, b, S1, rfl, hb, hl1, ho0⟩ := Nat.find_spec hEx
      have hpor := hok k0 d a b S1 rfl hb hl1
      have hok1 : OK_ls R m tg (op d a b) k0 S1 := by
        intro k1 d2 c e S2 hk0 hb2 hl2
        by_cases hc : c = op d a b
        · exact Or.inr (Or.inl hc)
        · by_cases he : e = op d a b
          · exact Or.inr (Or.inr (Or.inl he))
          · subst hk0
            obtain ⟨S1', hb2', hb1'⟩ := live_swap hb hb2 hl2 hm.2 hc he
            have hle : op d a b ≤ op d2 c e := by
              rw [ho0]
              exact Nat.find_min' hEx ⟨k1 + 1, d2, c, e, S1', rfl, hb2', hb1'.live hl2, rfl⟩
            have hne : op d2 c e ≠ op d a b := by
              intro heq
              have hmem : op d a b ∈ S1 := by obtain ⟨_, U, _, rfl, _⟩ := hb; simp
              exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (heq ▸ sub_C _ _ hmem)
            exact Or.inr (Or.inr (Or.inr (by omega)))
      exact .bi hb hpor (ih k0 (by omega) R (op d a b) S1 (hb.min hl1 hm.2) hok1)
    · exact .stop (by omega) hm.1.toZ0

lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m tg lb k : ℕ} {S : Finset ℕ} (hl : LiveL R lb m tg k S)
    (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m tg k S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m tg k0 S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k d0 a b U hab hal0 hl ih =>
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
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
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
            LiveL R (gkey (R a1) (R b1) d1 + 1) m tg k1 S1' := by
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
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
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
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr (Nat.succ_le_of_lt hgt))))
      · have har : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))

lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind

abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩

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

lemma Bi.im {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl

lemma Bi.kill {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hc : Cst n a ∨ Cst n b) (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.const {m tg n : ℕ} (hT0 : tg &&& n ≠ 0) (hT1 : tg &&& n ≠ n)
    {k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @bi k d a b U hab hal hl ih =>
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

lemma Min.proper {m tg k : ℕ} (hT : tg &&& m = tg) (hT0 : tg ≠ 0) (hT1 : tg ≠ m)
    {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (h : Min R m tg k S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simp only; rw [hS y hy]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩

def Sep (w t f : ℕ) : Prop := w.testBit t = true ∧ w.testBit f = false

lemma op_sep {d : Bool} {a b t f : ℕ} (h : Sep (op d a b) t f) : Sep a t f ∨ Sep b t f := by
  unfold Sep at h ⊢
  rw [op_bit, op_bit] at h
  cases d <;> cases ha : a.testBit t <;> cases hb : b.testBit t <;> cases ha' : a.testBit f <;> cases hb' : b.testBit f <;> simp_all

lemma Live.cov {m tg k : ℕ} {S : Finset ℕ} (hl : Live R m tg k S)
    {t f : ℕ} (ht : tg.testBit t = true) (hf : tg.testBit f = false) :
    ∃ w ∈ S, Sep w t f := by
  induction hl with
  | stop => exact ⟨tg, by simp, ht, hf⟩
  | @bi k d a b U _ _ _ ih =>
    obtain ⟨w, hw, hsep⟩ := ih
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · rcases op_sep hsep with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    · exact ⟨w, by simp [hw], hsep⟩

def Uq (S : Finset ℕ) (w t f : ℕ) : Prop :=
  Sep w t f ∧ ∀ x ∈ S, x ≠ w → ¬ Sep x t f

def TF (tm fm t f : ℕ) : Prop := tm.testBit t = true ∧ fm.testBit f = true

def Ht (tm fm : ℕ) (S : Finset ℕ) (a b : ℕ) : Prop :=
  (∃ t f1 f2, TF tm fm t f1 ∧ TF tm fm t f2 ∧ Uq S a t f1 ∧ Uq S b t f2) ∧
  (∃ f t1 t2, TF tm fm t1 f ∧ TF tm fm t2 f ∧ Uq S a t1 f ∧ Uq S b t2 f)

lemma Ht.symm {tm fm : ℕ} {S : Finset ℕ} {a b : ℕ} (h : Ht tm fm S a b) : Ht tm fm S b a := by
  obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩ := h
  exact ⟨⟨t, f2, f1, tf2, tf1, u2, u1⟩, ⟨f, t2, t1, tf4, tf3, u4, u3⟩⟩

lemma bi_uq {m tg k a b c t f : ℕ} {d : Bool} {U : Finset ℕ}
    (ht : tg.testBit t = true) (hf : tg.testBit f = false)
    (hl : Live R m tg k (insert (op d a b) U))
    (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (hu : Uq (insert a (insert b U)) c t f) :
    Uq (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) t f := by
  obtain ⟨w, hw, hs⟩ := hl.cov ht hf
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, ¬ Sep x t f := fun x hx => hu.2 x (by simp [hx]) (fun e => hcU (e ▸ hx))
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp only [Finset.mem_insert] at hx
      exact hU x (hx.resolve_left hne)
    · exact absurd hs (hU w hw)
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨hu.1, fun x hx hne => ?_⟩
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · intro hsep
      rcases op_sep hsep with h | h
      · exact hu.2 a (by simp) (Ne.symm hcc.1) h
      · exact hu.2 b (by simp) (Ne.symm hcc.2) h
    · exact hu.2 x (by simp [hx]) hne

lemma bi_no_ht {m tg tm fm k a b : ℕ} {d : Bool} {U : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hab : a ≠ b) (ha : a ∉ U)
    (hl : Live R m tg k (insert (op d a b) U))
    (hh : Ht tm fm (insert a (insert b U)) a b) : False := by
  cases d
  · obtain ⟨_, f, t1, t2, tf1, tf2, u1, u2⟩ := hh
    obtain ⟨w, hw, hs⟩ := hl.cov (htm t1 tf1.1) (hfm f tf1.2)
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · have hnb : ¬ Sep b t1 f := u1.2 b (by simp) hab.symm
      have hbf : b.testBit f = false := u2.1.2
      have hbt : b.testBit t1 = false := by
        cases h : b.testBit t1
        · rfl
        · exact absurd ⟨h, hbf⟩ hnb
      have := hs.1; simp [op, hbt] at this
    · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs
  · obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, _⟩ := hh
    obtain ⟨w, hw, hs⟩ := hl.cov (htm t tf1.1) (hfm f1 tf1.2)
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · have hnb : ¬ Sep b t f1 := u1.2 b (by simp) hab.symm
      have hbt : b.testBit t = true := u2.1.1
      have hbf : b.testBit f1 = true := by
        cases h : b.testBit f1
        · exact absurd ⟨hbt, h⟩ hnb
        · rfl
      have := hs.2; simp [op, hbf] at this
    · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs

lemma chrom {m tg tm fm k : ℕ} {S : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hl : Live R m tg k S) (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m (S : Set ℕ))) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht tm fm S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @bi k d a b U hab hal hl ih =>
    have hb_bi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hf : op d a b ∉ U := fun h => hb_bi.fresh hl hm (sub_C _ _ (by simp [h]))
    obtain ⟨x, f, hx, hfx, hc⟩ := ih (hb_bi.min hl hm).2
    rw [Finset.card_insert_of_notMem hf] at hx
    have hfa : op d a b ≠ a := fun e => hb_bi.fresh hl hm (sub_C _ _ (by rw [e]; simp))
    have hfb : op d a b ≠ b := fun e => hb_bi.fresh hl hm (sub_C _ _ (by rw [e]; simp))
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · have eS : insert a (insert b U) = U := by
          rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
        refine ⟨x + 2, fun c => if c = a then x + 1 else if c = b then x + 2 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only; split_ifs <;> first | omega | (have := hfx c (by simp [hcS]); omega)
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            dsimp only; simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = b
            · simp only [r2, ↓reduceIte]; omega
            · simp only [r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
          · by_cases q2 : c2 = a
            · dsimp only; simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = b
              · simp only [r1, ↓reduceIte]; omega
              · simp only [r1, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
            · by_cases r1 : c1 = b
              · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
                dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
              · by_cases r2 : c2 = b
                · dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
                · dsimp only; simp only [q1, q2, r1, r2, ↓reduceIte]
                  have hht' : Ht tm fm (insert (op d a b) U) c1 c2 := by
                    have mapU : ∀ {u t0 f0}, u ≠ a → u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 → Uq (insert (op d a b) U) u t0 f0 := by
                      intro u t0 f0 hua hub htf hu
                      have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun e => absurd e hub) hu
                      rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hua rfl, hub rfl])] at hres
                    obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                    exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 r1 tf1 u1, mapU q2 r2 tf2 u2⟩,
                           ⟨f0, t1, t2, tf3, tf4, mapU q1 r1 tf3 u3, mapU q2 r2 tf4 u4⟩⟩
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 hht'
      · have eS : insert a (insert b U) = insert b U := by
          rw [Finset.insert_comm, Finset.insert_eq_of_mem haU]
        refine ⟨x + 1, fun c => if c = a then x + 1 else if c = b then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem hbU]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only
          by_cases qa : c = a
          · simp [qa]
          · by_cases qb : c = b
            · simp only [qa, ↓reduceIte]; simp only [qb, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [qa, qb, ↓reduceIte]
              have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qb
              have := hfx c (by simp [hcU]); omega
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          dsimp only
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = b
            · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [r2, ↓reduceIte]
              have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
              have := hfx c2 (by simp [h2U]); omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = b
              · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
              · simp only [r1, ↓reduceIte]
                have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                have := hfx c1 (by simp [h1U]); omega
            · simp only [q1, q2, ↓reduceIte]
              have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                  Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
                intro u t0 f0 hua htf hu
                have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
                have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
                  by_cases hub : u = b <;> simp [hua, hub]
                rwa [eif] at hres
              have hht' : Ht tm fm (insert (op d a b) U) (if c1 = b then op d a b else c1) (if c2 = b then op d a b else c2) := by
                obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                       ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
              by_cases r1 : c1 = b
              · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
                simp only [r1, r2, ↓reduceIte] at hht' ⊢
                have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
              · by_cases r2 : c2 = b
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                  exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
    · by_cases hbU : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hbU]
        refine ⟨x + 1, fun c => if c = b then x + 1 else if c = a then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem haU]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only
          by_cases qb : c = b
          · simp [qb]
          · by_cases qa : c = a
            · simp only [qb, ↓reduceIte]; simp only [qa, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [qb, qa, ↓reduceIte]
              have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qa
              have := hfx c (by simp [hcU]); omega
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          dsimp only
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = a
            · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [r2, ↓reduceIte]
              have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
              have := hfx c2 (by simp [h2U]); omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = a
              · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
              · simp only [r1, ↓reduceIte]
                have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                have := hfx c1 (by simp [h1U]); omega
            · simp only [q1, q2, ↓reduceIte]
              have mapU : ∀ {u t0 f0}, u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                  Uq (insert (op d a b) U) (if u = a then op d a b else u) t0 f0 := by
                intro u t0 f0 hub htf hu
                have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun _ => haU) (fun e => absurd e hub) hu
                have eif : (if u = a ∨ u = b then op d a b else u) = (if u = a then op d a b else u) := by
                  by_cases hua : u = a <;> simp [hua, hub]
                rwa [eif] at hres
              have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a then op d a b else c1) (if c2 = a then op d a b else c2) := by
                obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                       ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
              by_cases r1 : c1 = a
              · have r2 : c2 ≠ a := fun e => h12 (r1.trans e.symm)
                simp only [r1, r2, ↓reduceIte] at hht' ⊢
                have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
              · by_cases r2 : c2 = a
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                  exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
      · have ha' : a ∉ insert b U := by simp [hab, haU]
        refine ⟨x, fun c => if c = a ∨ c = b then f (op d a b) else f c, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbU]; omega
        · intro c hcS
          dsimp only
          by_cases hcab : c = a ∨ c = b
          · simp only [hcab, ↓reduceIte]; exact hfx (op d a b) (by simp)
          · simp only [hcab, ↓reduceIte]
            simp only [Finset.mem_insert] at hcS
            have hcU : c ∈ U := by rcases hcS with rfl | rfl | h; exacts [absurd (Or.inl rfl) hcab, absurd (Or.inr rfl) hcab, h]
            exact hfx c (by simp [hcU])
        · intro c1 h1 c2 h2 h12 hh
          dsimp only
          have mapU : ∀ {u t0 f0}, TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
              Uq (insert (op d a b) U) (if u = a ∨ u = b then op d a b else u) t0 f0 :=
            fun htf hu => bi_uq (htm _ htf.1) (hfm _ htf.2) hl (fun _ => haU) (fun _ => hbU) hu
          have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
            obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
            exact ⟨⟨t, f1, f2, tf1, tf2, mapU tf1 u1, mapU tf2 u2⟩,
                   ⟨f0, t1, t2, tf3, tf4, mapU tf3 u3, mapU tf4 u4⟩⟩
          by_cases q1 : c1 = a ∨ c1 = b
          · by_cases q2 : c2 = a ∨ c2 = b
            · exfalso
              rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl
              · exact h12 rfl
              · exact bi_no_ht htm hfm hab haU hl hh
              · exact bi_no_ht htm hfm hab.symm hbU (by rw [op_comm]; exact hl) (by rw [Finset.insert_comm]; exact hh)
              · exact h12 rfl
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h2
              have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
              exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
          · by_cases q2 : c2 = a ∨ c2 = b
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h1
              have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
              exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h1 h2
              have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
              have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
              exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'

end CoreTheory

section Packed

def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => (pk n (fun j => f (j + 1))) * 64 + f 0

lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pk, h 0 (Nat.zero_lt_succ n)]
    congr 2; exact ih fun j hj => h (j + 1) (Nat.succ_lt_succ hj)

lemma pk_add {n : ℕ} {f g : ℕ → ℕ} : pk n f + pk n g = pk n (fun j => f j + g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pk]
    rw [← ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1))]
    omega

lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) :
    pk n f - pk n g = pk n (fun j => f j - g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    have h1 := ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    have hle : pk n (fun j => g (j + 1)) ≤ pk n (fun j => f (j + 1)) := by
      have := pk_add (n := n) (f := fun j => g (j + 1)) (g := fun j => f (j + 1) - g (j + 1))
      have heq : pk n (fun j => g (j + 1) + (f (j + 1) - g (j + 1))) = pk n (fun j => f (j + 1)) :=
        pk_congr fun j hj => by have := h (j + 1) (Nat.succ_lt_succ hj); omega
      omega
    simp only [pk]; omega

lemma testBit_add64 (q r i : ℕ) (hr : r < 64) :
    (q * 64 + r).testBit i = if i < 6 then r.testBit i else q.testBit (i - 6) := by
  by_cases hi : i < 6
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ^ i * (2 * 2 ^ (5 - i)) = 64 := by
      have : i + (5 - i) = 5 := by omega
      calc 2 ^ i * (2 * 2 ^ (5 - i)) = 2 * (2 ^ i * 2 ^ (5 - i)) := by ring
      _ = 2 * 2 ^ (i + (5 - i)) := by rw [← Nat.pow_add]
      _ = 2 * 2 ^ 5 := by rw [this]
      _ = 64 := by decide
    have hdiv : (q * 64 + r) / 2 ^ i = 2 * (q * 2 ^ (5 - i)) + r / 2 ^ i := by
      rw [show q * 64 = 2 ^ i * (2 * (q * 2 ^ (5 - i))) by rw [← h1]; ring]
      exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
    rw [hdiv, Nat.mul_add_mod]
  · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 64 * 2 ^ (i - 6) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (q * 64 + r) / 64 = q := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hdiv]

lemma pk_testBit {n : ℕ} {f : ℕ → ℕ} (hb : ∀ j < n, f j < 64) (i : ℕ) :
    (pk n f).testBit i = if i / 6 < n then (f (i / 6)).testBit (i % 6) else false := by
  induction n generalizing f i with
  | zero => simp [pk]
  | succ n ih =>
    have h0 := hb 0 (Nat.zero_lt_succ n)
    simp only [pk]
    rw [testBit_add64 _ _ _ h0]
    by_cases hi : i < 6
    · have hd0 : i / 6 = 0 := Nat.div_eq_of_lt hi
      have hm0 : i % 6 = i := Nat.mod_eq_of_lt hi
      simp [hi, hd0, hm0]
    · rw [ite_eq_right hi, ih (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) (i - 6)]
      have hd1 : i / 6 = (i - 6) / 6 + 1 := by omega
      have hm1 : i % 6 = (i - 6) % 6 := by omega
      rw [hd1, hm1]
      by_cases hlt : (i - 6) / 6 < n <;> simp [hlt]

lemma pk_and_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
    pk n f &&& pk n g = pk n (fun j => f j &&& g j) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, pk_testBit hf, pk_testBit hg, pk_testBit (fun j hj => lt_of_le_of_lt Nat.and_le_left (hf j hj))]
  split_ifs <;> simp

lemma pk_or_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
    pk n f ||| pk n g = pk n (fun j => f j ||| g j) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, pk_testBit hf, pk_testBit hg, pk_testBit (fun j hj =>
    Nat.or_lt_two_pow (n := 6) (hf j hj) (hg j hj))]
  split_ifs <;> simp

lemma testBit_32_eq {k : ℕ} (hk : k < 6) (h : (32 : ℕ).testBit k = true) : k = 5 := by
  have : ∀ j : Fin 6, (32 : ℕ).testBit j.val = true → j.val = 5 := by decide
  exact this ⟨k, hk⟩ h

lemma pk_guard_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 64) :
    (pk n f &&& pk n (fun _ => 32) = pk n (fun _ => 32)) ↔ ∀ j < n, 32 ≤ f j := by
  rw [pk_and_bit hf (fun _ _ => by omega)]
  constructor
  · intro h j hj
    have hb := congrArg (fun x => x.testBit (6 * j + 5)) h
    rw [pk_testBit (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
        pk_testBit (fun _ _ => by omega)] at hb
    have hd : (6 * j + 5) / 6 = j := by omega
    have hm : (6 * j + 5) % 6 = 5 := by omega
    rw [hd, hm, ite_eq_left hj, ite_eq_left hj] at hb
    simp only [Nat.testBit_and] at hb
    have h32 : (32 : ℕ).testBit 5 = true := by decide
    rw [h32, Bool.and_true] at hb
    have hlt := hf j hj
    have hdiv : (f j) / 32 % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb
      simpa using hb
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [pk_testBit (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
        pk_testBit (fun _ _ => by omega)]
    split_ifs with hi
    · rw [Nat.testBit_and]
      have hge := h (i / 6) hi
      have hlt := hf (i / 6) hi
      cases hm : (32 : ℕ).testBit (i % 6)
      · simp
      · have h5 : i % 6 = 5 := testBit_32_eq (Nat.mod_lt _ (by omega)) hm
        rw [h5, Bool.and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [decide_eq_true_eq]
        omega
    · rfl

end Packed

structure W where
  tt : ℕ
  aux : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ

structure UF where
  tb : ℕ
  uf : ℕ

structure X where
  w : W
  x : ℕ
  y : ℕ

structure Cm where
  a : List X
  b : List X

noncomputable section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def gkeyF (ra rb : ℕ) (d : Bool) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Nat.add (Nat.add (Nat.mul rb 32) (Nat.mul ra 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
    (Nat.add (Nat.add (Nat.mul ra 32) (Nat.mul rb 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
    (Nat.ble ra rb)

def hb (H k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H k) 1) 1

def scanT (tb : ℕ) (v : List W) (z1 z2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun w _ ih z1 z2 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
          st (Nat.lor z1 w.aux) fun z1' =>
          ih z1' z2')
        (ih z1 z2)
        (Nat.beq (Nat.land w.tt tb) 0))
    v z1 z2

def buildUfsT (fm : ℕ) (tBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
  List.rec (motive := fun _ => List UF → Bool) k
    (fun tb _ ih acc =>
      scanT tb v 0 0 fun z1 z2 =>
        Bool.rec (motive := fun _ => Bool)
          false
          (st (Nat.xor fm z2) fun uf =>
            Bool.rec (motive := fun _ => Bool)
              (ih (⟨tb, uf⟩ :: acc))
              (ih acc)
              (Nat.beq uf 0))
          (Nat.beq z1 fm))
    tBits acc

def wireXYT (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun u _ ih x y =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.land u.uf aux) fun uniq =>
          Bool.rec (motive := fun _ => Bool)
            (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => ih x' y')
            (ih x y)
            (Nat.beq uniq 0))
        (ih x y)
        (Nat.beq (Nat.land tt u.tb) 0))
    ufs x y

def mkXsT (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool)
    (fun k => k [])
    (fun w _ ih k =>
      wireXYT w.tt w.aux ufs 0 0 fun x y =>
        ih fun rest => k (⟨w, x, y⟩ :: rest))
    v k

def scanF (fb : ℕ) (v : List W) (o1 o2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun w _ ih o1 o2 =>
      Bool.rec (motive := fun _ => Bool)
        (ih o1 o2)
        (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
          st (Nat.lor o1 w.aux) fun o1' =>
          ih o1' o2')
        (Nat.beq (Nat.land w.tt fb) 0))
    v o1 o2

def buildUfsF (tm : ℕ) (fBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
  List.rec (motive := fun _ => List UF → Bool) k
    (fun fb _ ih acc =>
      scanF fb v 0 0 fun o1 o2 =>
        Bool.rec (motive := fun _ => Bool)
          false
          (st (Nat.xor tm o2) fun ut =>
            Bool.rec (motive := fun _ => Bool)
              (ih (⟨fb, ut⟩ :: acc))
              (ih acc)
              (Nat.beq ut 0))
          (Nat.beq o1 tm))
    fBits acc

def wireXYF (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun u _ ih x y =>
      Bool.rec (motive := fun _ => Bool)
        (ih x y)
        (st (Nat.land u.uf aux) fun uniq =>
          Bool.rec (motive := fun _ => Bool)
            (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => ih x' y')
            (ih x y)
            (Nat.beq uniq 0))
        (Nat.beq (Nat.land tt u.tb) 0))
    ufs x y

def mkXsF (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool)
    (fun k => k [])
    (fun w _ ih k =>
      wireXYF w.tt w.aux ufs 0 0 fun x y =>
        ih fun rest => k (⟨w, x, y⟩ :: rest))
    v k

def withXs (mode : Bool) (dom : ℕ) (bits : List ℕ) (v : List W) (k : List X → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (buildUfsT dom bits v [] (fun ufs => mkXsT ufs v k))
    (buildUfsF dom bits v [] (fun ufs => mkXsF ufs v k))
    mode

def hit (a b : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land a.y b.y) 0))
    false
    (Nat.beq (Nat.land a.x b.x) 0)

def hits (f : X) (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (hit f e)) m

def rect (xs : List X) : List X → Bool :=
  List.rec (motive := fun _ => List X → Bool) (fun _ => false)
    (fun f _ ih m =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hits f m))
        (ih m)
        (Nat.beq f.x 0))
    xs

def appX (x y : List X) : List X :=
  List.rec (motive := fun _ => List X) y (fun e _ ih => e :: ih) x

def joinP (k : List Cm → Bool) (f : X) (cs : List Cm) : List X → List X → List Cm → Bool :=
  List.rec (motive := fun _ => List X → List X → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (appX c.a S) (appX c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (appX c.b S) (appX c.a O) R) false (hits f c.b)) (hits f c.a)) cs

def le1 (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ t _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t) xs

def starCm (cs : List Cm) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun _ => true)
    (fun c _ ih seen =>
      List.rec (motive := fun _ => Bool) (ih seen)
        (fun _ t _ =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (List.rec (motive := fun _ => Bool) (ih true) (fun _ _ _ => false) t)
              (ih true) (le1 c.a))
            false seen)
        c.b) cs

def bipStar (xs : List X) (F : ℕ → Bool) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool)
    (fun cs => Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false))
    (fun f _ ih cs =>
      Bool.rec (motive := fun _ => Bool)
        (joinP ih f cs [f] [] [])
        (ih cs)
        (Nat.beq f.x 0))
    xs

def anyE (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) t) m

def fltHitK (f : X) (m : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun e _ ih k => Bool.rec (motive := fun _ => Bool) (ih k) (ih (fun r => k (e :: r))) (hit f e)) m

def hasK3 (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (fltHitK f t anyE)) t1) t) m

def hasK4Inc (xs : List X) : List X → Bool :=
  List.rec (motive := fun _ => List X → Bool) (fun _ => false)
    (fun f _ ih acc =>
      Bool.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t1 _ =>
          List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t2 _ =>
            List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ _ _ =>
              Bool.rec (motive := fun _ => Bool) (ih (f :: acc)) true (fltHitK f acc hasK3)) t2) t1) acc)
        (ih acc)
        (Nat.beq f.x 0))
    xs

def tst (e n : ℕ) (xs : List X) (F : ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (F 0)
        (Bool.rec (motive := fun _ => Bool) (F 0) false (hasK4Inc xs []))
        (Nat.beq (Nat.succ (Nat.succ n)) e))
      (bipStar xs F [])
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect xs []))
    (Nat.beq n e)

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def rm (x y : ℕ) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
    (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v

def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o])
    (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v

def child (f : ℕ → List W → Bool) (g : ℕ) (mk : (List W → Bool) → Bool) (z : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)

def auxOf (mode : Bool) (dom tt : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.xor dom (Nat.land tt dom)) (Nat.land tt dom) mode

def put (mode : Bool) (dom mz tt x y : ℕ) (v : List W) (h : List W → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (st (auxOf mode dom tt) fun aux => st x fun x1 => st y fun y1 => st (Nat.lor x1 y1) fun w => ins ⟨tt, aux, x1, y1, w, 0⟩ v h)
      false (Nat.beq tt mz))
    false (Nat.beq tt 0)

def kids (c : ((List W → Bool) → Bool) → ℕ → Bool) (e n z x y a c' : ℕ) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ n) e))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) oa)
          true
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) oc))
        (Nat.ble n e)))
    true
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a c' r h)) z) oc) oa)

def mid (mode : Bool) (dom : ℕ) (f : ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  st tt fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
        kids (child f g) e n z' a.c c.c a.tt c.tt oa oc (put mode dom mz tt x y v))
      (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def midP (mode : Bool) (dom ls : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  st tt fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
          kids (child (f tt) g) e n z' a.c c.c a.tt c.tt oa oc (put mode dom mz tt x y v))
        (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
      (porOk ls a.tt c.tt tt)

def f0 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c true true tt x y) oc) oa

def f1 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c false true tt x y) oc) (h a c true oc tt x y) oa

def f2 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  h a c oa oc tt x y

def pair (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (h a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
      true
      (h a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))) cx) ax

def pairO (lb : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.ble lb gk))) cx) ax

def pairOC (lb H : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
            (hb H gk))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
            (hb H gk))
          (Nat.ble lb gk))) cx) ax

def scan (p : X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh true (p c)) xs

def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true (scan (h a) r)) xs

def fr (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs

def fs (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs

def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  (fun r => Bool.rec (motive := fun _ => Bool) ((fun s => scan (fun a => scan (h a) s) r) (fs xs)) true (pairs h r)) (fr xs)

def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)

def nodeP (mode : Bool) (dom ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsN (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsN (pair (f1 h)) xs) (pairsN (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (midP mode dom ls0 f mz g e n z v)

def nodeO (mode : Bool) (dom lb : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsS (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsS (pairO lb (fun nl => f1 (h nl))) xs) (pairsS (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (fun nl => mid mode dom (f nl) mz g e n z v)

def nodeOC (mode : Bool) (dom lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsS (pairOC lb H (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsS (pairOC lb H (fun nl => f1 (h nl))) xs) (pairsS (pairOC lb H (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (fun nl => mid mode dom (f nl) mz g e n z v)

def lenW (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) v

def look (mode : Bool) (dom mz g : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k ls0 z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun y =>
              st (Nat.sub k 1) fun k1 =>
              st (Nat.sub k y) fun e =>
                nodeP mode dom ls0 (ih k1) mz g e n z v xs)
          true (Nat.ble n 1))
    fuel

def look1 (mode : Bool) (dom mz g K : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k lb z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun y =>
              st (Nat.sub k 1) fun k1 =>
              st (Nat.sub k y) fun e =>
                Bool.rec (motive := fun _ => Bool)
                  (nodeP mode dom 0 (look mode dom mz g bits K k1) mz g e n z v xs)
                  true
                  (nodeO mode dom lb (ih k1) mz g e n z v xs))
          true (Nat.ble n 1))
    fuel

def topC2 (mode : Bool) (dom mz g K H2 ph2 : ℕ) (bits : List ℕ) (k lb z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 =>
          st (Nat.sub k y) fun e =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false
                (nodeP mode dom 0 (look mode dom mz g bits K k1) mz g e n z v xs)
                (Nat.beq ph2 1))
              true
              (nodeOC mode dom lb H2 (look1 mode dom mz g K bits K k1) mz g e n z v xs))
      true (Nat.ble n 1)

def topC (mode : Bool) (dom mz g K H1 H2 ph2 : ℕ) (bits : List ℕ) (z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ K) n xs fun y =>
          st (Nat.sub K 1) fun k1 =>
          st (Nat.sub K y) fun e =>
            nodeOC mode dom 0 H1 (topC2 mode dom mz g K H2 ph2 bits k1) mz g e n z v xs)
      true (Nat.ble n 1)

def pL (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 6) d) L

def bit01 (b : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 1 b

def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)

def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1

def mkW (mode : Bool) (dom : ℕ) (P : List ℕ) (mz tt : ℕ) : W :=
  let a := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) 0))
  let b := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) n))
  ⟨tt, auxOf mode dom tt, a, b, Nat.lor a b, rIdx mz tt⟩

def addS (o : W) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [o]
    (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih)
      (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt))
      (Nat.ble w.tt o.tt)) v

def avl (mode : Bool) (dom : ℕ) (P : List ℕ) (mz : ℕ) (L : List ℕ) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih =>
      Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P mz (Nat.land w mz)) ih) ih (Nat.beq (Nat.land w mz) mz))
        ih (Nat.beq (Nat.land w mz) 0)) L

def frcL (L : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => st x fun x => ih fun r => k (x :: r)) L k

def frcW (v : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w.tt fun tt => st w.aux fun aux => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)) v k

def mkBits (m : ℕ) : List ℕ :=
  (List.range NCELLS).foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) []

def anySub (g K : ℕ) (v : List W) (n z : ℕ) (h : ℕ → List W → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → List W → Bool) → Bool)
    (fun n z h => Bool.rec (motive := fun _ => Bool) false (h z []) (Nat.ble 2 n))
    (fun w _ ih n z h =>
      Bool.rec (motive := fun _ => Bool)
        (ih n z h)
        (st (Nat.sub z w.c) fun z' =>
          Bool.rec (motive := fun _ => Bool)
            (ih n z h)
            (Bool.rec (motive := fun _ => Bool) (ih n z h) true (ih (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
            (Nat.beq (Nat.land z' g) g))
        (Nat.ble (Nat.succ n) (Nat.succ K)))
    v n z h

def anyHit (L : List ℕ) (mz tm : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land w mz) tm)) L

def chk (Q : List (ℕ × ℕ)) (mz K H1 H2 ph2 : ℕ) : Bool :=
  let tm := Nat.land T mz
  let fm := Nat.xor mz tm
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (let tBits := mkBits tm
         let fBits := mkBits fm
         let mode := Nat.blt fBits.length tBits.length
         let dom := bif mode then tm else fm
         let bits := bif mode then fBits else tBits
         let P := Q.map Prod.fst
         let g := pL (Q.map fun _ => 32)
         let B := pL (Q.map fun e => 32 + (K - e.2))
         let v := avl mode dom P mz rawP
         frcW v fun v => frcL bits fun bits => st dom fun dom => st mz fun mz => st g fun g => st B fun B =>
           anySub g K v 0 B (fun z acc => topC mode dom mz g K H1 H2 ph2 bits z acc))
        true (anyHit rawP mz tm))
      true (Nat.beq tm mz))
    true (Nat.beq tm 0)

end FastEval

def allKeys : List ℕ :=
  ((List.range MAXR).flatMap fun i =>
    (List.range MAXR).flatMap fun j =>
      if i < j then [gkey (i + 1) (j + 1) false, gkey (i + 1) (j + 1) true] else [])

def mFull (M : List (ℕ × ℕ × ℕ)) : Bool :=
  allKeys.all fun k1 =>
    M.any (fun p => hb p.1 k1 && Nat.beq p.2.1 FF && Nat.beq p.2.2 1) ||
    (M.any (fun p => hb p.1 k1 && Nat.beq p.2.2 1) &&
     allKeys.all fun k2 => Nat.ble k2 k1 || M.any (fun p => hb p.1 k1 && hb p.2.1 k2))

section Soundness

lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by
  cases c <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by
  cases n <;> rfl

lemma gkeyF_eq (ra rb : ℕ) (d : Bool) : gkeyF ra rb d = gkey ra rb d := by
  cases d <;> unfold gkeyF gkey <;> cases Nat.ble ra rb <;> rfl

lemma lenW_eq (v : List W) : lenW v = v.length := by
  induction v with
  | nil => rfl
  | cons _ _ ih => change Nat.succ (lenW _) = _; rw [ih]; rfl

lemma frcL_eq (L : List ℕ) : ∀ k : List ℕ → Bool, frcL L k = k L := by
  induction L with
  | nil => intro k; rfl
  | cons x xs ih => intro k; change st x (fun x => frcL xs (fun r => k (x :: r))) = _; rw [st_eq, ih]

lemma frcW_eq (v : List W) : ∀ k : List W → Bool, frcW v k = k v := by
  induction v with
  | nil => intro k; rfl
  | cons w ws ih =>
    intro k
    change st w.tt (fun tt => st w.aux (fun aux => st w.a (fun a => st w.b (fun b => st w.c (fun c => st w.r (fun r => frcW ws (fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)))))))) = _
    simp only [st_eq, ih]

lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => rfl
  | cons d ds ih =>
    change (pL ds <<< 6) + d = pk ds.length (fun j => ds.getD j 0) * 64 + d
    rw [ih, Nat.shiftLeft_eq]

lemma auxOf_false_bit (fm tt f : ℕ) : (auxOf false fm tt).testBit f = (fm.testBit f && !tt.testBit f) := by
  change (fm ^^^ (tt &&& fm)).testBit f = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases fm.testBit f <;> cases tt.testBit f <;> rfl

lemma auxOf_true_bit (tm tt t : ℕ) : (auxOf true tm tt).testBit t = (tt.testBit t && tm.testBit t) := by
  change (tt &&& tm).testBit t = _
  simp only [Nat.testBit_and]

lemma testBit_one_shl (i j : ℕ) : (1 <<< i).testBit j = decide (j = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ j
  · simp only [h, decide_true, Bool.true_and]
    cases hj : j - i with
    | zero =>
      have : j = i := by omega
      subst this; simp
    | succ k =>
      have : j ≠ i := by omega
      have h1 : (1 : ℕ).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
      simp [this, h1]
  · have : j ≠ i := by omega
    simp [h, this]

lemma nat_beq_land_shl_zero (x i : ℕ) : Nat.beq (Nat.land x (1 <<< i)) 0 = !x.testBit i := by
  rw [nl]
  cases h : x.testBit i
  · simp only [Bool.not_false]
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_one_shl, Nat.zero_testBit]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]
    intro he
    have he' := Nat.eq_of_beq_eq_true he
    have := congrArg (fun n => n.testBit i) he'
    rw [Nat.testBit_and, testBit_one_shl, Nat.zero_testBit] at this
    simp [h] at this

lemma mkBits_spec (m : ℕ) (b : ℕ) :
    b ∈ mkBits m ↔ ∃ i < NCELLS, m.testBit i = true ∧ b = 1 <<< i := by
  have aux : ∀ (L : List ℕ) (x : ℕ), x ∈ L.foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) [] ↔
      ∃ i ∈ L, m.testBit i = true ∧ x = 1 <<< i := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      intro x; simp only [List.foldr_cons]
      split_ifs with h
      · simp only [List.mem_cons, ih, exists_eq_or_imp]
        constructor
        · rintro (rfl | ⟨i, hi, hm', rfl⟩)
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨i, hi, hm', rfl⟩
        · rintro (⟨_, rfl⟩ | ⟨i, hi, hm', rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi, hm', rfl⟩
      · simp only [ih, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ⟨i, hi, hm', rfl⟩; exact Or.inr ⟨i, hi, hm', rfl⟩
        · rintro (⟨hm', _⟩ | ⟨i, hi, hm', rfl⟩)
          · exact absurd hm' h
          · exact ⟨i, hi, hm', rfl⟩
  rw [mkBits, aux]
  simp only [List.mem_range]

lemma testBit_lt_of_lt {m i : ℕ} (hm : m < 2 ^ NCELLS) (h : m.testBit i = true) : i < NCELLS := by
  by_contra hc
  have hge : NCELLS ≤ i := by omega
  have : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge))
  rw [this] at h; simp at h

def Rep (v : List W) (S : Finset ℕ) : Prop :=
  (v.map W.tt).Nodup ∧ (v.map W.tt).toFinset = S

lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.tt = x := by
  rw [← h.2, List.mem_toFinset, List.mem_map]

lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]

def XOk (tm fm : ℕ) (S : Finset ℕ) (a : X) : Prop :=
  (∀ t, a.x.testBit t = true ↔ ∃ f, TF tm fm t f ∧ Uq S a.w.tt t f) ∧
  (∀ f, a.y.testBit f = true ↔ ∃ t, TF tm fm t f ∧ Uq S a.w.tt t f)

lemma scanT_spec (fm t : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = auxOf false fm w.tt)
    (hnd : (v.map W.tt).Nodup) :
    ∀ (z1 z2 : ℕ) (k : ℕ → ℕ → Bool),
    ∃ z1' z2', scanT (1 <<< t) v z1 z2 k = k z1' z2' ∧
      (∀ f, z1'.testBit f = true ↔ z1.testBit f = true ∨ (fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
      (∀ f, z2'.testBit f = true ↔ z2.testBit f = true ∨
        (z1.testBit f = true ∧ fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
        (fm.testBit f = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
  induction v with
  | nil =>
    intro z1 z2 k
    exact ⟨z1, z2, rfl, fun f => by simp, fun f => by simp⟩
  | cons w ws ih =>
    intro z1 z2 k
    rw [List.map_cons, List.nodup_cons] at hnd
    have haux_w : w.aux = auxOf false fm w.tt := haux w (by simp)
    have haux_ws : ∀ u ∈ ws, u.aux = auxOf false fm u.tt := fun u hu => haux u (by simp [hu])
    have hstep : scanT (1 <<< t) (w :: ws) z1 z2 k =
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
          st (Nat.lor z1 w.aux) fun z1' => scanT (1 <<< t) ws z1' z2' k)
        (scanT (1 <<< t) ws z1 z2 k)
        (Nat.beq (Nat.land w.tt (1 <<< t)) 0) := rfl
    simp only [hstep, bR, nat_beq_land_shl_zero]
    cases hwt : w.tt.testBit t with
    | false =>
      simp only [Bool.not_false, Bool.cond_true]
      obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 z1 z2 k
      refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
      · rw [hz1]; constructor
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.1 (by simp [hwt])
            · exact Or.inr ⟨hf, u, hu, hs⟩
      · rw [hz2]; constructor
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, hf, u, by simp [hu], hs⟩)
          · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.1 (by simp [hwt])
            · exact Or.inr (Or.inl ⟨h1, hf, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with rfl | hu1
            · exact absurd hs1.1 (by simp [hwt])
            · rcases List.mem_cons.1 hu2 with rfl | hu2
              · exact absurd hs2.1 (by simp [hwt])
              · exact Or.inr (Or.inr ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
    | true =>
      simp only [Bool.not_true, Bool.cond_false, st_eq]
      obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) k
      have hwaux : ∀ f, w.aux.testBit f = true ↔ fm.testBit f = true ∧ Sep w.tt t f := by
        intro f; rw [haux_w, auxOf_false_bit]; simp [Sep, hwt]
      refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
      · rw [hz1]; change (z1 ||| w.aux).testBit f = true ∨ _ ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨hf, hs⟩) | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hf, w, by simp, hs⟩
          · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨hf, hs⟩)
            · exact Or.inr ⟨hf, u, hu, hs⟩
      · rw [hz2]
        change (z2 ||| (z1 &&& w.aux)).testBit f = true ∨ ((z1 ||| w.aux).testBit f = true ∧ _) ∨ _ ↔ _
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨h1, hf, hs⟩) | ⟨(h1 | ⟨hf, hsw⟩), hf', u, hu, hsu⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, hf, w, by simp, hs⟩)
          · exact Or.inr (Or.inl ⟨h1, hf', u, by simp [hu], hsu⟩)
          · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
            exact Or.inr (Or.inr ⟨hf, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
          · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨h1, hf, hs⟩)
            · exact Or.inr (Or.inl ⟨Or.inl h1, hf, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with e1 | hu1'
            · subst e1
              rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact absurd rfl hne
              · exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs1⟩, hf, u2, hu2', hs2⟩)
            · rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs2⟩, hf, u1, hu1', hs1⟩)
              · exact Or.inr (Or.inr ⟨hf, u1, hu1', u2, hu2', hne, hs1, hs2⟩)

def UfsOkT (tm fm : ℕ) (S : Finset ℕ) (Tset : Set ℕ) (ufs : List UF) : Prop :=
  (∀ u ∈ ufs, ∃ t, t ∈ Tset ∧ tm.testBit t = true ∧ u.tb = 1 <<< t ∧
    ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f) ∧
  (∀ t ∈ Tset, ∀ w ∈ S, ∀ f, fm.testBit f = true → Uq S w t f →
    ∃ u ∈ ufs, u.tb = 1 <<< t ∧ u.uf.testBit f = true)

lemma buildUfsT_spec {tm fm : ℕ} {v : List W} {S : Finset ℕ}
    (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = auxOf false fm w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
    ∀ (tBits : List ℕ) (T0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
    (∀ b ∈ tBits, ∃ t, tm.testBit t = true ∧ b = 1 <<< t) →
    UfsOkT tm fm S T0 acc →
    ∃ ufs, buildUfsT fm tBits v acc k = k ufs ∧
      UfsOkT tm fm S (T0 ∪ {t | (1 <<< t) ∈ tBits}) ufs := by
  intro tBits
  induction tBits with
  | nil =>
    intro T0 acc k _ hacc
    exact ⟨acc, rfl, by simpa using hacc⟩
  | cons tb rest ih =>
    intro T0 acc k hbits hacc
    obtain ⟨t, ht, rfl⟩ := hbits tb (by simp)
    have hstep : buildUfsT fm ((1 <<< t) :: rest) v acc k = scanT (1 <<< t) v 0 0 (fun z1 z2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor fm z2) fun uf =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsT fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
            (buildUfsT fm rest v acc k)
            (Nat.beq uf 0))
        (Nat.beq z1 fm)) := rfl
    obtain ⟨z1', z2', hsc, hz1, hz2⟩ := scanT_spec fm t v haux hrep.1 0 0 (fun z1 z2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor fm z2) fun uf =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsT fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
            (buildUfsT fm rest v acc k)
            (Nat.beq uf 0))
        (Nat.beq z1 fm))
    simp only [hstep, hsc]
    have hz1_eq : z1' = fm := by
      apply Nat.eq_of_testBit_eq; intro f
      cases hf : fm.testBit f
      · cases h : z1'.testBit f
        · rfl
        · have := (hz1 f).1 h; simp [hf] at this
      · apply (hz1 f).2; right; refine ⟨hf, ?_⟩
        obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
        obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
        exact ⟨w, hw, hsep⟩
    have hbeq : Nat.beq z1' fm = true := hz1_eq ▸ Nat.beq_refl fm
    rw [bR, hbeq, Bool.cond_true, st_eq, bR]
    set uf := Nat.xor fm z2' with huf
    have huf_bit : ∀ f, uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f := by
      intro f
      have hz2' : z2'.testBit f = true ↔ fm.testBit f = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
        rw [hz2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
          exact ⟨hf, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
        · rintro ⟨hf, x1, hx1, x2, hx2, hne, hs1, hs2⟩
          obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
          obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
          exact ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
      change (fm ^^^ z2').testBit f = true ↔ _
      rw [Nat.testBit_xor]
      cases hf : fm.testBit f
      · simp only [Bool.false_xor]
        constructor
        · intro h; exact absurd ((hz2'.1 h).1) (by simp [hf])
        · rintro ⟨h, _⟩; exact absurd h (by simp)
      · simp only [Bool.true_xor, Bool.not_eq_true']
        constructor
        · intro h
          refine ⟨trivial, ?_⟩
          obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
          refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
          have : z2'.testBit f = true := hz2'.2 ⟨hf, x, hxS, w, hwS, hne, hsx, hsw⟩
          rw [this] at h; simp at h
        · rintro ⟨_, w, hwS, huq⟩
          cases h : z2'.testBit f
          · rfl
          · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := hz2'.1 h
            by_cases e1 : x1 = w
            · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
            · exact absurd hs1 (huq.2 x1 hx1 e1)
    have hrest_bits : ∀ b ∈ rest, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => hbits b (by simp [hb])
    have hunion : (T0 ∪ {t}) ∪ {t' | (1 <<< t') ∈ rest} = T0 ∪ {t' | (1 <<< t') ∈ (1 <<< t) :: rest} := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
        constructor
        · intro he
          have := congrArg (fun n => n.testBit a) he
          rw [testBit_one_shl, testBit_one_shl] at this
          simpa using this
        · rintro rfl; rfl
      rw [inj_shl]; tauto
    cases h0 : Nat.beq uf 0 with
    | true =>
      have huf0 : uf = 0 := Nat.eq_of_beq_eq_true h0
      simp only [Bool.cond_true]
      have hacc' : UfsOkT tm fm S (T0 ∪ {t}) acc := by
        refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
        · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
          exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
        · rcases ht' with ht0 | rfl
          · exact hacc.2 t' ht0 w hw f hf huq
          · have := (huf_bit f).2 ⟨hf, w, hw, huq⟩
            rw [huf0, Nat.zero_testBit] at this; simp at this
      obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) acc k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩
    | false =>
      simp only [Bool.cond_false]
      have hacc' : UfsOkT tm fm S (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) := by
        refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨t, Or.inr rfl, ht, rfl, huf_bit⟩
          · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
            exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
        · rcases ht' with ht0 | rfl
          · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 t' ht0 w hw f hf huq
            exact ⟨u, by simp [hu], htb, hbit⟩
          · exact ⟨⟨1 <<< t', uf⟩, List.mem_cons_self, rfl, (huf_bit f).2 ⟨hf, w, hw, huq⟩⟩
      obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩

lemma wireXYT_spec {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
    (haux : w.aux = auxOf false fm w.tt) :
    ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
    (∀ u ∈ ufs, ∃ t, tm.testBit t = true ∧ u.tb = 1 <<< t ∧
      ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f) →
    ∃ x' y', wireXYT w.tt w.aux ufs x y k = k x' y' ∧
      (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< t ∧ ∃ f, u.uf.testBit f = true ∧ Sep w.tt t f) ∧
      (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, ∃ t, u.tb = 1 <<< t ∧ u.uf.testBit f = true ∧ Sep w.tt t f) := by
  intro ufs
  induction ufs with
  | nil =>
    intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
  | cons u us ih =>
    intro x y k hufs
    obtain ⟨tu, htu, hutb, huspec⟩ := hufs u (by simp)
    have hstep : wireXYT w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
      (st (Nat.land u.uf w.aux) fun uniq =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => wireXYT w.tt w.aux us x' y' k)
          (wireXYT w.tt w.aux us x y k)
          (Nat.beq uniq 0))
      (wireXYT w.tt w.aux us x y k)
      (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
    simp only [hstep, bR, hutb, nat_beq_land_shl_zero]
    have hrest : ∀ u' ∈ us, ∃ t, tm.testBit t = true ∧ u'.tb = 1 <<< t ∧
        ∀ f, u'.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    cases hwt : w.tt.testBit tu with
    | false =>
      simp only [Bool.not_false, Bool.cond_true]
      obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
      refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
      · rw [hx]; constructor
        · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
        · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
            · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
      · rw [hy]; constructor
        · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
        · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
            · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
    | true =>
      simp only [Bool.not_true, Bool.cond_false, st_eq]
      set uniq := Nat.land u.uf w.aux
      have huniq_bit : ∀ f, uniq.testBit f = true ↔ u.uf.testBit f = true ∧ Sep w.tt tu f := by
        intro f; change (u.uf &&& w.aux).testBit f = true ↔ _
        rw [Nat.testBit_and, haux, auxOf_false_bit]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Sep, hwt, true_and]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, (huspec f).1 h1 |>.1, h3⟩
      cases h0 : Nat.beq uniq 0 with
      | true =>
        have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
        simp only [Bool.cond_true]
        obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; constructor
          · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
          · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'
                have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
        · rw [hy]; constructor
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'
                have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
      | false =>
        have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
        have hexF : ∃ f, uniq.testBit f = true := by
          by_contra hc; push Not at hc
          apply hne0; apply Nat.eq_of_testBit_eq; intro f
          rw [Nat.zero_testBit]; cases h : uniq.testBit f
          · rfl
          · exact absurd h (hc f)
        simp only [Bool.cond_false]
        obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x (1 <<< tu)) (Nat.lor y uniq) k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; change (x ||| (1 <<< tu)).testBit t = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl, decide_eq_true_eq]
          constructor
          · rintro ((h | rfl) | ⟨u', hu', htb', hsep⟩)
            · exact Or.inl h
            · obtain ⟨f, hf⟩ := hexF
              exact Or.inr ⟨u, by simp, hutb, f, (huniq_bit f).1 hf⟩
            · exact Or.inr ⟨u', by simp [hu'], htb', hsep⟩
          · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; exact Or.inl (Or.inr htb'.symm)
              · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
        · rw [hy]; change (y ||| uniq).testBit f = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
          constructor
          · rintro ((h | ⟨huf, hsep⟩) | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, by simp, tu, hutb, huf, hsep⟩
            · exact Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'; exact Or.inl (Or.inr ⟨huf, hsep⟩)
              · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩

lemma scanF_spec (tm f : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = auxOf true tm w.tt)
    (hnd : (v.map W.tt).Nodup) :
    ∀ (o1 o2 : ℕ) (k : ℕ → ℕ → Bool),
    ∃ o1' o2', scanF (1 <<< f) v o1 o2 k = k o1' o2' ∧
      (∀ t, o1'.testBit t = true ↔ o1.testBit t = true ∨ (tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
      (∀ t, o2'.testBit t = true ↔ o2.testBit t = true ∨
        (o1.testBit t = true ∧ tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
        (tm.testBit t = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
  induction v with
  | nil => intro o1 o2 k; exact ⟨o1, o2, rfl, fun t => by simp, fun t => by simp⟩
  | cons w ws ih =>
    intro o1 o2 k
    rw [List.map_cons, List.nodup_cons] at hnd
    have haux_w : w.aux = auxOf true tm w.tt := haux w (by simp)
    have haux_ws : ∀ u ∈ ws, u.aux = auxOf true tm u.tt := fun u hu => haux u (by simp [hu])
    have hstep : scanF (1 <<< f) (w :: ws) o1 o2 k = Bool.rec (motive := fun _ => Bool)
      (scanF (1 <<< f) ws o1 o2 k)
      (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
        st (Nat.lor o1 w.aux) fun o1' => scanF (1 <<< f) ws o1' o2' k)
      (Nat.beq (Nat.land w.tt (1 <<< f)) 0) := rfl
    simp only [hstep, bR, nat_beq_land_shl_zero]
    cases hwf : w.tt.testBit f with
    | true =>
      simp only [Bool.not_true, Bool.cond_false]
      obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 o1 o2 k
      refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
      · rw [ho1]; constructor
        · rintro (h | ⟨ht, u, hu, hs⟩); exacts [Or.inl h, Or.inr ⟨ht, u, by simp [hu], hs⟩]
        · rintro (h | ⟨ht, u, hu, hs⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.2 (by simp [hwf])
            · exact Or.inr ⟨ht, u, hu, hs⟩
      · rw [ho2]; constructor
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, ht, u, by simp [hu], hs⟩)
          · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.2 (by simp [hwf])
            · exact Or.inr (Or.inl ⟨h1, ht, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with rfl | hu1
            · exact absurd hs1.2 (by simp [hwf])
            · rcases List.mem_cons.1 hu2 with rfl | hu2
              · exact absurd hs2.2 (by simp [hwf])
              · exact Or.inr (Or.inr ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
    | false =>
      simp only [Bool.not_false, Bool.cond_true, st_eq]
      obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 (Nat.lor o1 w.aux) (Nat.lor o2 (Nat.land o1 w.aux)) k
      have hwaux : ∀ t, w.aux.testBit t = true ↔ tm.testBit t = true ∧ Sep w.tt t f := by
        intro t; rw [haux_w, auxOf_true_bit]; simp [Sep, hwf, and_comm]
      refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
      · rw [ho1]; change (o1 ||| w.aux).testBit t = true ∨ _ ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨ht, hs⟩) | ⟨ht, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨ht, w, by simp, hs⟩
          · exact Or.inr ⟨ht, u, by simp [hu], hs⟩
        · rintro (h | ⟨ht, u, hu, hs⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨ht, hs⟩)
            · exact Or.inr ⟨ht, u, hu, hs⟩
      · rw [ho2]
        change (o2 ||| (o1 &&& w.aux)).testBit t = true ∨ ((o1 ||| w.aux).testBit t = true ∧ _) ∨ _ ↔ _
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨h1, ht, hs⟩) | ⟨(h1 | ⟨ht, hsw⟩), ht', u, hu, hsu⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, ht, w, by simp, hs⟩)
          · exact Or.inr (Or.inl ⟨h1, ht', u, by simp [hu], hsu⟩)
          · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
            exact Or.inr (Or.inr ⟨ht, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
          · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨h1, ht, hs⟩)
            · exact Or.inr (Or.inl ⟨Or.inl h1, ht, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with e1 | hu1'
            · subst e1
              rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact absurd rfl hne
              · exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs1⟩, ht, u2, hu2', hs2⟩)
            · rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs2⟩, ht, u1, hu1', hs1⟩)
              · exact Or.inr (Or.inr ⟨ht, u1, hu1', u2, hu2', hne, hs1, hs2⟩)

def UfsOkF (tm fm : ℕ) (S : Finset ℕ) (Fset : Set ℕ) (ufs : List UF) : Prop :=
  (∀ u ∈ ufs, ∃ f, f ∈ Fset ∧ fm.testBit f = true ∧ u.tb = 1 <<< f ∧
    ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f) ∧
  (∀ f ∈ Fset, ∀ w ∈ S, ∀ t, tm.testBit t = true → Uq S w t f →
    ∃ u ∈ ufs, u.tb = 1 <<< f ∧ u.uf.testBit t = true)

lemma buildUfsF_spec {tm fm : ℕ} {v : List W} {S : Finset ℕ}
    (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = auxOf true tm w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
    ∀ (fBits : List ℕ) (F0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
    (∀ b ∈ fBits, ∃ f, fm.testBit f = true ∧ b = 1 <<< f) →
    UfsOkF tm fm S F0 acc →
    ∃ ufs, buildUfsF tm fBits v acc k = k ufs ∧
      UfsOkF tm fm S (F0 ∪ {f | (1 <<< f) ∈ fBits}) ufs := by
  intro fBits
  induction fBits with
  | nil => intro F0 acc k _ hacc; exact ⟨acc, rfl, by simpa using hacc⟩
  | cons fb rest ih =>
    intro F0 acc k hbits hacc
    obtain ⟨f, hf, rfl⟩ := hbits fb (by simp)
    have hstep : buildUfsF tm ((1 <<< f) :: rest) v acc k = scanF (1 <<< f) v 0 0 (fun o1 o2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor tm o2) fun ut =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsF tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
            (buildUfsF tm rest v acc k)
            (Nat.beq ut 0))
        (Nat.beq o1 tm)) := rfl
    obtain ⟨o1', o2', hsc, ho1, ho2⟩ := scanF_spec tm f v haux hrep.1 0 0 (fun o1 o2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor tm o2) fun ut =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsF tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
            (buildUfsF tm rest v acc k)
            (Nat.beq ut 0))
        (Nat.beq o1 tm))
    simp only [hstep, hsc]
    have ho1_eq : o1' = tm := by
      apply Nat.eq_of_testBit_eq; intro t
      cases ht : tm.testBit t
      · cases h : o1'.testBit t
        · rfl
        · have := (ho1 t).1 h; simp [ht] at this
      · apply (ho1 t).2; right; refine ⟨ht, ?_⟩
        obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
        obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
        exact ⟨w, hw, hsep⟩
    have hbeq : Nat.beq o1' tm = true := ho1_eq ▸ Nat.beq_refl tm
    rw [bR, hbeq, Bool.cond_true, st_eq, bR]
    set ut := Nat.xor tm o2' with hut
    have hut_bit : ∀ t, ut.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f := by
      intro t
      have ho2' : o2'.testBit t = true ↔ tm.testBit t = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
        rw [ho2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
          exact ⟨ht, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
        · rintro ⟨ht, x1, hx1, x2, hx2, hne, hs1, hs2⟩
          obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
          obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
          exact ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
      change (tm ^^^ o2').testBit t = true ↔ _
      rw [Nat.testBit_xor]
      cases ht : tm.testBit t
      · simp only [Bool.false_xor]
        constructor
        · intro h; exact absurd ((ho2'.1 h).1) (by simp [ht])
        · rintro ⟨h, _⟩; exact absurd h (by simp)
      · simp only [Bool.true_xor, Bool.not_eq_true']
        constructor
        · intro h
          refine ⟨trivial, ?_⟩
          obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
          refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
          have : o2'.testBit t = true := ho2'.2 ⟨ht, x, hxS, w, hwS, hne, hsx, hsw⟩
          rw [this] at h; simp at h
        · rintro ⟨_, w, hwS, huq⟩
          cases h : o2'.testBit t
          · rfl
          · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := ho2'.1 h
            by_cases e1 : x1 = w
            · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
            · exact absurd hs1 (huq.2 x1 hx1 e1)
    have hrest_bits : ∀ b ∈ rest, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => hbits b (by simp [hb])
    have hunion : (F0 ∪ {f}) ∪ {f' | (1 <<< f') ∈ rest} = F0 ∪ {f' | (1 <<< f') ∈ (1 <<< f) :: rest} := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
        constructor
        · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        · rintro rfl; rfl
      rw [inj_shl]; tauto
    cases h0 : Nat.beq ut 0 with
    | true =>
      have hut0 : ut = 0 := Nat.eq_of_beq_eq_true h0
      simp only [Bool.cond_true]
      have hacc' : UfsOkF tm fm S (F0 ∪ {f}) acc := by
        refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
        · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
          exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
        · rcases hf' with hf0 | rfl
          · exact hacc.2 f' hf0 w hw t ht huq
          · have := (hut_bit t).2 ⟨ht, w, hw, huq⟩
            rw [hut0, Nat.zero_testBit] at this; simp at this
      obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) acc k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩
    | false =>
      simp only [Bool.cond_false]
      have hacc' : UfsOkF tm fm S (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) := by
        refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨f, Or.inr rfl, hf, rfl, hut_bit⟩
          · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
            exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
        · rcases hf' with hf0 | rfl
          · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 f' hf0 w hw t ht huq
            exact ⟨u, by simp [hu], htb, hbit⟩
          · exact ⟨⟨1 <<< f', ut⟩, List.mem_cons_self, rfl, (hut_bit t).2 ⟨ht, w, hw, huq⟩⟩
      obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩

lemma wireXYF_spec {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
    (haux : w.aux = auxOf true tm w.tt) :
    ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
    (∀ u ∈ ufs, ∃ f, fm.testBit f = true ∧ u.tb = 1 <<< f ∧
      ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f) →
    ∃ x' y', wireXYF w.tt w.aux ufs x y k = k x' y' ∧
      (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, ∃ f, u.tb = 1 <<< f ∧ u.uf.testBit t = true ∧ Sep w.tt t f) ∧
      (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< f ∧ ∃ t, u.uf.testBit t = true ∧ Sep w.tt t f) := by
  intro ufs
  induction ufs with
  | nil => intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
  | cons u us ih =>
    intro x y k hufs
    obtain ⟨fu, hfu, hufb, huspec⟩ := hufs u (by simp)
    have hstep : wireXYF w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
      (wireXYF w.tt w.aux us x y k)
      (st (Nat.land u.uf w.aux) fun uniq =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => wireXYF w.tt w.aux us x' y' k)
          (wireXYF w.tt w.aux us x y k)
          (Nat.beq uniq 0))
      (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
    simp only [hstep, bR, hufb, nat_beq_land_shl_zero]
    have hrest : ∀ u' ∈ us, ∃ f, fm.testBit f = true ∧ u'.tb = 1 <<< f ∧
        ∀ t, u'.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    cases hwf : w.tt.testBit fu with
    | true =>
      simp only [Bool.not_true, Bool.cond_false]
      obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
      refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
      · rw [hx]; constructor
        · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
        · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
            · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
      · rw [hy]; constructor
        · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
        · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
            · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
    | false =>
      simp only [Bool.not_false, Bool.cond_true, st_eq]
      set uniq := Nat.land u.uf w.aux
      have huniq_bit : ∀ t, uniq.testBit t = true ↔ u.uf.testBit t = true ∧ Sep w.tt t fu := by
        intro t; change (u.uf &&& w.aux).testBit t = true ↔ _
        rw [Nat.testBit_and, haux, auxOf_true_bit]
        simp only [Bool.and_eq_true, Sep, hwf, and_true]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (huspec t).1 h1 |>.1⟩
      cases h0 : Nat.beq uniq 0 with
      | true =>
        have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
        simp only [Bool.cond_true]
        obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; constructor
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'
                have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
        · rw [hy]; constructor
          · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
          · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'
                have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
      | false =>
        have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
        have hexT : ∃ t, uniq.testBit t = true := by
          by_contra hc; push Not at hc
          apply hne0; apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.zero_testBit]; cases h : uniq.testBit t
          · rfl
          · exact absurd h (hc t)
        simp only [Bool.cond_false]
        obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x uniq) (Nat.lor y (1 <<< fu)) k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; change (x ||| uniq).testBit t = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
          constructor
          · rintro ((h | ⟨hut, hsep⟩) | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, by simp, fu, hufb, hut, hsep⟩
            · exact Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'; exact Or.inl (Or.inr ⟨hut, hsep⟩)
              · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
        · rw [hy]; change (y ||| (1 <<< fu)).testBit f = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl, decide_eq_true_eq]
          constructor
          · rintro ((h | rfl) | ⟨u', hu', hfb', hsep⟩)
            · exact Or.inl h
            · obtain ⟨t, ht⟩ := hexT
              exact Or.inr ⟨u, by simp, hufb, t, (huniq_bit t).1 ht⟩
            · exact Or.inr ⟨u', by simp [hu'], hfb', hsep⟩
          · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; exact Or.inl (Or.inr hfb'.symm)
              · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩

lemma mkXsT_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
    (hufs : UfsOkT tm fm S {t | tm.testBit t = true} ufs) :
    ∀ (v : List W) (k : List X → Bool),
    (∀ w ∈ v, w.tt ∈ S ∧ w.aux = auxOf false fm w.tt) →
    ∃ xs, mkXsT ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsT ufs (w :: ws) k = wireXYT w.tt w.aux ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYT_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
      obtain ⟨t, _, htm, htb, hsp⟩ := hufs.1 u hu; exact ⟨t, htm, htb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · constructor
      · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, htb, f, huf, hsep⟩
          obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
          rw [htb', inj_shl] at htb; subst htb
          obtain ⟨hf, hz⟩ := (hsp f).1 huf
          exact ⟨f, ⟨htm', hf⟩, huniq_w hz hsep⟩
        · rintro ⟨f, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
          exact ⟨u, hu, htb, f, huf, huq.1⟩
      · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, t, htb, huf, hsep⟩
          obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
          rw [htb', inj_shl] at htb; subst htb
          obtain ⟨hf, hz⟩ := (hsp f).1 huf
          exact ⟨t', ⟨htm', hf⟩, huniq_w hz hsep⟩
        · rintro ⟨t, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
          exact ⟨u, hu, t, htb, huf, huq.1⟩
    · exact hok a ha

lemma mkXsF_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
    (hufs : UfsOkF tm fm S {f | fm.testBit f = true} ufs) :
    ∀ (v : List W) (k : List X → Bool),
    (∀ w ∈ v, w.tt ∈ S ∧ w.aux = auxOf true tm w.tt) →
    ∃ xs, mkXsF ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsF ufs (w :: ws) k = wireXYF w.tt w.aux ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYF_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
      obtain ⟨f, _, hfm, hfb, hsp⟩ := hufs.1 u hu; exact ⟨f, hfm, hfb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · constructor
      · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, f, hfb, hut, hsep⟩
          obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
          rw [hfb', inj_shl] at hfb; subst hfb
          obtain ⟨ht, hz⟩ := (hsp t).1 hut
          exact ⟨f', ⟨ht, hfm'⟩, huniq_w hz hsep⟩
        · rintro ⟨f, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
          exact ⟨u, hu, f, hfb, hut, huq.1⟩
      · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, hfb, t, hut, hsep⟩
          obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
          rw [hfb', inj_shl] at hfb; subst hfb
          obtain ⟨ht, hz⟩ := (hsp t).1 hut
          exact ⟨t, ⟨ht, hfm'⟩, huniq_w hz hsep⟩
        · rintro ⟨t, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
          exact ⟨u, hu, hfb, t, hut, huq.1⟩
    · exact hok a ha

lemma withXs_spec {mz tm fm : ℕ} (hmz : mz < 2 ^ NCELLS) (htm_eq : tm = Nat.land T mz)
    (hfm_eq : fm = Nat.xor mz tm) (mode : Bool)
    {v : List W} {S : Finset ℕ} (hrep : Rep v S)
    (haux : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) (k : List X → Bool) :
    ∃ xs, withXs mode (bif mode then tm else fm) (bif mode then mkBits fm else mkBits tm) v k = k xs ∧
      xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  have htm_lt : tm < 2 ^ NCELLS := by rw [htm_eq]; exact lt_of_le_of_lt Nat.and_le_right hmz
  have hfm_lt : fm < 2 ^ NCELLS := by
    rw [hfm_eq]; exact Nat.xor_lt_two_pow hmz htm_lt
  cases mode with
  | false =>
    simp only [withXs, Bool.cond_false]
    have hbits : ∀ b ∈ mkBits tm, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => by
      obtain ⟨t, _, ht, rfl⟩ := (mkBits_spec tm b).1 hb; exact ⟨t, ht, rfl⟩
    have hset : ∅ ∪ {t | (1 <<< t) ∈ mkBits tm} = {t | tm.testBit t = true} := by
      ext t; simp only [Set.empty_union, Set.mem_ofPred_eq, mkBits_spec tm]
      constructor
      · rintro ⟨i, _, hi, he⟩
        have : t = i := by
          have := congrArg (fun n => n.testBit t) he
          rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        exact this ▸ hi
      · intro ht; exact ⟨t, testBit_lt_of_lt htm_lt ht, ht, rfl⟩
    have haux' : ∀ w ∈ v, w.aux = auxOf false fm w.tt := haux
    obtain ⟨ufs, hbu, hok⟩ := buildUfsT_spec hrep haux' hcov (mkBits tm) ∅ [] (fun ufs => mkXsT ufs v k) hbits ⟨by simp, by simp⟩
    simp only [hbu]; rw [hset] at hok
    exact mkXsT_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩
  | true =>
    simp only [withXs, Bool.cond_true]
    have hbits : ∀ b ∈ mkBits fm, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => by
      obtain ⟨f, _, hf, rfl⟩ := (mkBits_spec fm b).1 hb; exact ⟨f, hf, rfl⟩
    have hset : ∅ ∪ {f | (1 <<< f) ∈ mkBits fm} = {f | fm.testBit f = true} := by
      ext f; simp only [Set.empty_union, Set.mem_ofPred_eq, mkBits_spec fm]
      constructor
      · rintro ⟨i, _, hi, he⟩
        have : f = i := by
          have := congrArg (fun n => n.testBit f) he
          rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        exact this ▸ hi
      · intro hf; exact ⟨f, testBit_lt_of_lt hfm_lt hf, hf, rfl⟩
    have haux' : ∀ w ∈ v, w.aux = auxOf true tm w.tt := haux
    obtain ⟨ufs, hbu, hok⟩ := buildUfsF_spec hrep haux' hcov (mkBits fm) ∅ [] (fun ufs => mkXsF ufs v k) hbits ⟨by simp, by simp⟩
    simp only [hbu]; rw [hset] at hok
    exact mkXsF_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩

lemma hit_ht {tm fm : ℕ} {S : Finset ℕ} {a b : X}
    (ha : XOk tm fm S a) (hb : XOk tm fm S b) (h : hit a b = true) : Ht tm fm S a.w.tt b.w.tt := by
  unfold hit at h; rw [bR, bR] at h
  cases hx : Nat.beq (Nat.land a.x b.x) 0
  · rw [hx, Bool.cond_false] at h
    cases hy : Nat.beq (Nat.land a.y b.y) 0
    · have hnx : a.x &&& b.x ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hx; simp at hx
      have hny : a.y &&& b.y ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hy; simp at hy
      have hexX : ∃ t, (a.x &&& b.x).testBit t = true := by
        by_contra hc; push Not at hc; apply hnx; apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.zero_testBit]; cases h' : (a.x &&& b.x).testBit t
        · rfl
        · exact absurd h' (hc t)
      have hexY : ∃ f, (a.y &&& b.y).testBit f = true := by
        by_contra hc; push Not at hc; apply hny; apply Nat.eq_of_testBit_eq; intro f
        rw [Nat.zero_testBit]; cases h' : (a.y &&& b.y).testBit f
        · rfl
        · exact absurd h' (hc f)
      obtain ⟨t, ht⟩ := hexX; rw [Nat.testBit_and, Bool.and_eq_true] at ht
      obtain ⟨f1, tf1, u1⟩ := (ha.1 t).1 ht.1
      obtain ⟨f2, tf2, u2⟩ := (hb.1 t).1 ht.2
      obtain ⟨f, hf⟩ := hexY; rw [Nat.testBit_and, Bool.and_eq_true] at hf
      obtain ⟨t1, tf3, u3⟩ := (ha.2 f).1 hf.1
      obtain ⟨t2, tf4, u4⟩ := (hb.2 f).1 hf.2
      exact ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩
    · rw [hy] at h; simp at h
  · rw [hx] at h; simp at h

lemma hit_comm (a b : X) : hit a b = hit b a := by
  unfold hit; simp only [nl, Nat.and_comm]

lemma hit_refl {tm fm : ℕ} {S : Finset ℕ} {a : X} (ha : XOk tm fm S a) (hne : a.x ≠ 0) : hit a a = true := by
  have hexX : ∃ t, a.x.testBit t = true := by
    by_contra hc; push Not at hc; apply hne; apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.zero_testBit]; cases h : a.x.testBit t
    · rfl
    · exact absurd h (hc t)
  obtain ⟨t, ht⟩ := hexX
  obtain ⟨f, tf, hu⟩ := (ha.1 t).1 ht
  have hf : a.y.testBit f = true := (ha.2 f).2 ⟨t, tf, hu⟩
  have hny : a.y ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hf; simp at hf
  have hx0 : Nat.beq (Nat.land a.x a.x) 0 = false := by
    cases h : Nat.beq (Nat.land a.x a.x) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h; change a.x &&& a.x = 0 at this; rw [Nat.and_self] at this; exact absurd this hne
  have hy0 : Nat.beq (Nat.land a.y a.y) 0 = false := by
    cases h : Nat.beq (Nat.land a.y a.y) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h; change a.y &&& a.y = 0 at this; rw [Nat.and_self] at this; exact absurd this hny
  unfold hit; rw [bR, bR, hx0, hy0]; rfl

lemma hits_false {f : X} {m : List X} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = false
    rw [bR, h e (by simp), Bool.cond_false]
    exact ih fun e' he' => h e' (by simp [he'])

lemma hits_eq_true {f : X} {m : List X} : hits f m = true ↔ ∃ e ∈ m, hit f e = true := by
  induction m with
  | nil => simp [hits]
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = true ↔ _
    rw [bR]
    cases h : hit f e <;> simp [ih, h]

lemma rect_false {xs : List X} : ∀ {m : List X},
    xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = false) →
    (∀ a ∈ xs, a.x ≠ 0 → ∀ e ∈ m, hit a e = false) → rect xs m = false := by
  induction xs with
  | nil => intros; rfl
  | cons f xs ih =>
    intro m hp hm
    rw [List.pairwise_cons] at hp
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rect xs (f :: m)) true (hits f m))
      (rect xs m) (Nat.beq f.x 0)) = false
    rw [bR]
    cases h0 : Nat.beq f.x 0 with
    | true => exact ih hp.2 fun a ha => hm a (by simp [ha])
    | false =>
      have hne : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      simp only [Bool.cond_false, hits_false (hm f (by simp) hne)]
      refine ih hp.2 fun a ha ha0 e he => ?_
      rcases List.mem_cons.1 he with rfl | he
      · exact hp.1 a ha hne ha0
      · exact hm a (by simp [ha]) ha0 e he

lemma appX_mem {x y : List X} {e : X} : e ∈ appX x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [appX]
  | cons a x ih => change e ∈ a :: appX x y ↔ _; simp only [List.mem_cons, ih, or_assoc]

lemma nodup_map_inj {α β : Type} {f : α → β} {L : List α} (h : (L.map f).Nodup) :
    ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro a ha b hb he
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exfalso; exact h.1 (List.mem_map.2 ⟨b, hb', he.symm⟩)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exfalso; exact h.1 (List.mem_map.2 ⟨a, ha', he⟩)
      · exact ih h.2 a ha' b hb' he

lemma appX_nodup {x y : List X} (hx : x.Nodup) (hy : y.Nodup) (hd : ∀ e ∈ x, e ∉ y) : (appX x y).Nodup := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    rw [List.nodup_cons] at hx
    change (a :: appX x y).Nodup
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hx.2 (fun e he => hd e (by simp [he]))⟩
    rcases appX_mem.1 hmem with h1 | h2
    · exact hx.1 h1
    · exact hd a (by simp) h2

lemma le1_false {xs : List X} (h : le1 xs = false) : ∃ a b r, xs = a :: b :: r := by
  cases xs with
  | nil => simp [le1] at h
  | cons a t =>
    cases t with
    | nil => simp [le1] at h
    | cons b r => exact ⟨a, b, r, rfl⟩

def CmOk (r : List X) (col : ℕ → ℕ) (c : Cm) : Prop :=
  (∃ κ ≤ 1, (∀ e ∈ c.a, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ) ∧ (∀ e ∈ c.b, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - κ)) ∧
  ((c.b = [] → ∃ x, c.a = [x]) ∧ (c.b ≠ [] → (∀ e ∈ c.a, ∃ e' ∈ c.b, hit e e' = true) ∧ (∀ e' ∈ c.b, ∃ e ∈ c.a, hit e e' = true))) ∧
  c.a.Nodup ∧ c.b.Nodup

def CmDisj (cs : List Cm) : Prop :=
  cs.Pairwise (fun c1 c2 => ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false)

def TwoDisjEdges (r : List X) : Prop :=
  ∃ w1 w2 w3 w4, w1 ∈ r ∧ w2 ∈ r ∧ w3 ∈ r ∧ w4 ∈ r ∧
    w1.x ≠ 0 ∧ w2.x ≠ 0 ∧ w3.x ≠ 0 ∧ w4.x ≠ 0 ∧
    hit w1 w2 = true ∧ hit w3 w4 = true ∧
    w1.w.tt ≠ w2.w.tt ∧ w3.w.tt ≠ w4.w.tt ∧
    w1.w.tt ≠ w3.w.tt ∧ w1.w.tt ≠ w4.w.tt ∧ w2.w.tt ≠ w3.w.tt ∧ w2.w.tt ≠ w4.w.tt

lemma starCm_false {r : List X} {col : ℕ → ℕ}
    (hinj : ∀ e1 ∈ r, ∀ e2 ∈ r, e1.w.tt = e2.w.tt → e1 = e2)
    (hrefl : ∀ e ∈ r, e.x ≠ 0 → hit e e = true) :
    ∀ {cs : List Cm} {seen : Bool},
      (∀ c ∈ cs, CmOk r col c) → CmDisj cs →
      (seen = true → ∃ w1 w2, w1 ∈ r ∧ w2 ∈ r ∧ w1.x ≠ 0 ∧ w2.x ≠ 0 ∧
        hit w1 w2 = true ∧ w1.w.tt ≠ w2.w.tt ∧
        ∀ c ∈ cs, ∀ e ∈ c.a ++ c.b, hit w1 e = false ∧ hit w2 e = false) →
      starCm cs seen = false → TwoDisjEdges r := by
  intro cs
  induction cs with
  | nil => intro seen _ _ _ h; simp [starCm] at h
  | cons c cs ih =>
    intro seen hok hdisj hseen h
    have hc := hok c (by simp)
    have hcs : ∀ c' ∈ cs, CmOk r col c' := fun c' h' => hok c' (by simp [h'])
    rw [CmDisj, List.pairwise_cons] at hdisj
    have hspec : starCm (c :: cs) seen = match c.b with
        | [] => starCm cs seen
        | _ :: t => bif seen then false else bif le1 c.a then starCm cs true else match t with | [] => starCm cs true | _ :: _ => false := by
      rcases c with ⟨ca, cb⟩
      cases cb with
      | nil => rfl
      | cons b1 tb =>
        change (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (starCm cs true) (fun _ _ _ => false) tb)
            (starCm cs true) (le1 ca))
          false seen : Bool) = _
        rw [bR, bR]; cases tb <;> rfl
    rw [hspec] at h
    cases hb : c.b with
    | nil =>
      rw [hb] at h
      exact ih hcs hdisj.2 (fun hs => by
        obtain ⟨w1, w2, q1, q2, q3, q4, q5, q6, q7⟩ := hseen hs
        exact ⟨w1, w2, q1, q2, q3, q4, q5, q6, fun c' hc' => q7 c' (by simp [hc'])⟩) h
    | cons b1 tb =>
      rw [hb] at h
      have hcb_ne : c.b ≠ [] := by simp [hb]
      obtain ⟨⟨κ, hκ, hca, hcb⟩, ⟨_, hconn⟩, hnda, hndb⟩ := hc
      obtain ⟨hconnA, hconnB⟩ := hconn hcb_ne
      have hne_col : ∀ {w1 w2 : X}, col w1.w.tt = κ → col w2.w.tt = 1 - κ → w1.w.tt ≠ w2.w.tt :=
        fun c1 c2 e => by rw [e] at c1; omega
      have hne_f : ∀ {w1 w2 : X}, w1 ∈ r → w2 ∈ r → w1 ≠ w2 → w1.w.tt ≠ w2.w.tt :=
        fun {w1 w2} hw1 hw2 hne e => hne (hinj w1 hw1 w2 hw2 e)
      cases seen with
      | true =>
        obtain ⟨w1, w2, hw1, hw2, hx1, hx2, hh12, hne12, hdis⟩ := hseen rfl
        have hb1 : b1 ∈ c.b := by simp [hb]
        obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
        obtain ⟨hea_r, hea_x, hea_c⟩ := hca ea hea
        obtain ⟨hb1_r, hb1_x, hb1_c⟩ := hcb b1 hb1
        have hda := hdis c (by simp) ea (List.mem_append_left _ hea)
        have hdb := hdis c (by simp) b1 (List.mem_append_right _ hb1)
        have n13 : w1 ≠ ea := fun e => by rw [← e, hrefl w1 hw1 hx1] at hda; simp at hda
        have n14 : w1 ≠ b1 := fun e => by rw [← e, hrefl w1 hw1 hx1] at hdb; simp at hdb
        have n23 : w2 ≠ ea := fun e => by rw [← e, hrefl w2 hw2 hx2] at hda; simp at hda
        have n24 : w2 ≠ b1 := fun e => by rw [← e, hrefl w2 hw2 hx2] at hdb; simp at hdb
        exact ⟨w1, w2, ea, b1, hw1, hw2, hea_r, hb1_r, hx1, hx2, hea_x, hb1_x, hh12, hhe,
          hne12, hne_col hea_c hb1_c, hne_f hw1 hea_r n13, hne_f hw1 hb1_r n14,
          hne_f hw2 hea_r n23, hne_f hw2 hb1_r n24⟩
      | false =>
        simp only [Bool.cond_false] at h
        have rec_seen : starCm cs true = false → TwoDisjEdges r := fun hst => by
          refine ih hcs hdisj.2 (fun _ => ?_) hst
          have hb1 : b1 ∈ c.b := by simp [hb]
          obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
          obtain ⟨hea_r, hea_x, hea_c⟩ := hca ea hea
          obtain ⟨hb1_r, hb1_x, hb1_c⟩ := hcb b1 hb1
          exact ⟨ea, b1, hea_r, hb1_r, hea_x, hb1_x, hhe, hne_col hea_c hb1_c, fun c' hc' e he =>
            ⟨hdisj.1 c' hc' ea (List.mem_append_left _ hea) e he,
             hdisj.1 c' hc' b1 (List.mem_append_right _ hb1) e he⟩⟩
        cases hla : le1 c.a with
        | true => rw [hla, Bool.cond_true] at h; exact rec_seen h
        | false =>
          rw [hla, Bool.cond_false] at h
          cases tb with
          | nil => exact rec_seen h
          | cons b2 tb2 =>
            obtain ⟨a1, a2, ta, ha_eq⟩ := le1_false hla
            have ha1 : a1 ∈ c.a := by simp [ha_eq]
            have ha2 : a2 ∈ c.a := by simp [ha_eq]
            have hne_a : a1 ≠ a2 := by rw [ha_eq, List.nodup_cons] at hnda; intro e; exact hnda.1 (by simp [e])
            have hb1 : b1 ∈ c.b := by simp [hb]
            have hb2 : b2 ∈ c.b := by simp [hb]
            have hne_b : b1 ≠ b2 := by rw [hb, List.nodup_cons] at hndb; intro e; exact hndb.1 (by simp [e])
            obtain ⟨y1, hy1, h1⟩ := hconnA a1 ha1
            obtain ⟨y2, hy2, h2⟩ := hconnA a2 ha2
            have mkPair : ∀ {p1 p2 q1 q2 : X}, p1 ∈ c.a → p2 ∈ c.a → q1 ∈ c.b → q2 ∈ c.b →
                p1 ≠ p2 → q1 ≠ q2 → hit p1 q1 = true → hit p2 q2 = true → TwoDisjEdges r := by
              intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hnp hnq hh1 hh2
              obtain ⟨r1, x1, c1⟩ := hca p1 hp1
              obtain ⟨r2, x2, c2⟩ := hcb q1 hq1
              obtain ⟨r3, x3, c3⟩ := hca p2 hp2
              obtain ⟨r4, x4, c4⟩ := hcb q2 hq2
              exact ⟨p1, q1, p2, q2, r1, r2, r3, r4, x1, x2, x3, x4, hh1, hh2,
                hne_col c1 c2, hne_col c3 c4, hne_f r1 r3 hnp, hne_col c1 c4,
                (hne_col c3 c2).symm, hne_f r2 r4 hnq⟩
            by_cases hy12 : y1 = y2
            · obtain ⟨y3, hy3, hne_y13⟩ : ∃ y3 ∈ c.b, y1 ≠ y3 := by
                by_cases e : y1 = b1
                · exact ⟨b2, hb2, by rw [e]; exact hne_b⟩
                · exact ⟨b1, hb1, e⟩
              obtain ⟨x3, hx3, h3⟩ := hconnB y3 hy3
              by_cases hx13 : a1 = x3
              · subst hx13; exact mkPair ha1 ha2 hy3 hy2 hne_a (by rw [← hy12]; exact hne_y13.symm) h3 h2
              · exact mkPair ha1 hx3 hy1 hy3 hx13 hne_y13 h1 h3
            · exact mkPair ha1 ha2 hy1 hy2 hne_a hy12 h1 h2

lemma bipStar_sound {col : ℕ → ℕ} :
    ∀ (xs r : List X) (cs : List Cm),
      (∀ w ∈ xs, col w.w.tt ≤ 1) →
      (∀ e1 ∈ xs ++ r, ∀ e2 ∈ xs ++ r, e1.w.tt = e2.w.tt → e1 = e2) →
      (∀ e ∈ xs ++ r, e.x ≠ 0 → hit e e = true) →
      (∀ c ∈ cs, CmOk r col c) → CmDisj cs →
      (∀ w ∈ xs, ∀ w' ∈ r, w.x ≠ 0 → w'.x ≠ 0 → hit w w' = true → col w.w.tt ≠ col w'.w.tt) →
      xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b.w.tt ≠ col a.w.tt) →
      ∃ y, (∀ F : ℕ → Bool, bipStar xs F cs = F y) ∧ (y = 0 ∨ (y = 1 ∧ TwoDisjEdges (xs ++ r))) := by
  intro xs
  induction xs with
  | nil =>
    intro r cs _ hinj hrefl hcs hcsd _ _
    cases hst : starCm cs false with
    | true => exact ⟨0, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 0; rw [hst], Or.inl rfl⟩
    | false =>
      refine ⟨1, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 1; rw [hst], Or.inr ⟨rfl, ?_⟩⟩
      exact starCm_false (r := r) (col := col) (fun e1 h1 e2 h2 => hinj e1 h1 e2 h2) (fun e he => hrefl e he) hcs hcsd (by simp) hst
  | cons f xs ih =>
    intro r cs h1 hinj hrefl h2 h2d h3 h4
    rw [List.pairwise_cons] at h4
    have hinj' : ∀ e1 ∈ xs ++ (f :: r), ∀ e2 ∈ xs ++ (f :: r), e1.w.tt = e2.w.tt → e1 = e2 := by
      intro e1 he1 e2 he2
      have m1 : e1 ∈ (f :: xs) ++ r := List.perm_middle.subset he1
      have m2 : e2 ∈ (f :: xs) ++ r := List.perm_middle.subset he2
      exact hinj e1 m1 e2 m2
    have hrefl' : ∀ e ∈ xs ++ (f :: r), e.x ≠ 0 → hit e e = true := by
      intro e he; exact hrefl e (List.perm_middle.subset he)
    have lift2 : TwoDisjEdges (xs ++ (f :: r)) → TwoDisjEdges ((f :: xs) ++ r) := by
      rintro ⟨w1, w2, w3, w4, q1, q2, q3, q4, rest⟩
      have mv : ∀ x, x ∈ xs ++ (f :: r) → x ∈ (f :: xs) ++ r := fun x hx => List.perm_middle.subset hx
      exact ⟨w1, w2, w3, w4, mv _ q1, mv _ q2, mv _ q3, mv _ q4, rest⟩
    have hf1 : col f.w.tt ≤ 1 := h1 f (by simp)
    cases h0 : Nat.beq f.x 0 with
    | true =>
      have hfx0 : f.x = 0 := Nat.eq_of_beq_eq_true h0
      have eqF : ∀ F : ℕ → Bool, bipStar (f :: xs) F cs = bipStar xs F cs := fun F => by
        change (Bool.rec (motive := fun _ => Bool) (joinP (bipStar xs F) f cs [f] [] []) (bipStar xs F cs) (Nat.beq f.x 0)) = _
        rw [h0]
      have liftC : ∀ c ∈ cs, CmOk (f :: r) col c := fun c hc => by
        obtain ⟨⟨κ, hκ, ha, hb⟩, hrest⟩ := h2 c hc
        exact ⟨⟨κ, hκ, fun e he => by obtain ⟨q1, q2, q3⟩ := ha e he; exact ⟨by simp [q1], q2, q3⟩,
                      fun e he => by obtain ⟨q1, q2, q3⟩ := hb e he; exact ⟨by simp [q1], q2, q3⟩⟩, hrest⟩
      obtain ⟨y, hyF, hy2⟩ := ih (f :: r) cs (fun x hx => h1 x (by simp [hx])) hinj' hrefl' liftC h2d (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · intro _ hfx; exact absurd hfx0 hfx
        · exact h3 x (by simp [hx]) w' hw') h4.2
      exact ⟨y, fun F => by rw [eqF, hyF], hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
    | false =>
      have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      have hex : ∃ cs', (∀ F : ℕ → Bool, joinP (bipStar xs F) f cs [f] [] [] = bipStar xs F cs') ∧
          (∀ c ∈ cs', CmOk (f :: r) col c) ∧ CmDisj cs' := by
        have hstep : ∀ (cs0 : List Cm) (S O : List X) (Q : List Cm),
            (∀ c ∈ cs0, CmOk r col c) → CmDisj cs0 →
            (∀ c ∈ Q, CmOk (f :: r) col c) → CmDisj Q →
            (∀ c1 ∈ cs0, ∀ c2 ∈ Q, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false) →
            (∀ e ∈ S, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = col f.w.tt) →
            (∀ e ∈ O, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - col f.w.tt) →
            S.Nodup → O.Nodup → f ∈ S →
            (O = [] → S = [f]) →
            (O ≠ [] → (∀ e ∈ S, ∃ e' ∈ O, hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S, hit e e' = true)) →
            (∀ c ∈ cs0, ∀ e1 ∈ c.a ++ c.b, (∀ e2 ∈ O, hit e1 e2 = false) ∧ (∀ e2 ∈ S, e2 ≠ f → hit e1 e2 = false)) →
            (∀ c ∈ Q, ∀ e1 ∈ c.a ++ c.b, ∀ e2 ∈ S ++ O, hit e1 e2 = false) →
            ∃ cs', (∀ k : List Cm → Bool, joinP k f cs0 S O Q = k cs') ∧ (∀ c ∈ cs', CmOk (f :: r) col c) ∧ CmDisj cs' := by
          intro cs0
          induction cs0 with
          | nil =>
            intro S O Q _ _ hQ hQd _ hS hO hSnd hOnd hfS hO0 hO1 _ hQSO
            refine ⟨⟨S, O⟩ :: Q, fun _ => rfl, ?_, ?_⟩
            · intro c hc; simp only [List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact ⟨⟨col f.w.tt, hf1, hS, hO⟩, ⟨fun h0' => ⟨f, hO0 h0'⟩, hO1⟩, hSnd, hOnd⟩
              · exact hQ c hc
            · rw [CmDisj, List.pairwise_cons]
              exact ⟨fun c2 hc2 e1 he1 e2 he2 => by rw [hit_comm]; exact hQSO c2 hc2 e2 he2 e1 he1, hQd⟩
          | cons c cs0 ih0 =>
            intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO
            have hc := hcs0 c (by simp)
            have hcs' : ∀ c' ∈ cs0, CmOk r col c' := fun c' h' => hcs0 c' (by simp [h'])
            rw [CmDisj, List.pairwise_cons] at hcsd0
            obtain ⟨⟨κ, hκ, ha, hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩ := hc
            have hA : hits f c.a = true → κ = 1 - col f.w.tt := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := ha x hx
              have := h3 f (by simp) x xr hfx xx hhx; omega
            have hB : hits f c.b = true → κ = col f.w.tt := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := hb x hx
              have := h3 f (by simp) x xr hfx xx hhx; omega
            have up : ∀ {κ' : ℕ} {L : List X}, (∀ e ∈ L, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ') → ∀ e ∈ L, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = κ' := by
              intro κ' L h e he; obtain ⟨q1, q2, q3⟩ := h e he; exact ⟨by simp [q1], q2, q3⟩
            have hc_refl : ∀ e ∈ c.a ++ c.b, hit e e = true := by
              intro e he; rw [List.mem_append] at he
              rcases he with ha' | hb'
              · obtain ⟨er, ex, _⟩ := ha e ha'; exact hrefl e (by simp [er]) ex
              · obtain ⟨er, ex, _⟩ := hb e hb'; exact hrefl e (by simp [er]) ex
            have hcs_so : ∀ c' ∈ cs0, ∀ e1 ∈ c'.a ++ c'.b, ∀ e2 ∈ c.a ++ c.b, hit e1 e2 = false := fun c' hc' e1 he1 e2 he2 => by
              rw [hit_comm]; exact hcsd0.1 c' hc' e2 he2 e1 he1
            have hdisjO : ∀ e ∈ c.a ++ c.b, e ∉ O := fun e he hm => by
              have := (hcsSO c (by simp) e he).1 e hm; rw [hc_refl e he] at this; simp at this
            have hnohit_mem : ∀ {L : List X}, hits f L = false → ∀ e ∈ L, hit f e = false := by
              intro L hnh e he
              cases h' : hit f e
              · rfl
              · exfalso; have := hits_eq_true.2 ⟨e, he, h'⟩; rw [this] at hnh; simp at hnh
            have hdisjS_of_nohit : ∀ {L : List X}, (∀ e ∈ L, e ∈ c.a ++ c.b) → hits f L = false → ∀ e ∈ L, e ∉ S := by
              intro L hsub hnh e he hm
              by_cases hef : e = f
              · subst hef; have := hnohit_mem hnh e he; rw [hc_refl e (hsub e he)] at this; simp at this
              · have := (hcsSO c (by simp) e (hsub e he)).2 e hm hef; rw [hc_refl e (hsub e he)] at this; simp at this
            have hconn_old : ∀ {S' O' : List X}, (∀ e ∈ S, e ∈ S') → (∀ e ∈ O, e ∈ O') →
                (∃ e' ∈ O', hit f e' = true) →
                (∀ e ∈ S, ∃ e' ∈ O', hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S', hit e e' = true) := by
              intro S' O' hSS hOO hfO
              by_cases hO_eq : O = []
              · have hSf := hO0 hO_eq; subst hSf; subst hO_eq
                exact ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; exact hfO, by simp⟩
              · obtain ⟨c1, c2⟩ := hO1 hO_eq
                exact ⟨fun e he => by obtain ⟨e', he', hh'⟩ := c1 e he; exact ⟨e', hOO e' he', hh'⟩,
                       fun e' he' => by obtain ⟨e, he, hh'⟩ := c2 e' he'; exact ⟨e, hSS e he, hh'⟩⟩
            have stepEq : ∀ k : List Cm → Bool, joinP k f (c :: cs0) S O Q =
                bif hits f c.a then (bif hits f c.b then false else joinP k f cs0 (appX c.b S) (appX c.a O) Q)
                else (bif hits f c.b then joinP k f cs0 (appX c.a S) (appX c.b O) Q else joinP k f cs0 S O (c :: Q)) := fun k => by
              change (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 S O (c :: Q)) (joinP k f cs0 (appX c.a S) (appX c.b O) Q) (hits f c.b))
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 (appX c.b S) (appX c.a O) Q) false (hits f c.b)) (hits f c.a) : Bool) = _
              rw [bR, bR, bR]
            cases ha1 : hits f c.a with
            | true =>
              have k1 := hA ha1
              cases hb1 : hits f c.b with
              | true => have k2 := hB hb1; omega
              | false =>
                obtain ⟨a0, ha0, hfa0⟩ := hits_eq_true.1 ha1
                have hSnd' := appX_nodup hndb hSnd (hdisjS_of_nohit (fun e he => List.mem_append_right _ he) hb1)
                have hOnd' := appX_nodup hnda hOnd (fun e he => hdisjO e (List.mem_append_left _ he))
                have hO'ne : appX c.a O ≠ [] := fun e0 => by have hmem : a0 ∈ appX c.a O := appX_mem.2 (Or.inl ha0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (appX c.b S) (appX c.a O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hS e))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (appX_mem.2 (Or.inr hfS)) (fun h0' => absurd h0' hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => appX_mem.2 (Or.inr he)) (fun e he => appX_mem.2 (Or.inr he)) ⟨a0, appX_mem.2 (Or.inl ha0), hfa0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases appX_mem.1 he with h | h
                      · have hcne : c.b ≠ [] := fun e0 => by rw [e0] at h; simp at h
                        obtain ⟨e', he', hh'⟩ := (hcb1 hcne).2 e h
                        exact ⟨e', appX_mem.2 (Or.inl he'), by rw [hit_comm]; exact hh'⟩
                      · exact hSo e h
                    · rcases appX_mem.1 he' with h | h
                      · by_cases hcb0' : c.b = []
                        · obtain ⟨x, hx⟩ := hcb0 hcb0'; rw [hx, List.mem_singleton] at h ha0; subst h; subst ha0
                          exact ⟨f, appX_mem.2 (Or.inr hfS), hfa0⟩
                        · obtain ⟨e, he, hh'⟩ := (hcb1 hcb0').1 e' h
                          exact ⟨e, appX_mem.2 (Or.inl he), by rw [hit_comm]; exact hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases appX_mem.1 h with h' | h'
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h')
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h'))
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
            | false =>
              cases hb1 : hits f c.b with
              | true =>
                have k2 := hB hb1
                obtain ⟨b0, hb0, hfb0⟩ := hits_eq_true.1 hb1
                have hcne : c.b ≠ [] := fun e0 => by rw [e0] at hb0; simp at hb0
                have hSnd' := appX_nodup hnda hSnd (hdisjS_of_nohit (fun e he => List.mem_append_left _ he) ha1)
                have hOnd' := appX_nodup hndb hOnd (fun e he => hdisjO e (List.mem_append_right _ he))
                have hO'ne : appX c.b O ≠ [] := fun e0 => by have hmem : b0 ∈ appX c.b O := appX_mem.2 (Or.inl hb0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (appX c.a S) (appX c.b O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hS e))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (appX_mem.2 (Or.inr hfS)) (fun h0' => absurd h0' hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => appX_mem.2 (Or.inr he)) (fun e he => appX_mem.2 (Or.inr he)) ⟨b0, appX_mem.2 (Or.inl hb0), hfb0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases appX_mem.1 he with h | h
                      · obtain ⟨e', he', hh'⟩ := (hcb1 hcne).1 e h; exact ⟨e', appX_mem.2 (Or.inl he'), hh'⟩
                      · exact hSo e h
                    · rcases appX_mem.1 he' with h | h
                      · obtain ⟨e, he, hh'⟩ := (hcb1 hcne).2 e' h; exact ⟨e, appX_mem.2 (Or.inl he), hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases appX_mem.1 h with h' | h'
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h')
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h'))
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
              | false =>
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 S O (c :: Q) hcs' hcsd0.2
                  (fun c' hc' => (List.mem_cons.1 hc').elim (fun e => e ▸ ⟨⟨κ, hκ, up ha, up hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩) (hQ c'))
                  (by rw [CmDisj, List.pairwise_cons]; exact ⟨fun c2 hc2 => hcsQ c (by simp) c2 hc2, hQd⟩)
                  (fun c1 hc1 c2 hc2 => (List.mem_cons.1 hc2).elim (fun e => e ▸ hcs_so c1 hc1) (hcsQ c1 (by simp [hc1]) c2))
                  hS hO hSnd hOnd hfS hO0 hO1 (fun c' hc' => hcsSO c' (by simp [hc']))
                  (fun c' hc' e1 he1 e2 he2 => by
                    simp only [List.mem_cons] at hc'; rcases hc' with rfl | hc'
                    · rw [List.mem_append] at he2
                      rcases he2 with hS2 | hO2
                      · by_cases hef : e2 = f
                        · subst hef; rw [hit_comm, List.mem_append] at *; rcases he1 with ha' | hb'
                          · exact hnohit_mem ha1 e1 ha'
                          · exact hnohit_mem hb1 e1 hb'
                        · exact (hcsSO c' (by simp) e1 he1).2 e2 hS2 hef
                      · exact (hcsSO c' (by simp) e1 he1).1 e2 hO2
                    · exact hQSO c' hc' e1 he1 e2 he2)
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
        obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := hstep cs [f] [] [] h2 h2d (by simp) (by simp [CmDisj]) (by simp)
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨by simp, hfx, rfl⟩)
          (by simp) (List.nodup_singleton f) List.nodup_nil (by simp) (fun _ => rfl) (by simp)
          (fun _ _ _ _ => ⟨by simp, fun e2 he2 hne => by simp only [List.mem_singleton] at he2; exact absurd he2 hne⟩)
          (by simp)
        exact ⟨cs', fun F => hcs'eq (bipStar xs F), hcs'ok, hcs'd⟩
      obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := hex
      obtain ⟨y, hyF, hy2⟩ := ih (f :: r) cs' (fun x hx => h1 x (by simp [hx])) hinj' hrefl' hcs'ok hcs'd
        (fun x hx w' hw' => by
          simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
          · exact fun hxx _ hh' => h4.1 x hx hfx hxx hh'
          · exact h3 x (by simp [hx]) w' hw') h4.2
      refine ⟨y, fun F => ?_, hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
      change (Bool.rec (motive := fun _ => Bool) (joinP (bipStar xs F) f cs [f] [] []) (bipStar xs F cs) (Nat.beq f.x 0)) = F y
      rw [h0]; dsimp only; rw [hcs'eq, hyF]

lemma fltHitK_eq (f : X) (m : List X) : ∀ k, fltHitK f m k = k (m.filter (hit f)) := by
  induction m with
  | nil => intro k; rfl
  | cons e m ih =>
    intro k
    change (Bool.rec (motive := fun _ => Bool) (fltHitK f m k) (fltHitK f m (fun r => k (e :: r))) (hit f e)) = _
    rw [bR, ih, ih, List.filter_cons]
    cases hit f e <;> rfl

lemma anyE_false {m : List X} (hp : m.Pairwise (fun a b => hit a b = false)) : anyE m = false := by
  induction m with
  | nil => rfl
  | cons f t ih =>
    rw [List.pairwise_cons] at hp
    cases t with
    | nil => rfl
    | cons f1 t1 =>
      change (Bool.rec (motive := fun _ => Bool) (anyE (f1 :: t1)) true (hits f (f1 :: t1))) = false
      rw [bR, hits_false hp.1, Bool.cond_false]
      exact ih hp.2

lemma hasK3_false {col : X → ℕ} {c0 : ℕ} (hc0 : c0 < 3) :
    ∀ {m : List X},
      (∀ a ∈ m, col a < 3 ∧ col a ≠ c0) →
      m.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
      hasK3 m = false := by
  intro m
  induction m with
  | nil => intros; rfl
  | cons f t ih =>
    intro hc hpw
    rw [List.pairwise_cons] at hpw
    have hc_t : ∀ x ∈ t, col x < 3 ∧ col x ≠ c0 := fun x hx => hc x (by simp [hx])
    have hcf := hc f (by simp)
    cases t with
    | nil => rfl
    | cons f1 t1 =>
      cases t1 with
      | nil => rfl
      | cons f2 t2 =>
        change (Bool.rec (motive := fun _ => Bool) (hasK3 (f1 :: f2 :: t2)) true (fltHitK f (f1 :: f2 :: t2) anyE)) = false
        have ha : anyE ((f1 :: f2 :: t2).filter (hit f)) = false := by
          refine anyE_false ((hpw.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_)
          have ha' := List.mem_filter.1 ha
          have hb' := List.mem_filter.1 hb
          have hca := hc_t a ha'.1
          have hcb := hc_t b hb'.1
          have hfa : col f ≠ col a := hpw.1 a ha'.1 ha'.2
          have hfb : col f ≠ col b := hpw.1 b hb'.1 hb'.2
          cases hh : hit a b with
          | false => rfl
          | true => have := hab hh; omega
        rw [bR, fltHitK_eq, ha, Bool.cond_false]
        exact ih hc_t hpw.2

lemma hasK4Inc_false {col : X → ℕ} :
    ∀ {xs acc : List X},
      (∀ a ∈ xs ++ acc, col a < 3) →
      xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b ≠ col a) →
      acc.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
      (∀ a ∈ xs, a.x ≠ 0 → ∀ b ∈ acc, hit a b = true → col a ≠ col b) →
      (∀ b ∈ acc, b.x ≠ 0) →
      hasK4Inc xs acc = false := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons f xs ih =>
    intro acc hc hpv hpa hva hacc0
    rw [List.pairwise_cons] at hpv
    have hcf : col f < 3 := hc f (by simp)
    have hc' : ∀ x ∈ xs ++ (f :: acc), col x < 3 := fun x hx => hc x (List.perm_middle.subset hx)
    change (Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ t1 _ =>
        List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ t2 _ =>
          List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ _ _ =>
            Bool.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) true (fltHitK f acc hasK3)) t2) t1) acc)
      (hasK4Inc xs acc) (Nat.beq f.x 0)) = false
    rw [bR]
    cases h0 : Nat.beq f.x 0 with
    | true =>
      exact ih (fun x hx => hc x (List.mem_cons_of_mem f hx)) hpv.2 hpa (fun x hx => hva x (by simp [hx])) hacc0
    | false =>
      have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      simp only [Bool.cond_false]
      have hpa' : (f :: acc).Pairwise (fun a b => hit a b = true → col a ≠ col b) :=
        List.pairwise_cons.2 ⟨hva f (by simp) hfx, hpa⟩
      have hva' : ∀ x ∈ xs, x.x ≠ 0 → ∀ b ∈ f :: acc, hit x b = true → col x ≠ col b := by
        intro x hx hxx b hb hh
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hpv.1 x hx hfx hxx hh
        · exact hva x (by simp [hx]) hxx b hb hh
      have hacc0' : ∀ b ∈ f :: acc, b.x ≠ 0 := fun b hb =>
        (List.mem_cons.1 hb).elim (fun e => e ▸ hfx) (hacc0 b)
      cases acc with
      | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
      | cons a1 t1 =>
        cases t1 with
        | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
        | cons a2 t2 =>
          cases t2 with
          | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
          | cons a3 t3 =>
            rw [bR, fltHitK_eq]
            have hk3 : hasK3 ((a1 :: a2 :: a3 :: t3).filter (hit f)) = false := by
              refine hasK3_false hcf ?_ (hpa.sublist List.filter_sublist)
              intro x hx
              have hx' := List.mem_filter.1 hx
              exact ⟨hc x (by simp [hx'.1]), (hva f (by simp) hfx x hx'.1 hx'.2).symm⟩
            rw [hk3, Bool.cond_false]
            exact ih hc' hpv.2 hpa' hva' hacc0'

lemma fm_testBit_false {mz tm : ℕ} (htm : tm = T &&& mz) {f : ℕ} (hf : (mz ^^^ tm).testBit f = true) :
    tm.testBit f = false := by
  rw [Nat.testBit_xor] at hf
  cases h : tm.testBit f
  · rfl
  · have hmz : mz.testBit f = true := by rw [htm, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    rw [hmz, h] at hf; simp at hf

def NK (R : ℕ → ℕ) (m tg k' : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → S1.card < S.card

lemma nk_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {v : List W} {xs : List X} {S : Finset ℕ}
    (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hm : Min R mz tm k' S) (hx : k' ≤ S.card) (htwo : TwoDisjEdges xs) :
    NK R mz tm k' S := by
  have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
    fm_testBit_false htm (hfm ▸ hf)
  have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
    hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
  obtain ⟨w1, w2, w3, w4, hw1, hw2, hw3, hw4, _, _, _, _, hh12, hh34, n12, n34, n13, n14, n23, n24⟩ := htwo
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht tm fm S p q := by
    intro a _
    by_cases h1 : a = w1.w.tt ∨ a = w2.w.tt
    · have ha3 : w3.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n13.symm, n23.symm]
      have ha4 : w4.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n14.symm, n24.symm]
      exact ⟨w3.w.tt, w4.w.tt, hmemS w3 hw3, hmemS w4 hw4, n34, ha3, ha4, hit_ht (hxok w3 hw3) (hxok w4 hw4) hh34⟩
    · push Not at h1
      exact ⟨w1.w.tt, w2.w.tt, hmemS w1 hw1, hmemS w2 hw2, n12, h1.1.symm, h1.2.symm, hit_ht (hxok w1 hw1) (hxok w2 hw2) hh12⟩
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R mz tm k0 S1 →
      ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (fun _ h => h) hfm_f hl (hb.min hl hm.2).2
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
        Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
      intro u t0 f0 hua htf hu
      have hres := bi_uq htf.1 (hfm_f f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
      have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
        by_cases hub : u = b <;> simp [hua, hub]
      rwa [eif] at hres
    have hht' : Ht tm fm (insert (op d a b) U) (if p = b then op d a b else p) (if q = b then op d a b else q) := by
      obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
      exact ⟨⟨t, f1, f2, tf1, tf2, mapU hpa tf1 u1, mapU hqa tf2 u2⟩,
             ⟨f0, t1, t2, tf3, tf4, mapU hpa tf3 u3, mapU hqa tf4 u4⟩⟩
    have mp : (if p = b then op d a b else p) ∈ insert (op d a b) U := by
      rw [eS, Finset.mem_insert] at hp; split_ifs with hpb
      · simp
      · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
    have mq : (if q = b then op d a b else q) ∈ insert (op d a b) U := by
      rw [eS, Finset.mem_insert] at hq; split_ifs with hqb
      · simp
      · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
    have hne : (if p = b then op d a b else p) ≠ (if q = b then op d a b else q) := by
      rw [eS, Finset.mem_insert] at hp hq
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ hq.resolve_left s)
      · intro e; exact hf (e.symm ▸ hp.resolve_left r)
      · exact hpq
    have k1 := h3 _ mp _ mq hne hht'; have c1 := h2 _ mp; have c2 := h2 _ mq; omega
  intro d a b S1 k0 hk' hb hl
  by_contra hc
  obtain ⟨hab, U, e1, e2, _⟩ := id hb
  have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
  have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size
  have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
  by_cases ha : a ∈ U
  · by_cases hbU : b ∈ U
    · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
      rw [this] at hx; omega
    · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
  · by_cases hbU : b ∈ U
    · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
    · have : S.card = U.card + 2 := by rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
      omega

lemma tst_sound {mz tm fm k k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {v : List W} {xs : List X} {S : Finset ℕ}
    (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (k + 1) v.length xs F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK R mz tm k' S)) := by
  have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
    fm_testBit_false htm (hfm ▸ hf)
  have hsz := hm.size
  have hcard := hrep.card
  have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
    have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
    rw [this]; exact hrep.1
  have hpwX : xs.Pairwise (fun a b => a.w.tt ≠ b.w.tt) := List.pairwise_map.1 hndX
  have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
    hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
  have e : ∀ F : ℕ → Bool, tst (k + 1) v.length xs F =
      bif Nat.beq v.length (k + 1) then (bif rect xs [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1) then bipStar xs F [] else
        (bif Nat.beq (v.length + 2) (k + 1) then (bif hasK4Inc xs [] then false else F 0) else F 0)) := by
    intro F; unfold tst; simp only [bR]
  cases h1 : Nat.beq v.length (k + 1) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hrect : rect xs [] = false := by
      obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
      refine rect_false (hpwX.imp_of_mem fun {a b} ha hb hab _ _ => ?_) (by simp)
      cases hh : hit b a with
      | false => rfl
      | true =>
        have hcol := q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh)
        have ca := q2 a.w.tt (hmemS a ha); have cb := q2 b.w.tt (hmemS b hb); omega
    exact ⟨0, fun F => by rw [e, h1, hrect]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1) with
    | false =>
      cases h2b : Nat.beq (v.length + 2) (k + 1) with
      | false => exact ⟨0, fun F => by rw [e, h1, h2, h2b]; rfl, Or.inl rfl⟩
      | true =>
        have h2b' := Nat.eq_of_beq_eq_true h2b
        have hk4 : hasK4Inc xs [] = false := by
          obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
          refine hasK4Inc_false (col := fun a => f a.w.tt) (acc := []) ?_ ?_ List.Pairwise.nil (by simp) (by simp)
          · intro a ha; simp only [List.append_nil] at ha; have := q2 a.w.tt (hmemS a ha); omega
          · exact hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
              q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh)
        exact ⟨0, fun F => by rw [e, h1, h2, h2b, hk4]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
      obtain ⟨y, hyF, hy2⟩ := bipStar_sound (col := f) xs [] []
        (fun a ha => by have := q2 a.w.tt (hmemS a ha); omega)
        (fun e1 he1 e2 he2 => nodup_map_inj hndX e1 (by simpa using he1) e2 (by simpa using he2))
        (fun e he hne => hit_refl (hxok e (by simpa using he)) hne)
        (by simp) (by simp [CmDisj]) (by simp)
        (hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
          q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh))
      refine ⟨y, fun F => by rw [e, h1, h2]; simp only [Bool.cond_false, Bool.cond_true]; exact hyF F, ?_⟩
      rcases hy2 with rfl | ⟨rfl, htwo⟩
      · exact Or.inl rfl
      · rw [List.append_nil] at htwo
        exact Or.inr ⟨rfl, by omega, nk_ok htm hfm hrep hmap hxok hm (by omega) htwo⟩

def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 6 = 0 ∧ i / 6 < n

lemma pk_of {n : ℕ} {x : ℕ} (h : isPk n x) : x = pk n (fun j => (x.testBit (6 * j)).toNat) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pk_testBit (fun j _ => by cases x.testBit (6 * j) <;> simp)]
  split_ifs with hi
  · by_cases hm : i % 6 = 0
    · have he : 6 * (i / 6) = i := by omega
      rw [hm, he]; cases x.testBit i <;> simp
    · cases hx : x.testBit i
      · cases x.testBit (6 * (i / 6))
        · simp [Nat.zero_testBit]
        · have h1 : (1 : ℕ).testBit (i % 6) = false := by
            cases hb : (1 : ℕ).testBit (i % 6)
            · rfl
            · exact absurd ((Nat.testBit_one_eq_true_iff_self_eq_zero).1 hb) hm
          simpa using h1.symm
      · exact absurd (h i hx).1 hm
  · cases hx : x.testBit i
    · rfl
    · exact absurd (h i hx).2 hi

lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) :=
  fun i hi => hx i (by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1)

lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) :=
  fun i hi => by rw [Nat.testBit_or, Bool.or_eq_true] at hi; exact hi.elim (hx i) (hy i)

lemma pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pk, ih]

lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) (i : ℕ) :
    (pL L).testBit i = true ↔ (i % 6 = 0 ∧ i / 6 < L.length ∧ L.getD (i / 6) 0 = 1) := by
  have hlt : ∀ j < L.length, L.getD j 0 ≤ 1 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  rw [pL_pk, pk_testBit (fun j hj => by have := hlt j hj; omega)]
  split_ifs with hi
  · have := hlt (i / 6) hi
    generalize L.getD (i / 6) 0 = d at *
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi]
  · simp [hi]

lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩

def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (6 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (6 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq

structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (6 * j) = true → w.tt &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (6 * j) = true → w.tt &&& P.getD j 0 = P.getD j 0

lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb

lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (6 * j) = true) :
    Cst (P.getD j 0) w.tt := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))

def Cl (P : List ℕ) (tm k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))

structure StOk (mode : Bool) (dom mz : ℕ) (P : List ℕ) (tm k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  sub : ∀ w ∈ v, w.tt &&& mz = w.tt
  aux : ∀ w ∈ v, w.aux = auxOf mode dom w.tt
  wok : ∀ w ∈ v, WOk P w
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 31) ∧ Cl P tm k b S ∧ z = pk P.length (fun j => 32 + b j - cnt v j)

structure Ctx (mode : Bool) (dom mz tm fm g : ℕ) (P : List ℕ) : Prop where
  hmz : mz < 2 ^ NCELLS
  htm : tm = T &&& mz
  hfm : fm = mz ^^^ tm
  hdom : dom = bif mode then tm else fm
  hT0 : tm ≠ 0
  hT1 : tm ≠ mz
  hP : ∀ j < P.length, P.getD j 0 &&& mz = P.getD j 0 ∧ tm &&& P.getD j 0 ≠ 0 ∧ tm &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 32)

lemma cnt_le {mode : Bool} {dom mz tm fm g k k' : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ}
    (X : Ctx mode dom mz tm fm g P) (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P tm k b S) (hm : Min R mz tm k' S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨_, p2, p3⟩ := X.hP j hj
  have hcnt_card : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (6 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (6 * j) <;> simp; omega
    rw [e, ← List.length_map W.tt, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  obtain ⟨q, hq, hs⟩ := hm.const p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  omega

lemma guard_ok {mode : Bool} {dom mz tm fm g k k' z : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ}
    (X : Ctx mode dom mz tm fm g P) (hr : StOk mode dom mz P tm k z v S) (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  change (z &&& g == g) = true
  rw [beq_iff_eq, hz, X.hg, pk_guard_eq (fun j hj => by have := hb j hj; omega)]
  intro j hj; have := hle j hj; omega

lemma child_sound {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (X : Ctx mode dom mz tm fm g P)
    {f : ℕ → List W → Bool} {z k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk mode dom mz P tm k z r S) (hm : Min R mz tm k' S) (hk : k' ≤ k) (h : child f g mk z = false) :
    f z r = false := by
  simp only [child, st_eq, guard_ok X hr hm hk, hmk] at h
  exact h

def opW (mode : Bool) (dom : ℕ) (d : Bool) (a c : W) : W :=
  let tt := op d a.tt c.tt
  let x := bif d then a.a &&& c.a else a.a ||| c.a
  let y := bif d then a.b ||| c.b else a.b &&& c.b
  ⟨tt, auxOf mode dom tt, x, y, x ||| y, 0⟩

lemma opW_ok {mode : Bool} {dom : ℕ} {P : List ℕ} (d : Bool) {a c : W} (ha : WOk P a) (hc : WOk P c) :
    WOk P (opW mode dom d a c) := by
  cases d with
  | false =>
    refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · change op false a.tt c.tt &&& P.getD j 0 = 0
      rw [and_op]
      simp only [opW, Bool.cond_false, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · change op false a.tt c.tt &&& P.getD j 0 = P.getD j 0
      rw [and_op]
      simp only [opW, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.cb j hj h.1, hc.cb j hj h.2]; simp [op]
  | true =>
    refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · change op true a.tt c.tt &&& P.getD j 0 = 0
      rw [and_op]
      simp only [opW, Bool.cond_true, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.ca j hj h.1, hc.ca j hj h.2]; simp [op]
    · change op true a.tt c.tt &&& P.getD j 0 = P.getD j 0
      rw [and_op]
      simp only [opW, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]

lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp

lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.tt ≠ o.tt) :
    ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun _ => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.tt o.tt with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.tt w.tt = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl

lemma filter_perm_tt {v : List W} (hv : (v.map W.tt).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.tt a.tt)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.tt a.tt) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · have httne : w.tt ≠ a.tt := fun e => hv.1 a ha e.symm
      rw [List.filter_cons, hne w.tt a.tt httne]
      simp only [Bool.not_false, ↓reduceIte]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)

lemma filter2_tt {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y)) =
    (v.filter (fun w => !Nat.beq w.tt x)).filter (fun w => !Nat.beq w.tt y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> rfl

lemma filter1_tt {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt x)) = v.filter (fun w => !Nat.beq w.tt x) := by
  congr 1; funext w; cases Nat.beq w.tt x <;> rfl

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
    (ha : a ∈ v) (hc : c ∈ v) (_hac : a.tt ≠ c.tt) (ho : o.tt ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.tt ∨ (x ∈ S ∧ (x = a.tt → ka = true) ∧ (x = c.tt → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.tt).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.tt ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.tt ↔ x = o.tt ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.tt).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.tt).1 (List.mem_map_of_mem hc)
  have hao : a.tt ≠ o.tt := fun e => ho (e ▸ haS)
  have hco : c.tt ≠ o.tt := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.tt := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.tt := fun e => hn.2.1 (e ▸ h1)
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
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.tt := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, _, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.tt := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, _⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp

lemma shape_all_tt {o a c : W} {v r : List W}
    (ho : ∀ w ∈ v, w.tt ≠ o.tt) (hp : r.Perm (o :: v)) (hv : (v.map W.tt).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.tt ≠ c.tt) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.tt).Nodup := by
    refine (hp.map W.tt).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  have p1 := filter_perm_tt hnd har
  have p2 := filter_perm_tt hnd hcr
  have hcr' : c ∈ r.filter (fun w => !Nat.beq w.tt a.tt) := by
    rw [List.mem_filter]; refine ⟨hcr, ?_⟩
    have : Nat.beq c.tt a.tt = false := Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm
    rw [this]; rfl
  have hnd' : ((r.filter (fun w => !Nat.beq w.tt a.tt)).map W.tt).Nodup := hnd.sublist (List.filter_sublist.map _)
  have p12 := filter_perm_tt hnd' hcr'
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2_tt]; exact ((p12.cons a).trans p1).trans hp
  · rw [filter1_tt]; exact p2.trans hp
  · rw [filter1_tt]; exact p1.trans hp

lemma fl_pk {P : List ℕ} {w : W} (h : WOk P w) : w.c = pk P.length (fl w) := pk_of h.pc

lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and ha.pc)]
  refine pk_congr fun j _ => ?_
  unfold fl; rw [Nat.testBit_and]
  cases a.c.testBit (6 * j) <;> cases c.c.testBit (6 * j) <;> rfl

lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (j : ℕ) : fl a j ≤ cnt v j := by
  classical
  have e := ((List.perm_cons_erase ha).map (fun w => fl w j)).sum_eq
  change cnt v j = fl a j + _ at e; omega

lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hne : a.tt ≠ c.tt) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  classical
  have hne' : c ≠ a := fun e => hne (by rw [e])
  have hc' : c ∈ v.erase a := (List.mem_erase_of_ne hne').2 hc
  have e := ((List.perm_cons_erase ha).trans ((List.perm_cons_erase hc').cons a)).map (fun w => fl w j) |>.sum_eq
  change cnt v j = fl a j + (fl c j + _) at e; omega

lemma drop_and_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {S S' : Finset ℕ} {ax : X} {c : W}
    (hax : XOk tm fm S ax) (hb : Bi R false ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
    Nat.beq (Nat.land ax.x c.tt) ax.x = true := by
  change (ax.x &&& c.tt == ax.x) = true
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  cases hx : ax.x.testBit t
  · simp
  · simp only [Bool.true_and]
    obtain ⟨f, htf, huq⟩ := (hax.1 t).1 hx
    obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (fm_testBit_false htm (hfm ▸ htf.2))
    have hsub := hb.sub.2.2 hwS'
    rw [Finset.mem_insert] at hsub
    rcases hsub with rfl | hwS
    · have h1 := hsep.1
      change (ax.w.tt &&& c.tt).testBit t = true at h1
      rw [Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2
    · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))

lemma drop_or_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {S S' : Finset ℕ} {ax : X} {c : W}
    (hax : XOk tm fm S ax) (hb : Bi R true ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
    Nat.beq (Nat.land ax.y c.tt) 0 = true := by
  change (ax.y &&& c.tt == 0) = true
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro f
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hy : ax.y.testBit f
  · simp
  · simp only [Bool.true_and]
    obtain ⟨t, htf, huq⟩ := (hax.2 f).1 hy
    obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (fm_testBit_false htm (hfm ▸ htf.2))
    have hsub := hb.sub.2.2 hwS'
    rw [Finset.mem_insert] at hsub
    rcases hsub with rfl | hwS
    · have h2 := hsep.2
      change (ax.w.tt ||| c.tt).testBit f = false at h2
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2; exact h2.2
    · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))

def modeF (e n : ℕ) (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
    W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 h else f1 h) else f0 h

lemma modeF_false {e n : ℕ} {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : modeF e n h a c oa oc tt x y = false)
    (h0 : ¬ (n ≤ e) → oa = true ∧ oc = true) (h1 : ¬ (n + 1 ≤ e) → oa = true ∨ oc = true) :
    h a c oa oc tt x y = false := by
  unfold modeF at hp
  cases b1 : Nat.ble n e with
  | false =>
    rw [b1, Bool.cond_false] at hp
    have hle : ¬ (n ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b1; simp at b1
    obtain ⟨rfl, rfl⟩ := h0 hle
    unfold f0 at hp; exact hp
  | true =>
    rw [b1, Bool.cond_true] at hp
    cases b2 : Nat.ble (Nat.succ n) e with
    | true => rw [b2, Bool.cond_true] at hp; exact hp
    | false =>
      rw [b2, Bool.cond_false] at hp
      have hle : ¬ (n + 1 ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b2; simp at b2
      unfold f1 at hp; simp only [bR] at hp
      rcases h1 hle with rfl | rfl
      · simpa using hp
      · cases oa <;> simpa using hp

lemma porOk_true {ls a b s : ℕ} (h : ls = 0 ∨ a = ls ∨ b = ls ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [bR]
  rcases h with rfl | rfl | rfl | hlt
  · simp
  · cases Nat.beq a 0 <;> simp
  · cases Nat.beq b 0 <;> cases Nat.beq a b <;> simp
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls with
      | true => have := Nat.le_of_ble_eq_true hb; omega
      | false => rfl
    cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> cases Nat.beq b ls <;> simp [hble]

lemma midP_false {mode : Bool} {dom ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : midP mode dom ls0 f mz g e n z v a c oa oc tt x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    mid mode dom (f tt) mz g e n z v a c oa oc tt x y = false := by
  unfold midP at hp; unfold mid
  rw [st_eq, bR, porOk_true hpor, Bool.cond_true] at hp
  rw [st_eq]; exact hp

lemma modeF_midP {mode : Bool} {dom ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : modeF e n (midP mode dom ls0 f mz g e n z v) a c oa oc tt x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    modeF e n (mid mode dom (f tt) mz g e n z v) a c oa oc tt x y = false := by
  unfold modeF at hp ⊢
  revert hp
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f1 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa with
    | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
    | false =>
      simp only [Bool.cond_false]
      cases oc with
      | false => simp only [Bool.cond_false]; intro hp; exact hp
      | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
  · exact midP_false hp hpor

lemma put_eq {mode : Bool} {dom mz : ℕ} {d : Bool} {a c : W} {v : List W}
    (h0 : (opW mode dom d a c).tt ≠ 0) (h1 : (opW mode dom d a c).tt ≠ mz) (h : List W → Bool) :
    put mode dom mz (opW mode dom d a c).tt (opW mode dom d a c).a (opW mode dom d a c).b v h = ins (opW mode dom d a c) v h := by
  have hb0 : Nat.beq (opW mode dom d a c).tt 0 = false := Bool.eq_false_iff.2 fun h' => h0 (Nat.eq_of_beq_eq_true h')
  have hb1 : Nat.beq (opW mode dom d a c).tt mz = false := Bool.eq_false_iff.2 fun h' => h1 (Nat.eq_of_beq_eq_true h')
  simp only [put, st_eq, hb0, hb1]
  cases d <;> rfl

lemma mid_false {mode : Bool} {dom : ℕ} {f : ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {d' : Bool}
    (h : mid mode dom f mz g e n z v a c oa oc (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW mode dom d' a c).c) a.c c.c a.tt c.tt oa oc
      (put mode dom mz (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v) = false := by
  have ec : Nat.lor (opW mode dom d' a c).a (opW mode dom d' a c).b = (opW mode dom d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, bR, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW mode dom d' a c).c) g) g = true := hg
  rw [hg', Bool.cond_true] at h; exact h

lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 1 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n ≤ e → Nat.ble n e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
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

lemma pair_false {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pair h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) :
    h ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pair, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  cases d'
  · exact h1
  · exact hp

lemma pairO_false {lb : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pairO lb h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) (hlb : lb ≤ gkey ax.w.r cx.w.r d') :
    h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pairO, bR, st_eq, gkeyF_eq] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp

lemma pairOC_false {lb H : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pairOC lb H h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ)
    (hlb : lb ≤ gkey ax.w.r cx.w.r d') (hhb : hb H (gkey ax.w.r cx.w.r d') = true) :
    h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pairOC, bR, st_eq, gkeyF_eq] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hble := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at h1; exact h1
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at hp; exact hp

lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h; intro c hc; simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc; revert h; cases scan p r <;> simp

lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) :
    xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp; rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp

lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X}
    (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) : h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : X => h a c = false ∨ h c a = false) := ⟨fun _ _ h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne

lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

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

lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X}
    (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hr : a.w.r = 0 ∨ c.w.r = 0) :
    h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))

lemma nodeP_eq (mode : Bool) (dom ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeP mode dom ls0 f mz g e n z v xs = pairsN (pair (modeF e n (midP mode dom ls0 f mz g e n z v))) xs := by
  unfold nodeP modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma nodeO_eq (mode : Bool) (dom lb : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeO mode dom lb f mz g e n z v xs = pairsS (pairO lb (fun nl => modeF e n (mid mode dom (f nl) mz g e n z v))) xs := by
  unfold nodeO modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma nodeOC_eq (mode : Bool) (dom lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeOC mode dom lb H f mz g e n z v xs = pairsS (pairOC lb H (fun nl => modeF e n (mid mode dom (f nl) mz g e n z v))) xs := by
  unfold nodeOC modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma NK.sizeB {m tg k k' : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m tg (k' + 1) S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m tg k' S1) (hy : y = 0 ∨ (y = 1 ∧ n = k ∧ NK R m tg (k' + 1) S)) :
    S1.card ≤ k - y := by
  have hs := (hb.min hl hm.2).size
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2 d a b S1 k' rfl hb hl; omega

def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.tt
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b

lemma Live.rel {R' : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih

lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩

lemma Min.Z {m tg k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) : Min Z0 m tg k S := ⟨h.1.toZ0, h.2⟩

lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all

lemma gkey_mem_allKeys {ra rb : ℕ} {d : Bool} (ha1 : 1 ≤ ra) (ham : ra ≤ MAXR)
    (hb1 : 1 ≤ rb) (hbm : rb ≤ MAXR) (hne : ra ≠ rb) :
    gkey ra rb d ∈ allKeys := by
  have aux : ∀ {a b : ℕ} {d' : Bool}, 1 ≤ a → a < b → b ≤ MAXR → gkey a b d' ∈ allKeys := by
    intro a b d' ha hab hb
    unfold allKeys
    rw [List.mem_flatMap]
    refine ⟨a - 1, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b - 1, List.mem_range.2 (by omega), ?_⟩
    have hlt : a - 1 < b - 1 := by omega
    rw [ite_eq_left hlt, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    cases d' <;> simp
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact aux ha1 hlt hbm
  · rw [gkey_comm]; exact aux hb1 hgt ham

set_option maxRecDepth 32000 in
lemma hb_FF : ∀ k ∈ allKeys, hb FF k = true := by decide +kernel

lemma hmW_step {R : ℕ → ℕ} {m tg k0 : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (hbi : Bi Z0 d a b S S1)
    (hmW : ∀ q < k0 + 1, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    ∀ q < k0, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
  intro q hq hs'
  refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
  rintro x ((hx | hx) | hx)
  · exact Or.inr (Or.inl (Or.inl hx))
  · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
  · exact Or.inr (Or.inr hx)

section SoundSearch
variable {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (Xctx : Ctx mode dom mz tm fm g P)
include Xctx

lemma bi_st {k k' z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k)
    (hb : Bi R d' a.tt c.tt S S') (hl : Live R mz tm k' S') (ha : a ∈ v) (hc : c ∈ v)
    (hka : ka = decide (a.tt ∈ S')) (hkc : kc = decide (c.tt ∈ S'))
    (hsh : Shape (opW mode dom d' a c) a c v ka kc r) :
    StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
  obtain ⟨b, hb31, hcl, hz⟩ := hs.bud
  have hle := cnt_le Xctx hs.rep hs.wok hcl hm (by omega)
  have hab : a.tt ≠ c.tt := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW mode dom d' a c).tt ∉ S := fun h => hfr (sub_C _ _ (by simpa [opW] using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo : WOk P (opW mode dom d' a c) := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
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
  have hsub : ∀ w ∈ r, w.tt &&& mz = w.tt := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · change op d' a.tt c.tt &&& mz = op d' a.tt c.tt
      rw [and_op, hs.sub a ha, hs.sub c hc]
    · exact hs.sub w h
  have haux : ∀ w ∈ r, w.aux = auxOf mode dom w.tt := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rfl
    · exact hs.aux w h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P tm k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj; have h2 := cnt_two ha hc hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le Xctx hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 32 + b j - cnt v j + fl a j * fl c j ∧ fl (opW mode dom d' a c) j ≤ 1 ∧
      32 ≤ 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j ∧
      32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j < 64 ∧
      32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 32 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hab j; have q4 := hb31 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW mode dom d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW mode dom d' a c) j = fo at *
    rcases (by omega : fa = 0 ∨ fa = 1) with rfl | rfl <;> rcases (by omega : fc = 0 ∨ fc = 1) with rfl | rfl <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW mode dom d' a c).c = pk P.length (fun j => 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hsub, haux, hwok, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb31 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · exact (pk_zero P.length).symm
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · exact (pk_zero P.length).symm
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · change ((z + (a.c &&& c.c) - (opW mode dom d' a c).c) &&& g == g) = true
    rw [beq_iff_eq, e1, Xctx.hg, pk_guard_eq (fun j hj => (num j hj).2.2.2.1)]
    intro j hj; exact (num j hj).2.2.1

lemma gate_sound_core {f : ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {S S' : Finset ℕ} {ax cx : X} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' ax.w.tt cx.w.tt S S') (hl : Live R mz tm k' S')
    (ha : ax.w ∈ v) (hc : cx.w ∈ v) (hax : XOk tm fm S ax) (hcx : XOk tm fm S cx)
    (hp : modeF e n (mid mode dom f mz g e n z v) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false) :
    ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' ax.w cx.w ∨ w ∈ v := by
  subst hn
  set a := ax.w; set c := cx.w
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hop_tt : (opW mode dom d' a c).tt = op d' a.tt c.tt := rfl
  have hosS : ∀ w ∈ v, w.tt ≠ (opW mode dom d' a c).tt := fun w hw e' => hfr (by
    rw [← hop_tt, ← e']; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW mode dom d' a c).tt ≠ 0 := fun e' => hfr (by rw [← hop_tt, e']; simp [C])
  have ho1 : (opW mode dom d' a c).tt ≠ mz := fun e' => hfr (by rw [← hop_tt, e']; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW mode dom d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all_tt hosS hr0 hs.rep.1 ha hc hb.1
  set oa := bif d' then Nat.beq (Nat.land ax.y c.tt) 0 else Nat.beq (Nat.land ax.x c.tt) ax.x
  set oc := bif d' then Nat.beq (Nat.land cx.y a.tt) 0 else Nat.beq (Nat.land cx.x a.tt) cx.x
  have fa : a.tt ∉ S' → oa = true := fun h => by
    cases d'
    · exact drop_and_ok Xctx.htm Xctx.hfm hax hb hl h
    · exact drop_or_ok Xctx.htm Xctx.hfm hax hb hl h
  have fc : c.tt ∉ S' → oc = true := fun h => by
    cases d'
    · exact drop_and_ok Xctx.htm Xctx.hfm hcx hb.symm hl h
    · exact drop_or_ok Xctx.htm Xctx.hfm hcx hb.symm hl h
  have hput : ∀ h, put mode dom mz (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v h = h r0 := fun h => by
    rw [put_eq ho0 ho1, hins]
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.tt ∈ S') → kc = decide (c.tt ∈ S') → Shape (opW mode dom d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st Xctx hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
    by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) →
      StOk mode dom mz P tm k z' r S' → (∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound Xctx h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (fc q2) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (fa q1) (fc q2))

lemma nodeP_bi {R : ℕ → ℕ} {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi R d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : Cod R v) (hpor : ls0 = 0 ∨ x = ls0 ∨ y = ls0 ∨ ls0 < op d' x y)
    (hp : nodeP mode dom ls0 f mz g e n z v xs = false) :
    ∃ z' r, f (op d' x y) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeP_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have hbi0 : Bi Z0 d' ax.w.tt cx.w.tt S S' := hbi.rel fun _ _ _ _ => al0 _ _ _
  have hr0 : ax.w.r = 0 ∨ cx.w.r = 0 := by
    obtain ⟨_, _, _, _, hal⟩ := hbi
    rcases hal with h1 | h1
    · rcases hcod ax.w ha with h2 | h2; exact Or.inl h2; exact Or.inl (h2.trans h1)
    · rcases hcod cx.w hc with h2 | h2; exact Or.inr h2; exact Or.inr (h2.trans h1)
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  rcases pairsN_false hp haxm hcxm hne hr0 with h | h
  · have h1 := modeF_midP (pair_false h d' mode dom) hpor
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hpor' : ls0 = 0 ∨ cx.w.tt = ls0 ∨ ax.w.tt = ls0 ∨ ls0 < op d' cx.w.tt ax.w.tt := by
      rw [op_comm]; rcases hpor with h1 | h1 | h1 | h1; exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr h1))]
    have h1 := modeF_midP (pair_false h d' mode dom) hpor'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
    change f (op d' cx.w.tt ax.w.tt) z' r = false at hf
    rw [op_comm] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

lemma nodeO_bi {R : ℕ → ℕ} {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0) (hlb : lb ≤ gkey (R x) (R y) d')
    (hp : nodeO mode dom lb f mz g e n z v xs = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
  have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
  rcases pairs_any hp (fs_mem haxm har) (fs_mem hcxm hcr) hne with h | h
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (pairO_false h d' mode dom hlb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (pairO_false h d' mode dom hlb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

lemma nodeOC_bi {R : ℕ → ℕ} {lb H : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0)
    (hlb : lb ≤ gkey (R x) (R y) d') (hhb : hb H (gkey (R x) (R y) d') = true)
    (hp : nodeOC mode dom lb H f mz g e n z v xs = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeOC_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
  have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
  have hhb' : hb H (gkey ax.w.r cx.w.r d') = true := by rw [hcod ax.w ha, hcod cx.w hc]; exact hhb
  rcases pairs_any hp (fs_mem haxm har) (fs_mem hcxm hcr) hne with h | h
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (pairOC_false h d' mode dom hlb' hhb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    have hhb2 : hb H (gkey cx.w.r ax.w.r d') = true := by rw [gkey_comm]; exact hhb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (pairOC_false h d' mode dom hlb2 hhb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

theorem look_sound : ∀ (fuel : ℕ) (R : ℕ → ℕ) (k ls0 z : ℕ) (v : List W) (S : Finset ℕ),
    look mode dom mz g (bif mode then mkBits fm else mkBits tm) fuel k ls0 z v = false →
    StOk mode dom mz P tm k z v S → Cod R v →
    ∀ k' ≤ k, Canon mz tm R ls0 k' S → (∀ q < k', ¬ Sol Z0 mz tm q (C mz S)) → False := by
  intro fuel
  induction fuel with
  | zero => intro R k ls0 z v S h; simp [look] at h
  | succ fuel ih =>
    intro R k ls0 z v S h hs hcod k' hk hc hmin
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
            nodeP mode dom ls0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) fuel k1) mz g e n z v xs)
      true (Nat.ble n 1)) = false at h
    rw [st_eq, lenW_eq, bR] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hc.live.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at h
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok ⟨hc.live, hmin⟩ hk
      have hy := (hFy _).symm.trans h
      simp only [st_eq] at hy
      cases hc with
      | stop hcard1 _ =>
        have := hs.rep.card; omega
      | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
        have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin⟩ hk hbi0 hc1.live hyk
        rw [← Xctx.hdom] at hy
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin⟩ (by omega) rfl hmap hxok hSe hbi hc1.live hcod hpor hy
        have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (hcod w)
        exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2

lemma live_nodeP_false {R : ℕ → ℕ} {K k z y : ℕ} {v : List W} {xs : List X} {S : Finset ℕ}
    (hs : StOk mode dom mz P tm k z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hlen : 2 ≤ v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    {k' : ℕ} (hk : k' ≤ k) (hkK : k' ≤ K) (hlR : Live R mz tm k' S)
    (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S))
    (hnp : nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false) : False := by
  have hmin2 : ∀ q < k', ¬ Sol Z0 mz tm q (C mz S) := fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))
  have hcanon := min_to_canon k' R 0 S ⟨hlR, hmin2⟩ (ok_ls0 R mz tm k' S)
  cases hcanon with
  | stop hcard1 _ =>
    have := hs.rep.card; omega
  | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
    have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin2⟩ hk hbi0 hc1.live hy
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin2⟩ (by omega) rfl hmap hxok hSe hbi hc1.live (fun w hw => Or.inr (hcod w hw)) hpor hnp
    have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (fun h => Or.inr (hcod w h))
    exact look_sound Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2

theorem look1_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) fuel k lb z v = false →
    StOk mode dom mz P tm k z v S → (∀ w ∈ v, w.r = R w.tt) →
    ∀ k' ≤ k, k' ≤ K → LiveL R lb mz tm k' S →
    (∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k lb z v S h hs hcod k' hk hkK hl hmW
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
            Bool.rec (motive := fun _ => Bool)
              (nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs)
              true
              (nodeO mode dom lb (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) fuel k1) mz g e n z v xs))
      true (Nat.ble n 1)) = false at h
    rw [st_eq, lenW_eq, bR] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 mz tm k' S := ⟨hl.toZ0, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hl.toZ0.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at h
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
      have hy := (hFy _).symm.trans h
      simp only [st_eq] at hy
      obtain ⟨hyO, hyP⟩ := or_false' hy
      rw [← Xctx.hdom] at hyO hyP
      rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hbi, hl1⟩
      · exact live_nodeP_false Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hyP
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hSe := NK.sizeB hs.rep.card hmin hk hbi hl1.toZ0 hyk
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeO_bi Xctx hs hmin (by omega) rfl hmap hxok hSe hbi hl1.toZ0 hcod ha hb' hlb hyO
        have hfr : R (op d a b) = 0 := by
          by_contra hne
          refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
          have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
        have hcod' : ∀ w ∈ r, w.r = R w.tt := fun w hw => by
          rcases hmem w hw with ⟨e1, e2⟩ | h'
          · rw [e1, e2, hfr]
          · exact hcod w h'
        exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (hmW_step hbi hmW)

lemma topC2_unpack {K H2 ph2 k lb z : ℕ} {v : List W} {S : Finset ℕ} {k' : ℕ}
    (htc : topC2 mode dom mz g K H2 ph2 (bif mode then mkBits fm else mkBits tm) k lb z v = false)
    (hs : StOk mode dom mz P tm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
    ∃ xs y, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
      (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S)) ∧
      nodeOC mode dom lb H2 (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false ∧
      (Nat.beq ph2 1 = true → nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false) := by
  change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
    (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
      tst (Nat.succ k) n xs fun y =>
        st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs)
              (Nat.beq ph2 1))
            true
            (nodeOC mode dom lb H2 (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs))
    true (Nat.ble n 1)) = false at htc
  rw [st_eq, lenW_eq, bR] at htc
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at htc; simp at htc
  | false =>
    rw [h0, Bool.cond_false] at htc
    have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
    have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
      hmin.1.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
    have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
      Xctx.hdom ▸ hs.aux w hw
    rw [Xctx.hdom] at htc
    obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
    rw [hxs] at htc
    obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
    have hy := (hFy _).symm.trans htc
    simp only [st_eq] at hy
    obtain ⟨h1, h2⟩ := or_false' hy
    rw [← Xctx.hdom] at h1 h2
    refine ⟨xs, y, hlen, hmap, hxok, hyk, h1, fun hph => ?_⟩
    rw [bR, hph, Bool.cond_true] at h2; exact h2

lemma topC_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ MAXR) (hR15 : MAXR ≤ 15)
    (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hM : mFull M = true)
    (h : ∀ p ∈ M, topC mode dom mz g K p.1 p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) z v = false)
    (hs : StOk mode dom mz P tm K z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hallR : ∀ x ∈ S, R x ≠ 0)
    {k' : ℕ} (hk : k' ≤ K) (hl : Live Z0 mz tm k' S)
    (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hRle15 : ∀ x, R x ≤ 15 := fun x => le_trans (hRle x) hR15
  simp only [mFull, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM
  have hM_ph2 : ∀ k1 ∈ allKeys, ∃ p ∈ M, hb p.1 k1 = true ∧ Nat.beq p.2.2 1 = true := by
    intro k1 hk1
    rcases hM k1 hk1 with ⟨p, hpM, ⟨h1, _⟩, h3⟩ | ⟨⟨p, hpM, h1, h2⟩, _⟩
    · exact ⟨p, hpM, h1, h3⟩
    · exact ⟨p, hpM, h1, h2⟩
  have hM_k2 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, k1 < k2 → ∃ p ∈ M, hb p.1 k1 = true ∧ hb p.2.1 k2 = true := by
    intro k1 hk1 k2 hk2 hlt
    rcases hM k1 hk1 with ⟨p, hpM, ⟨h1, h2⟩, _⟩ | ⟨_, h2⟩
    · exact ⟨p, hpM, h1, by rw [Nat.eq_of_beq_eq_true h2]; exact hb_FF k2 hk2⟩
    · rcases h2 k2 hk2 with hble | ⟨p, hpM, h1, h3⟩
      · have := Nat.le_of_ble_eq_true hble; omega
      · exact ⟨p, hpM, h1, h3⟩
  have hmin : Min Z0 mz tm k' S := ⟨hl, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
  have un : ∀ p ∈ M, ∃ xs y, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
      (y = 0 ∨ (y = 1 ∧ v.length = K ∧ NK Z0 mz tm k' S)) ∧
      nodeOC mode dom 0 p.1 (topC2 mode dom mz g K p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) (K - 1)) mz g (K - y) v.length z v xs = false := by
    intro p hp
    have hp' := h p hp
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ K) n xs fun y =>
          st (Nat.sub K 1) fun k1 => st (Nat.sub K y) fun e =>
            nodeOC mode dom 0 p.1 (topC2 mode dom mz g K p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) k1) mz g e n z v xs)
      true (Nat.ble n 1)) = false at hp'
    rw [st_eq, lenW_eq, bR] at hp'
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at hp'; simp at hp'
    | false =>
      rw [h0, Bool.cond_false] at hp'
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hl.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at hp'
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at hp'
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
      have hy := (hFy _).symm.trans hp'
      simp only [st_eq] at hy
      rw [← Xctx.hdom] at hy
      exact ⟨xs, y, hlen, hmap, hxok, hyk, hy⟩
  rcases front_ord hRle15 hRinj (LiveL.ofZ0 (R := R) hl) hmW with hlR | ⟨k0, d1, a1, b1, S1, rfl, ha1, hb1, _, hbi1, hl1⟩
  · cases hlR with
    | stop =>
      have hk_in : gkey 1 2 false ∈ allKeys := gkey_mem_allKeys (by omega) (by decide) (by omega) (by decide) (by omega)
      obtain ⟨p0, hp0, _, _⟩ := hM_ph2 _ hk_in
      obtain ⟨_, _, hlen, _, _, _, _⟩ := un p0 hp0
      have h1 : ({tm} : Finset ℕ).card = 1 := by simp
      have := hs.rep.card; omega
    | @bi k0 d a b U _ hal _ =>
      rcases hal with ha0 | hb0
      · exact hallR a (by simp) ha0
      · exact hallR b (by simp) hb0
  · obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    have hne1 : R a1 ≠ R b1 := fun e => hbi1.1 (hRinj a1 b1 ha1 e)
    have hk1_mem : gkey (R a1) (R b1) d1 ∈ allKeys :=
      gkey_mem_allKeys (by omega) (hRle a1) (by omega) (hRle b1) hne1
    have hfr1 : R (op d1 a1 b1) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
      have hx' := hbi1.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
    have hmW1 := hmW_step hbi1 hmW
    have hmin1 : Min Z0 mz tm k0 S1 := ⟨hl1.toZ0, fun q hq hs' => hmW1 q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
    have step1 : ∀ p ∈ M, hb p.1 (gkey (R a1) (R b1) d1) = true →
        ∃ z1 r1, topC2 mode dom mz g (K + 1) p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1 = false ∧
          StOk mode dom mz P tm K z1 r1 S1 ∧ ∀ w ∈ r1, w.r = R w.tt := by
      intro p hp hhb1
      obtain ⟨xs, y, _, hmap, hxok, hyk, hnode⟩ := un p hp
      have hSe := NK.sizeB hs.rep.card hmin hk hbi1 hl1.toZ0 hyk
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nodeOC_bi Xctx hs hmin (by omega) rfl hmap hxok hSe hbi1 hl1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
      refine ⟨z1, r1, hf1, hst1, fun w hw => ?_⟩
      rcases hmem1 w hw with ⟨e1, e2⟩ | h'
      · rw [e1, e2, hfr1]
      · exact hcod w h'
    rcases front_ord hRle15 hRinj hl1 hmW1 with hlR1 | ⟨k1, d2, a2, b2, S2, rfl, ha2, hb2, hlb2, hbi2, hl2⟩
    · obtain ⟨p, hpM, hhb1, hph2⟩ := hM_ph2 _ hk1_mem
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, y1, hlen1, hmap1, hxok1, hyk1, _, hnp1⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      exact live_nodeP_false Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) hlR1 hmW1 hyk1 (hnp1 hph2)
    · have hne2 : R a2 ≠ R b2 := fun e => hbi2.1 (hRinj a2 b2 ha2 e)
      have hk2_mem : gkey (R a2) (R b2) d2 ∈ allKeys :=
        gkey_mem_allKeys (by omega) (hRle a2) (by omega) (hRle b2) hne2
      obtain ⟨p, hpM, hhb1, hhb2⟩ := hM_k2 _ hk1_mem _ hk2_mem (by omega)
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, y1, _, hmap1, hxok1, hyk1, hnode2, _⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      obtain ⟨K', rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      have hSe2 := NK.sizeB hst1.rep.card hmin1 (by omega) hbi2 hl2.toZ0 hyk1
      obtain ⟨z2, r2, hf2, hst2, hmem2⟩ := nodeOC_bi Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 hbi2 hl2.toZ0 hcod1 ha2 hb2 hlb2 hhb2 hnode2
      have hfr2 : R (op d2 a2 b2) = 0 := by
        by_contra hne
        refine hmW1 k1 (by omega) (hl2.toZ0.sol.mono le_rfl fun x hx => ?_)
        have hx' := hbi2.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
      have hcod2 : ∀ w ∈ r2, w.r = R w.tt := fun w hw => by
        rcases hmem2 w hw with ⟨e1, e2⟩ | h'
        · rw [e1, e2, hfr2]
        · exact hcod1 w h'
      exact look1_sound Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 k1 (by omega) (by omega) hl2 (hmW_step hbi2 hmW1)

end SoundSearch

lemma anySub_false {g K : ℕ} {P : List ℕ} (hg : g = pk P.length (fun _ => 32)) :
    ∀ (v : List W) (n : ℕ) (b : ℕ → ℕ) (acc : List W) (h : ℕ → List W → Bool),
    (∀ w ∈ v, WOk P w) → (∀ j < P.length, b j ≤ 31) →
    anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false →
    ∀ r : List W, r.Sublist v → 2 ≤ n + r.length → n + r.length ≤ K + 1 →
    (∀ j < P.length, cnt acc j + cnt r j ≤ b j) →
    h (pk P.length (fun j => 32 + b j - (cnt acc j + cnt r j))) r = false := by
  intro v
  induction v with
  | nil =>
    intro n b acc h _ _ hh r hr h2 _ _
    rcases List.sublist_nil.1 hr with rfl
    change (Bool.rec (motive := fun _ => Bool) false (h (pk P.length (fun j => 32 + b j - cnt acc j)) []) (Nat.ble 2 n)) = false at hh
    rw [bR, Nat.ble_eq_true_of_le (by simpa using h2), Bool.cond_true] at hh
    simpa [cnt] using hh
  | cons w v ih =>
    intro n b acc h hwok hb hh r hr h2 hK hcnt
    have hww := hwok w (by simp)
    have hvw : ∀ u ∈ v, WOk P u := fun u hu => hwok u (by simp [hu])
    change (Bool.rec (motive := fun _ => Bool)
      (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
      (st (Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) w.c) fun z' =>
        Bool.rec (motive := fun _ => Bool)
          (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
          (Bool.rec (motive := fun _ => Bool)
            (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
            true
            (anySub g K v (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
          (Nat.beq (Nat.land z' g) g))
      (Nat.ble (Nat.succ n) (Nat.succ K))) = false at hh
    rw [bR] at hh
    cases hr with
    | cons _ hr' =>
      have hskip : anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false := by
        cases hble : Nat.ble (Nat.succ n) (Nat.succ K)
        · rw [hble, Bool.cond_false] at hh; exact hh
        · rw [hble, Bool.cond_true, st_eq, bR] at hh
          cases hgd : Nat.beq (Nat.land _ g) g
          · rw [hgd, Bool.cond_false] at hh; exact hh
          · rw [hgd, Bool.cond_true, bR] at hh
            revert hh; cases anySub g K v (Nat.succ n) _ _ <;> simp
      exact ih n b acc h hvw hb hskip r hr' h2 hK hcnt
    | cons_cons _ hr' =>
      rename_i r'
      have hn1 : Nat.ble (Nat.succ n) (Nat.succ K) = true := Nat.ble_eq_true_of_le (by simp at hK; omega)
      rw [hn1, Bool.cond_true, st_eq, bR] at hh
      have hsub_z : Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) w.c =
          pk P.length (fun j => 32 + b j - cnt (w :: acc) j) := by
        change pk P.length (fun j => 32 + b j - cnt acc j) - w.c = _
        rw [fl_pk hww, pk_sub]
        · refine pk_congr fun j hj => ?_
          have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega
        · intro j hj; have hc := hcnt j hj; simp only [cnt_cons] at hc; omega
      have hgd : Nat.beq (Nat.land (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) g) g = true := by
        change (pk P.length (fun j => 32 + b j - cnt (w :: acc) j) &&& g == g) = true
        rw [beq_iff_eq, hg, pk_guard_eq (fun j hj => by have := hb j hj; omega)]
        intro j hj; have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega
      rw [hsub_z, hgd, Bool.cond_true, bR] at hh
      have hrec : anySub g K v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) = false := by
        revert hh; cases anySub g K v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) <;> simp
      have hres := ih (n + 1) b (w :: acc) (fun z0 r0 => h z0 (w :: r0)) hvw hb hrec r' hr' (by simp at h2; omega) (by simp at hK; omega)
        (fun j hj => by have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega)
      have heq : pk P.length (fun j => 32 + b j - (cnt (w :: acc) j + cnt r' j)) =
          pk P.length (fun j => 32 + b j - (cnt acc j + cnt (w :: r') j)) :=
        pk_congr fun j _ => by simp only [cnt_cons]; omega
      rw [heq] at hres; exact hres

lemma rIdxAux_bound (L : List ℕ) (m s k : ℕ) : rIdxAux L m s k = 0 ∨ (k ≤ rIdxAux L m s k ∧ rIdxAux L m s k < k + L.length) := by
  induction L generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩

lemma rIdxAux_inj (L : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux L m s k ≠ 0 → rIdxAux L m s k = rIdxAux L m s' k → s = s' := by
  induction L with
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

lemma rIdxAux_pos (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ L, w &&& m = s) → rIdxAux L m s k ≠ 0 := by
  induction L with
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

lemma rIdxAux_mem (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux L m s k ≠ 0 → ∃ w ∈ L, w &&& m = s := by
  induction L with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩

lemma rIdx_le (m s : ℕ) : rIdx m s ≤ MAXR := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = MAXR := rfl
    change rIdx m s < 1 + rawP.length at h; omega

lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he

lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩

lemma mkW_ok (mode : Bool) (dom : ℕ) (P : List ℕ) (mz s : ℕ) : WOk P (mkW mode dom P mz s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd; obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (6 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 6 * j / 6 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢; cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)

lemma addS_cons (o w : W) (t : List W) :
    addS o (w :: t) = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt) = _
  cases Nat.ble w.tt o.tt <;> cases Nat.beq o.tt w.tt <;> rfl

def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.tt < a.tt)

lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.tt = o.tt) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.tt o.tt with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.tt x.tt with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.tt ≠ x.tt := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw; rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.tt < x.tt := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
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

lemma avl_spec (mode : Bool) (dom : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) :
    Srt (avl mode dom P m L) ∧ (∀ w ∈ avl mode dom P m L, ∃ x ∈ L, w = mkW mode dom P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl mode dom P m L, w.tt = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl mode dom P m (y :: L) =
        bif Nat.beq (Nat.land y m) 0 then avl mode dom P m L
        else bif Nat.beq (Nat.land y m) m then avl mode dom P m L
        else addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L) := by
      change Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L)) (avl mode dom P m L) (Nat.beq (Nat.land y m) m))
        (avl mode dom P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl mode dom P m L, ∃ x ∈ y :: L, w = mkW mode dom P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e'⟩ := i2 w hw; exact ⟨x, by simp [hx], e'⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW mode dom P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e'⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e'⟩

lemma anyHit_false {L : List ℕ} {mz tm : ℕ} (h : anyHit L mz tm = false) : ∀ w ∈ L, w &&& mz ≠ tm := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (Bool.rec (motive := fun _ => Bool) (anyHit t mz tm) true (Nat.beq (Nat.land a mz) tm)) = false at h
    rw [bR] at h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · intro he; rw [nl, he, Nat.beq_refl] at h; simp at h
    · refine ih ?_ w hw
      revert h; cases Nat.beq (Nat.land a mz) tm <;> simp

lemma anyHit_true {L : List ℕ} {mz tm : ℕ} (h : anyHit L mz tm = true) : ∃ w ∈ L, w &&& mz = tm := by
  induction L with
  | nil => simp [anyHit] at h
  | cons a t ih =>
    change (Bool.rec (motive := fun _ => Bool) (anyHit t mz tm) true (Nat.beq (Nat.land a mz) tm)) = true at h
    rw [bR] at h
    cases ha : Nat.beq (Nat.land a mz) tm
    · rw [ha, Bool.cond_false] at h; obtain ⟨w, hw, he⟩ := ih h; exact ⟨w, by simp [hw], he⟩
    · exact ⟨a, by simp, Nat.eq_of_beq_eq_true ha⟩

def WZ (m : ℕ) : Set ℕ := (fun w => w &&& m) '' {w | w ∈ rawP}

def Imp (m L : ℕ) : Prop :=
  T &&& m ≠ 0 ∧ T &&& m ≠ m ∧ ∀ q < L, ¬ Sol Z0 m (T &&& m) q (C m (WZ m))

lemma Sol.project {m n tg q : ℕ} {S : Set ℕ} (hnm : n &&& m = n) (h : Sol Z0 m tg q (C m S)) :
    Sol Z0 n (tg &&& n) q (C n ((fun x => x &&& n) '' S)) := by
  have sub_C_img : ∀ {A : Set ℕ} {x : ℕ}, x ∈ C m A → x &&& n ∈ C n ((fun y => y &&& n) '' A) := by
    intro A x hx
    rcases hx with hx | (rfl | rfl)
    · exact Or.inl ⟨x, hx, rfl⟩
    · simp [C]
    · rw [Nat.and_comm, hnm]; simp [C]
  have aux : ∀ {q : ℕ} {U : Set ℕ}, Sol Z0 m tg q U → Sol Z0 n (tg &&& n) q ((fun x => x &&& n) '' U) := by
    intro q U hs
    induction hs with
    | done h => exact .done ⟨tg, h, rfl⟩
    | @bi q U d a b ha hb _ _ ih =>
      refine .bi (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
      rintro y ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · dsimp only; rw [and_op]; exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩
  exact (aux h).mono le_rfl (by rintro y ⟨x, hx, rfl⟩; exact sub_C_img hx)

lemma imp_inherit {m m' L : ℕ} (hm' : m' &&& m = m') (h0 : T &&& m ≠ 0) (h1 : T &&& m ≠ m) (hi : Imp m' L) : Imp m L := by
  refine ⟨h0, h1, fun q hq hs => ?_⟩
  have hp := hs.project hm'
  have hT : (T &&& m) &&& m' = T &&& m' := by rw [Nat.and_assoc, Nat.and_comm m m', hm']
  have hW : (fun x => x &&& m') '' WZ m = WZ m' := by
    ext y; simp only [Set.mem_image, WZ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w &&& m, ⟨w, hw, rfl⟩, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
  rw [hT, hW] at hp
  exact hi.2.2 q hq hp

theorem imp_of_chk {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hmz : mz < 2 ^ NCELLS) (hK31 : K ≤ 31)
    (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : mFull M = true)
    (hchk : ∀ p ∈ M, chk Q mz K p.1 p.2.1 p.2.2 = false) :
    Imp mz (K + 1) := by
  have hk_in : gkey 1 2 false ∈ allKeys := gkey_mem_allKeys (by omega) (by decide) (by omega) (by decide) (by omega)
  have hM' := hM
  simp only [mFull, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM'
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ M := by
    rcases hM' _ hk_in with ⟨p, hp, _⟩ | ⟨⟨p, hp, _⟩, _⟩; exacts [⟨p, hp⟩, ⟨p, hp⟩]
  set tm := T &&& mz
  set fm := mz ^^^ tm
  have hchk0 := hchk p0 hp0
  unfold chk at hchk0
  simp only [bR] at hchk0
  have hT0 : tm ≠ 0 := by
    intro e; change T &&& mz = 0 at e; rw [nl, e, Nat.beq_refl] at hchk0; simp at hchk0
  have hT1 : tm ≠ mz := by
    intro e; change T &&& mz = mz at e
    have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
    rw [nl, hb0, Bool.cond_false, e, Nat.beq_refl] at hchk0; simp at hchk0
  have hraw : ∀ w ∈ rawP, w &&& mz ≠ tm := by
    have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
    have hb1 : Nat.beq (T &&& mz) mz = false := beq_f hT1
    rw [nl, hb0, hb1, Bool.cond_false, Bool.cond_false] at hchk0
    refine anyHit_false ?_
    revert hchk0; cases anyHit rawP mz (T &&& mz) <;> simp
  refine ⟨hT0, hT1, fun q hq hsol => ?_⟩
  obtain ⟨k', hk', S, hSsub, hl⟩ := hsol.live
  have hk'K : k' ≤ K := by omega
  classical
  have hex0 : ∃ r, Sol Z0 mz tm r (C mz (WZ mz)) := ⟨k', hl.sol.mono le_rfl hSsub⟩
  obtain ⟨k0, hk0_le, hk0_sol, hk0_min⟩ : ∃ k0 ≤ K, Sol Z0 mz tm k0 (C mz (WZ mz)) ∧ ∀ r < k0, ¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
    ⟨Nat.find hex0, le_trans (Nat.find_min' hex0 (hl.sol.mono le_rfl hSsub)) hk'K, Nat.find_spec hex0, fun r hr => Nat.find_min hex0 hr⟩
  obtain ⟨k1, hk1, S0, hS0sub, hl0⟩ := hk0_sol.live
  have hk1_eq : k0 = k1 := by
    by_contra hne
    exact hk0_min k1 (by omega) (hl0.sol.mono le_rfl hS0sub)
  rcases hk1_eq with rfl
  have hS0_min : ∀ r < k0, ¬ Sol Z0 mz tm r (C mz S0) := fun r hr hs' =>
    hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx); exact hS0sub hx; exact Or.inr hx))
  have hS0_sub_mz : ∀ x ∈ S0, x &&& mz = x := by
    intro x hx
    rcases hS0sub hx with ⟨w, _, rfl⟩ | (rfl | rfl)
    · rw [Nat.and_assoc, Nat.and_self]
    · simp
    · rw [Nat.and_self]
  have hT_mz : tm &&& mz = tm := by change (T &&& mz) &&& mz = T &&& mz; rw [Nat.and_assoc, Nat.and_self]
  have hprop := (Min.proper hT_mz hT0 hT1 hS0_sub_mz ⟨hl0, hS0_min⟩)
  have hS0_WZ : (S0 : Set ℕ) ⊆ WZ mz := by
    intro x hx
    rcases hS0sub hx with hw | (rfl | rfl)
    · exact hw
    · exact absurd hx hprop.1
    · exact absurd hx hprop.2
  have hS0_card2 : 2 ≤ S0.card := by
    by_contra hc
    have hpos : 0 < S0.card := by cases hl0 <;> simp
    have hcard1 : S0.card = 1 := by omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.1 hcard1
    have hsol0 : Sol Z0 mz tm 0 (C mz (WZ mz)) := by
      cases hl0 with
      | stop => exact .done (sub_C _ _ (hS0_WZ (by simp)))
      | @bi k2 d a b U hab _ _ =>
        have ha : a ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
        have hb : b ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
        simp at ha hb; exact absurd (ha.trans hb.symm) hab
    have hk0_zero : k0 = 0 := by by_contra hne; exact hk0_min 0 (by omega) hsol0
    subst hk0_zero
    cases hl0 with
    | stop =>
      obtain ⟨w, hw, he⟩ := hS0_WZ (by simp : tm ∈ ({tm} : Finset ℕ))
      exact hraw w hw he

  set mode := Nat.blt (mkBits fm).length (mkBits tm).length
  set dom := bif mode then tm else fm
  set P := Q.map Prod.fst
  set g := pL (Q.map fun _ => 32)
  set v := avl mode dom P mz rawP
  have hXctx : Ctx mode dom mz tm fm g P := by
    refine ⟨hmz, rfl, rfl, rfl, hT0, hT1, ?_, ?_⟩
    · intro j hj
      rw [List.length_map] at hj
      have hget : P.getD j 0 = (Q[j]).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
      rw [hget]
      have hmem : Q[j] ∈ Q := List.getElem_mem hj
      have hsub := hQsub _ hmem
      have himp := hQimp _ hmem
      have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by
        change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
      rw [hTeq]; exact ⟨hsub, himp.1, himp.2.1⟩
    · change pL (Q.map fun _ => 32) = _
      rw [pL_pk, List.length_map, List.length_map]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨hv_srt, hv_mem, hv_cov⟩ := avl_spec mode dom P mz rawP
  have hv_nd : (v.map W.tt).Nodup := by
    change (v.map W.tt).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact hv_srt.imp fun h => ne_of_gt h
  let r := v.filter (fun w => decide (w.tt ∈ S0))
  have hr_sub : r.Sublist v := List.filter_sublist
  have hr_rep : Rep r S0 := by
    refine ⟨hv_nd.sublist (hr_sub.map _), Finset.ext fun x => ?_⟩
    simp only [r, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hS⟩, rfl⟩; exact hS
    · intro hx
      obtain ⟨w0, hw0, rfl⟩ := hS0_WZ hx
      have h0 : w0 &&& mz ≠ 0 := fun e => hprop.1 (e ▸ hx)
      have h1 : w0 &&& mz ≠ mz := fun e => hprop.2 (e ▸ hx)
      obtain ⟨w, hwv, htt⟩ := hv_cov w0 hw0 h0 h1
      exact ⟨w, ⟨hwv, htt.symm ▸ hx⟩, htt⟩
  let b : ℕ → ℕ := fun j => K - (Q.getD j (0, 0)).2
  have hb31 : ∀ j < P.length, b j ≤ 31 := fun j _ => by simp only [b]; omega
  have hcl : Cl P tm K b S0 := by
    intro j hj q hq hsol'
    rw [List.length_map] at hj
    have hgetP : P.getD j 0 = (Q[j]).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hgetQ : (Q.getD j (0, 0)).2 = (Q[j]).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hgetP] at hsol'
    simp only [b, hgetQ] at hq
    have hmem : Q[j] ∈ Q := List.getElem_mem hj
    have hsub := hQsub _ hmem
    have himp := hQimp _ hmem
    have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by
      change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
    have hIm_sub : Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1 := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hS0_WZ hx
      exact ⟨w, hw, by dsimp only; rw [Nat.and_assoc, Nat.and_comm mz, hsub]⟩
    rw [hTeq] at hsol'
    exact himp.2.2 q (by omega) (hsol'.mono le_rfl (C_mono hIm_sub))
  have hv_wok : ∀ w ∈ v, WOk P w := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w hw; exact mkW_ok mode dom P mz (x &&& mz)
  have hr_cnt : ∀ j < P.length, cnt r j ≤ b j :=
    cnt_le hXctx hr_rep (fun w hw => hv_wok w (hr_sub.subset hw)) hcl ⟨hl0, hS0_min⟩ hk0_le
  have hr_len : r.length = S0.card := hr_rep.card.symm
  have hr_st : StOk mode dom mz P tm K (pk P.length (fun j => 32 + b j - cnt r j)) r S0 := by
    refine ⟨hr_rep, fun w hw => ?_, fun w hw => ?_, fun w hw => hv_wok w (hr_sub.subset hw), b, hb31, hcl, rfl⟩
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); change (x &&& mz) &&& mz = x &&& mz; rw [Nat.and_assoc, Nat.and_self]
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
  have hr_cod : ∀ w ∈ r, w.r = rIdx mz w.tt := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
  have hallR : ∀ x ∈ S0, rIdx mz x ≠ 0 := fun x hx =>
    (rIdx_iff mz x).2 (hS0_WZ hx)
  have hmW : ∀ r' < k0, ¬ Sol Z0 mz tm r' (C mz ({x | rIdx mz x ≠ 0} ∪ (S0 : Set ℕ))) := by
    intro r' hr' hs'
    refine hk0_min r' hr' (hs'.mono le_rfl (C_mono ?_))
    rintro x (hx | hx)
    · exact (rIdx_iff mz x).1 hx
    · exact hS0_WZ hx
  have hB_eq : pL (Q.map fun e => 32 + (K - e.2)) = pk P.length (fun j => 32 + b j - cnt [] j) := by
    rw [pL_pk, List.length_map, List.length_map]
    refine pk_congr fun j hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    simp only [b, cnt, List.map_nil, List.sum_nil, Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have htop : ∀ p ∈ M, topC mode dom mz g K p.1 p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) (pk P.length (fun j => 32 + b j - cnt r j)) r = false := by
    intro p hp
    have hc := hchk p hp
    unfold chk at hc
    have hb0 : Nat.beq tm 0 = false := beq_f hT0
    have hb1 : Nat.beq tm mz = false := beq_f hT1
    have hhit : anyHit rawP mz tm = false := by
      cases h' : anyHit rawP mz tm
      · rfl
      · exfalso; obtain ⟨w, hw, he⟩ := anyHit_true h'; exact hraw w hw he
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (frcW v fun v => frcL (bif mode then mkBits fm else mkBits tm) fun bits =>
            st dom fun dom => st mz fun mz => st g fun g => st (pL (Q.map fun e => 32 + (K - e.2))) fun B =>
              anySub g K v 0 B (fun z acc => topC mode dom mz g K p.1 p.2.1 p.2.2 bits z acc))
          true (anyHit rawP mz tm))
        true (Nat.beq tm mz))
      true (Nat.beq tm 0) = false at hc
    rw [bR, bR, bR, hb0, hb1, hhit, Bool.cond_false, Bool.cond_false, Bool.cond_false,
        frcW_eq, frcL_eq, st_eq, st_eq, st_eq, st_eq, hB_eq] at hc
    have hsz := Min.size ⟨hl0, hS0_min⟩
    have hres := anySub_false hXctx.hg v 0 b [] _ hv_wok hb31 hc r hr_sub (by omega) (by omega) (fun j hj => by simpa [cnt] using hr_cnt j hj)
    simpa [cnt] using hres
  exact topC_sound hXctx (rIdx_le mz) (by decide) (rIdx_inj mz) hM htop hr_st hr_cod hallR hk0_le hl0 hmW

end Soundness

section Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : ℕ) (z : ℕ) : Bool := z.testBit k

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma read_bit (w : List ℕ) (i k : ℕ) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List ℕ) (g : Gate) : ℕ := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) FULL
  | .or  => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _    => 0

lemma full_testBit (k : ℕ) (hk : k < NCELLS) : FULL.testBit k = true := by
  have h : ∀ j : Fin NCELLS, FULL.testBit j.val = true := by decide
  exact h ⟨k, hk⟩

lemma full_ge_zero (k : ℕ) (hk : NCELLS ≤ k) : FULL.testBit k = false := by
  have hlt : FULL < 2 ^ NCELLS := by decide
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))

lemma action_sub (w : List ℕ) (g : Gate) (hg : legal g) (hw : ∀ u ∈ w, u &&& FULL = u) :
    action w g &&& FULL = action w g := by
  have hget : ∀ i, w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
    by_cases h : i < w.length
    · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons, Nat.or_zero, Nat.zero_and, Nat.and_self]
  · rw [hget i, hget i]
  · exact hget i
  · apply Nat.eq_of_testBit_eq; intro k
    have hi := congrArg (fun n => n.testBit k) (hget i)
    have hj := congrArg (fun n => n.testBit k) (hget j)
    simp only [Nat.testBit_and] at hi hj ⊢; cases FULL.testBit k <;> simp_all
  · exact (and_op true (w.getD i 0) (w.getD j 0) FULL).trans (by rw [hget i, hget j]; rfl)

lemma action_spec (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : k < NCELLS) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, full_testBit k hk]

lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g) (hTsub : T &&& FULL = T)
    (w : List ℕ) (S : Set ℕ) (h0 : 0 ∈ S) (hF : FULL ∈ S)
    (hw : ∀ u ∈ w, u ∈ S ∧ u &&& FULL = u)
    (he : ∀ k < NCELLS, (gs.foldl step (w.map (bit k))).getD out false = T.testBit k) :
    Sol Z0 FULL T gs.length S := by
  induction gs generalizing w S with
  | nil =>
    have hv : w.getD out 0 = T := by
      have hout_sub : w.getD out 0 &&& FULL = w.getD out 0 := by
        by_cases h : out < w.length
        · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).2
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < NCELLS
      · simpa only [List.foldl_nil, read_bit, bit] using he k hk
      · have h1 : (w.getD out 0).testBit k = false := by
          rw [← hout_sub, Nat.testBit_and, full_ge_zero k (by omega), Bool.and_false]
        have h2 : T.testBit k = false := by
          rw [← hTsub, Nat.testBit_and, full_ge_zero k (by omega), Bool.and_false]
        rw [h1, h2]
    refine .done ?_
    rw [← hv]
    by_cases h : out < w.length
    · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact h0
  | cons g gs ih =>
    let z := action w g
    have hgl := hg g (by simp)
    have hget : ∀ i, w.getD i 0 ∈ S ∧ w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
      by_cases h : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact ⟨h0, by simp⟩
    have hz_sub : z &&& FULL = z := action_sub w g hgl (fun u hu => (hw u hu).2)
    have hnext : ∀ k < NCELLS, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = T.testBit k := fun k hk => by
      simpa only [List.foldl_cons, action_spec w g hgl k hk] using he k hk
    have cont : ∀ {S' : Set ℕ}, S ⊆ S' → z ∈ S' → Sol Z0 FULL T gs.length S' := fun {S'} hsub hz' =>
      ih (fun t ht => hg t (by simp [ht])) (w ++ [z]) S' (hsub h0) (hsub hF) (fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · exact ⟨hsub (hw u hu).1, (hw u hu).2⟩
        · rw [List.mem_singleton.1 hu]; exact ⟨hz', hz_sub⟩) hnext
    obtain ⟨opg, args⟩ := g; obtain ⟨hop, cap⟩ := hgl
    change opg = .and ∨ opg = .or at hop; change args.length ≤ 2 at cap
    rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
    · rcases hop with rfl | rfl
      · exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl
      · exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl
    · rcases hop with rfl | rfl
      · have hz_eq : z = w.getD i 0 := by
          change w.getD i 0 &&& FULL = w.getD i 0; exact (hget i).2
        exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
      · have hz_eq : z = w.getD i 0 := by
          change w.getD i 0 ||| 0 = w.getD i 0; simp
        exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
    · rcases hop with rfl | rfl
      · have hz_eq : z = op false (w.getD i 0) (w.getD j 0) := by
          change w.getD i 0 &&& (w.getD j 0 &&& FULL) = w.getD i 0 &&& w.getD j 0; rw [(hget j).2]
        exact .bi (d := false) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))
      · have hz_eq : z = op true (w.getD i 0) (w.getD j 0) := by
          simp [z, action, op]
        exact .bi (d := true) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))

lemma sample_inputs : ∀ (u : Fin NR) (v : Fin NC),
    rawP.map (bit (NC * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by decide

lemma rawP_sub : ∀ w ∈ rawP, w &&& FULL = w := by decide

lemma T_sub : T &&& FULL = T := by decide

theorem no_rep (s : ℕ) (hi : Imp FULL (s + 1)) :
    ¬ (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      PEqualNP.Represents.Represents (fun (u : Fin NR) (v : Fin NC) => T.testBit (NC * u.val + v.val)) C) := by
  rintro ⟨Cir, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ Cir.gates, legal g := fun g hgm => by
    obtain ⟨hop, hlen⟩ := hmono g hgm; exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k < NCELLS, (Cir.gates.foldl step (rawP.map (bit k))).getD Cir.output false = T.testBit k := by
    intro k hk
    have hu : k / NC < NR := by unfold NR NC NCELLS at *; omega
    have hv : k % NC < NC := Nat.mod_lt k (by decide)
    have hidx : NC * (k / NC) + k % NC = k := by unfold NC at *; omega
    have h := hrep ⟨k / NC, hu⟩ ⟨k % NC, hv⟩
    rw [← sample_inputs ⟨k / NC, hu⟩ ⟨k % NC, hv⟩] at h
    dsimp only at h
    rw [hidx] at h
    exact h
  have hw : ∀ u ∈ rawP, u ∈ C FULL (WZ FULL) ∧ u &&& FULL = u := fun u hu =>
    ⟨Or.inl ⟨u, hu, rawP_sub u hu⟩, rawP_sub u hu⟩
  have hsol := compile Cir.gates Cir.output hg T_sub rawP (C FULL (WZ FULL)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw he
  have himp := hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize; omega)
  rw [T_sub] at himp
  exact himp hsol

end Bridge

lemma aN {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
lemma aC {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
lemma pOne (Q : List (ℕ × ℕ)) {mz K : ℕ} (h : mz < 2 ^ NCELLS ∧ K ≤ 31 ∧ ∀ e ∈ Q, e.1 &&& mz = e.1)
    (hQ : ∀ e ∈ Q, Imp e.1 e.2) (hc : chk Q mz K FF FF 1 = false) : Imp mz (K + 1) :=
  imp_of_chk (M := [(FF, FF, 1)]) h.1 h.2.1 h.2.2 hQ (by decide) (fun _ hm => (List.mem_singleton.mp hm) ▸ hc)
lemma pChk (Q : List (ℕ × ℕ)) (M : List (ℕ × ℕ × ℕ)) {mz K : ℕ}
    (h : mz < 2 ^ NCELLS ∧ K ≤ 31 ∧ (∀ e ∈ Q, e.1 &&& mz = e.1) ∧ mFull M = true)
    (hQ : ∀ e ∈ Q, Imp e.1 e.2) (hc : ∀ p ∈ M, chk Q mz K p.1 p.2.1 p.2.2 = false) : Imp mz (K + 1) :=
  imp_of_chk (Q := Q) (M := M) h.1 h.2.1 h.2.2.1 hQ h.2.2.2 hc

lemma p0 : Imp 0xe00e38000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p1 : Imp 0xf00f3c000 8 := pOne [(0xe00e38000,7)] (by decide) (aC p0 aN) (by decide +kernel)
lemma p2 : Imp 0xd00d00034 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p3 : Imp 0xf00f0003c 6 := pOne [(0xd00d00034,5)] (by decide) (aC p2 aN) (by decide +kernel)
lemma p4 : Imp 0xb0002c02c 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p5 : Imp 0xf0003c03c 8 := pOne [(0xb0002c02c,7)] (by decide) (aC p4 aN) (by decide +kernel)
lemma p6 : Imp 0xb2c02c 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p7 : Imp 0xf3c03c 8 := pOne [(0xb2c02c,7)] (by decide) (aC p6 aN) (by decide +kernel)
lemma p8 : Imp 0xe00e38038 8 := pOne [(0xe00e38000,7)] (by decide) (aC p0 aN) (by decide +kernel)
lemma p9 : Imp 0xd00d34034 6 := pOne [(0xd00d00034,5)] (by decide) (aC p2 aN) (by decide +kernel)
lemma p10 : Imp 0xb00b2c000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p11 : Imp 0xb00b2c02c 8 := pOne [(0xb00b2c000,7)] (by decide) (aC p10 aN) (by decide +kernel)
lemma p12 : Imp 0x70001c01c 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p13 : Imp 0x70071c01c 8 := pOne [(0x70001c01c,7)] (by decide) (aC p12 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p14 : Imp 0xf00f3c03c 11 := pOne [(0xf00f3c000,8),(0xf00f0003c,6),(0xf0003c03c,8),(0xf3c03c,8),(0xe00e38038,8),(0xd00d34034,6),(0xb00b2c02c,8),(0x70071c01c,8)] (by decide) (aC p1 (aC p3 (aC p5 (aC p7 (aC p8 (aC p9 (aC p11 (aC p13 aN)))))))) (by decide +kernel)
lemma p15 : Imp 0xb40b6d000 8 := pOne [(0xb00b2c000,7)] (by decide) (aC p10 aN) (by decide +kernel)
lemma p16 : Imp 0x940940025 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p17 : Imp 0xb40b4002d 6 := pOne [(0x940940025,5)] (by decide) (aC p16 aN) (by decide +kernel)
lemma p18 : Imp 0xb4002d02d 8 := pOne [(0xb0002c02c,7)] (by decide) (aC p4 aN) (by decide +kernel)
lemma p19 : Imp 0xb6d02d 8 := pOne [(0xb2c02c,7)] (by decide) (aC p6 aN) (by decide +kernel)
lemma p20 : Imp 0xa40a69000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p21 : Imp 0xa40a69029 8 := pOne [(0xa40a69000,7)] (by decide) (aC p20 aN) (by decide +kernel)
lemma p22 : Imp 0x940965025 6 := pOne [(0x940940025,5)] (by decide) (aC p16 aN) (by decide +kernel)
lemma p23 : Imp 0x34034d000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p24 : Imp 0x34034d00d 8 := pOne [(0x34034d000,7)] (by decide) (aC p23 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p25 : Imp 0xb40b6d02d 11 := pOne [(0xb40b6d000,8),(0xb40b4002d,6),(0xb4002d02d,8),(0xb6d02d,8),(0xb00b2c02c,8),(0xa40a69029,8),(0x940965025,6),(0x34034d00d,8)] (by decide) (aC p15 (aC p17 (aC p18 (aC p19 (aC p11 (aC p21 (aC p22 (aC p24 aN)))))))) (by decide +kernel)
lemma p26 : Imp 0xe40e79000 8 := pOne [(0xe00e38000,7)] (by decide) (aC p0 aN) (by decide +kernel)
lemma p27 : Imp 0xc40c40031 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p28 : Imp 0xe40e40039 7 := pOne [(0xc40c40031,6)] (by decide) (aC p27 aN) (by decide +kernel)
lemma p29 : Imp 0xa40029029 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p30 : Imp 0xe40039039 8 := pOne [(0xa40029029,7)] (by decide) (aC p29 aN) (by decide +kernel)
lemma p31 : Imp 0xa69029 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p32 : Imp 0xe79039 8 := pOne [(0xa69029,7)] (by decide) (aC p31 aN) (by decide +kernel)
lemma p33 : Imp 0xc40c71031 7 := pOne [(0xc40c40031,6)] (by decide) (aC p27 aN) (by decide +kernel)
lemma p34 : Imp 0x640659000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p35 : Imp 0x640659019 8 := pOne [(0x640659000,7)] (by decide) (aC p34 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p36 : Imp 0xe40e79039 10 := pOne [(0xe40e79000,8),(0xe40e40039,7),(0xe40039039,8),(0xe79039,8),(0xe00e38038,8),(0xc40c71031,7),(0xa40a69029,8),(0x640659019,8)] (by decide) (aC p26 (aC p28 (aC p30 (aC p32 (aC p8 (aC p33 (aC p21 (aC p35 aN)))))))) (by decide +kernel)
lemma p37 : Imp 0x74075d000 8 := pOne [(0x640659000,7)] (by decide) (aC p34 aN) (by decide +kernel)
lemma p38 : Imp 0x540540015 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p39 : Imp 0x74074001d 7 := pOne [(0x540540015,6)] (by decide) (aC p38 aN) (by decide +kernel)
lemma p40 : Imp 0x74001d01d 8 := pOne [(0x70001c01c,7)] (by decide) (aC p12 aN) (by decide +kernel)
lemma p41 : Imp 0x34d00d 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p42 : Imp 0x75d01d 8 := pOne [(0x34d00d,7)] (by decide) (aC p41 aN) (by decide +kernel)
lemma p43 : Imp 0x540555015 7 := pOne [(0x540540015,6)] (by decide) (aC p38 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p44 : Imp 0x74075d01d 10 := pOne [(0x74075d000,8),(0x74074001d,7),(0x74001d01d,8),(0x75d01d,8),(0x70071c01c,8),(0x640659019,8),(0x540555015,7),(0x34034d00d,8)] (by decide) (aC p37 (aC p39 (aC p40 (aC p42 (aC p13 (aC p35 (aC p43 (aC p24 aN)))))))) (by decide +kernel)
lemma p45 : Imp 0xf4003d03d 9 := pOne [(0xf0003c03c,8)] (by decide) (aC p5 aN) (by decide +kernel)
lemma p46 : Imp 0xf7d03d 9 := pOne [(0xf3c03c,8)] (by decide) (aC p7 aN) (by decide +kernel)
lemma p47 : Imp 0xf40f7d000 9 := pOne [(0xf00f3c000,8)] (by decide) (aC p1 aN) (by decide +kernel)
lemma p48 : Imp 0x640019019 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p49 : Imp 0x34000d00d 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p50 : Imp 0xf40f4003d 8 := pOne [(0xe40e40039,7)] (by decide) (aC p28 aN) (by decide +kernel)
lemma p51 : Imp 0xd40d40035 7 := pOne [(0xc40c40031,6)] (by decide) (aC p27 aN) (by decide +kernel)
lemma p52 : Imp 0xd40d75035 8 := pOne [(0xd40d40035,7)] (by decide) (aC p51 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p53 : Imp 0xf40f7d03d 13 := pOne [(0xf00f3c03c,11),(0xb40b6d02d,11),(0xe40e79039,10),(0x74075d01d,10),(0xf4003d03d,9),(0xf7d03d,9),(0xf40f7d000,9),(0xb4002d02d,8),(0xe40039039,8),(0xf0003c03c,8),(0x74001d01d,8),(0xf3c03c,8),(0x74075d000,8),(0xe79039,8),(0xb6d02d,8),(0xb40b6d000,8),(0xe40e79000,8),(0xf00f3c000,8),(0x34034d00d,8),(0x640659019,8),(0x70071c01c,8),(0xe00e38038,8),(0x75d01d,8),(0xb00b2c02c,8),(0xa40a69029,8),(0x34d00d,7),(0xb2c02c,7),(0xb0002c02c,7),(0xa40029029,7),(0x70001c01c,7),(0x640019019,7),(0x34000d00d,7),(0xa69029,7),(0x34034d000,7),(0x640659000,7),(0xa40a69000,7),(0xb00b2c000,7),(0xe00e38000,7),(0xf40f4003d,8),(0xd40d75035,8),(0x74074001d,7),(0xd40d40035,7),(0xe40e40039,7),(0x540555015,7),(0xc40c71031,7),(0x540540015,6),(0xc40c40031,6)] (by decide) (aC p14 (aC p25 (aC p36 (aC p44 (aC p45 (aC p46 (aC p47 (aC p18 (aC p30 (aC p5 (aC p40 (aC p7 (aC p37 (aC p32 (aC p19 (aC p15 (aC p26 (aC p1 (aC p24 (aC p35 (aC p13 (aC p8 (aC p42 (aC p11 (aC p21 (aC p41 (aC p6 (aC p4 (aC p29 (aC p12 (aC p48 (aC p49 (aC p31 (aC p23 (aC p34 (aC p20 (aC p10 (aC p0 (aC p50 (aC p52 (aC p39 (aC p51 (aC p28 (aC p43 (aC p33 (aC p38 (aC p27 aN))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p54 : Imp 0xe00038e00 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p55 : Imp 0xe40039e40 7 := pOne [(0xe00038e00,6)] (by decide) (aC p54 aN) (by decide +kernel)
lemma p56 : Imp 0xa69a40 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p57 : Imp 0xe79e40 7 := pOne [(0xa69a40,6)] (by decide) (aC p56 aN) (by decide +kernel)
lemma p58 : Imp 0xe00e38e00 8 := pOne [(0xe00e38000,7)] (by decide) (aC p0 aN) (by decide +kernel)
lemma p59 : Imp 0xc40c40c40 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p60 : Imp 0xc40c71c40 6 := pOne [(0xc40c40c40,5)] (by decide) (aC p59 aN) (by decide +kernel)
lemma p61 : Imp 0xa40a69a40 8 := pOne [(0xa40a69000,7)] (by decide) (aC p20 aN) (by decide +kernel)
lemma p62 : Imp 0x640659640 8 := pOne [(0x640659000,7)] (by decide) (aC p34 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p63 : Imp 0xe40e79e40 10 := pOne [(0xe40e79000,8),(0xe40039e40,7),(0xe79e40,7),(0xe00e38e00,8),(0xc40c71c40,6),(0xa40a69a40,8),(0x640659640,8)] (by decide) (aC p26 (aC p55 (aC p57 (aC p58 (aC p60 (aC p61 (aC p62 aN))))))) (by decide +kernel)
lemma p64 : Imp 0xc40000c71 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p65 : Imp 0xe40000e79 8 := pOne [(0xc40000c71,7)] (by decide) (aC p64 aN) (by decide +kernel)
lemma p66 : Imp 0xa40a69 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p67 : Imp 0xe40e79 7 := pOne [(0xa40a69,6)] (by decide) (aC p66 aN) (by decide +kernel)
lemma p68 : Imp 0xe00e00e00 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p69 : Imp 0xe00e00e38 6 := pOne [(0xe00e00e00,5)] (by decide) (aC p68 aN) (by decide +kernel)
lemma p70 : Imp 0xc40c40c71 8 := pOne [(0xc40000c71,7)] (by decide) (aC p64 aN) (by decide +kernel)
lemma p71 : Imp 0xa40000a69 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p72 : Imp 0xa40a40a69 8 := pOne [(0xa40000a69,7)] (by decide) (aC p71 aN) (by decide +kernel)
lemma p73 : Imp 0x640640640 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p74 : Imp 0x640640659 8 := pOne [(0x640640640,7)] (by decide) (aC p73 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p75 : Imp 0xe40e40e79 10 := pOne [(0xe40e40039,7),(0xe40000e79,8),(0xe40e79,7),(0xe00e00e38,6),(0xc40c40c71,8),(0xa40a40a69,8),(0x640640659,8)] (by decide) (aC p28 (aC p65 (aC p67 (aC p69 (aC p70 (aC p72 (aC p74 aN))))))) (by decide +kernel)
lemma p76 : Imp 0x29a69 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p77 : Imp 0x39e79 8 := pOne [(0x29a69,7)] (by decide) (aC p76 aN) (by decide +kernel)
lemma p78 : Imp 0xe00038e38 7 := pOne [(0xe00038e00,6)] (by decide) (aC p54 aN) (by decide +kernel)
lemma p79 : Imp 0xc40031c71 8 := pOne [(0xc40000c71,7)] (by decide) (aC p64 aN) (by decide +kernel)
lemma p80 : Imp 0xa40029a69 8 := pOne [(0xa40029029,7)] (by decide) (aC p29 aN) (by decide +kernel)
lemma p81 : Imp 0x640019659 8 := pOne [(0x640019019,7)] (by decide) (aC p48 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p82 : Imp 0xe40039e79 10 := pOne [(0xe40039e40,7),(0xe40039039,8),(0xe40000e79,8),(0x39e79,8),(0xe00038e38,7),(0xc40031c71,8),(0xa40029a69,8),(0x640019659,8)] (by decide) (aC p55 (aC p30 (aC p65 (aC p77 (aC p78 (aC p79 (aC p80 (aC p81 aN)))))))) (by decide +kernel)
lemma p83 : Imp 0xe79e79 9 := pOne [(0xe79039,8)] (by decide) (aC p32 aN) (by decide +kernel)
lemma p84 : Imp 0xe00e38e38 9 := pOne [(0xe00e38e00,8)] (by decide) (aC p58 aN) (by decide +kernel)
lemma p85 : Imp 0xc40c71c71 9 := pOne [(0xc40c40c71,8)] (by decide) (aC p70 aN) (by decide +kernel)
lemma p86 : Imp 0xa40a69a69 9 := pOne [(0xa40a69a40,8)] (by decide) (aC p61 aN) (by decide +kernel)
lemma p87 : Imp 0x640659659 9 := pOne [(0x640659640,8)] (by decide) (aC p62 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p88 : Imp 0xe40e79e79 12 := pOne [(0xe40e79e40,10),(0xe40e79039,10),(0xe40e40e79,10),(0xe40039e79,10),(0xe79e79,9),(0xe00e38e38,9),(0xc40c71c71,9),(0xa40a69a69,9),(0x640659659,9)] (by decide) (aC p63 (aC p36 (aC p75 (aC p82 (aC p83 (aC p84 (aC p85 (aC p86 (aC p87 aN))))))))) (by decide +kernel)
lemma p89 : Imp 0xf0003cf00 7 := pOne [(0xe00038e00,6)] (by decide) (aC p54 aN) (by decide +kernel)
lemma p90 : Imp 0xf4003df40 8 := pOne [(0xf0003cf00,7)] (by decide) (aC p89 aN) (by decide +kernel)
lemma p91 : Imp 0x34d340 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p92 : Imp 0xb6db40 8 := pOne [(0x34d340,7)] (by decide) (aC p91 aN) (by decide +kernel)
lemma p93 : Imp 0xf7df40 9 := pOne [(0xb6db40,8)] (by decide) (aC p92 aN) (by decide +kernel)
lemma p94 : Imp 0xf00f00f00 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p95 : Imp 0xb2cb00 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p96 : Imp 0xf3cf00 6 := pOne [(0xb2cb00,5)] (by decide) (aC p95 aN) (by decide +kernel)
lemma p97 : Imp 0xd00d00d00 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p98 : Imp 0xd00d34d00 5 := pOne [(0xd00d00d00,4)] (by decide) (aC p97 aN) (by decide +kernel)
lemma p99 : Imp 0x70001c700 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p100 : Imp 0x70071c700 7 := pOne [(0x70001c700,6)] (by decide) (aC p99 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p101 : Imp 0xf00f3cf00 10 := pOne [(0xf00f3c000,8),(0xf00f00f00,7),(0xf0003cf00,7),(0xf3cf00,6),(0xe00e38e00,8),(0xd00d34d00,5),(0x70071c700,7)] (by decide) (aC p1 (aC p94 (aC p89 (aC p96 (aC p58 (aC p98 (aC p100 aN))))))) (by decide +kernel)
lemma p102 : Imp 0xb40b6db40 9 := pOne [(0xb40b6d000,8)] (by decide) (aC p15 aN) (by decide +kernel)
lemma p103 : Imp 0x740740740 8 := pOne [(0x640640640,7)] (by decide) (aC p73 aN) (by decide +kernel)
lemma p104 : Imp 0x74001d740 7 := pOne [(0x70001c700,6)] (by decide) (aC p99 aN) (by decide +kernel)
lemma p105 : Imp 0x75d740 8 := pOne [(0x34d340,7)] (by decide) (aC p91 aN) (by decide +kernel)
lemma p106 : Imp 0x540540540 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p107 : Imp 0x540555540 8 := pOne [(0x540540540,7)] (by decide) (aC p106 aN) (by decide +kernel)
lemma p108 : Imp 0x34034d340 8 := pOne [(0x34034d000,7)] (by decide) (aC p23 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p109 : Imp 0x74075d740 10 := pOne [(0x74075d000,8),(0x740740740,8),(0x74001d740,7),(0x75d740,8),(0x70071c700,7),(0x640659640,8),(0x540555540,8),(0x34034d340,8)] (by decide) (aC p37 (aC p103 (aC p104 (aC p105 (aC p100 (aC p62 (aC p107 (aC p108 aN)))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p110 : Imp 0xf40f7df40 12 := pOne [(0xf40f7d000,9),(0xf4003df40,8),(0xf7df40,9),(0xf00f3cf00,10),(0xe40e79e40,10),(0xb40b6db40,9),(0x74075d740,10)] (by decide) (aC p47 (aC p90 (aC p93 (aC p101 (aC p63 (aC p102 (aC p109 aN))))))) (by decide +kernel)
lemma p111 : Imp 0xf00f3cf3c 12 := pOne [(0xf00f3c03c,11)] (by decide) (aC p14 aN) (by decide +kernel)
lemma p112 : Imp 0x34034d 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p113 : Imp 0x74075d 7 := pOne [(0x34034d,6)] (by decide) (aC p112 aN) (by decide +kernel)
lemma p114 : Imp 0x70000071c 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p115 : Imp 0x70070071c 6 := pOne [(0x70000071c,5)] (by decide) (aC p114 aN) (by decide +kernel)
lemma p116 : Imp 0x540540555 8 := pOne [(0x540540540,7)] (by decide) (aC p106 aN) (by decide +kernel)
lemma p117 : Imp 0x340340340 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p118 : Imp 0x34034034d 8 := pOne [(0x340340340,7)] (by decide) (aC p117 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p119 : Imp 0x74074075d 10 := pOne [(0x740740740,8),(0x74074001d,7),(0x74075d,7),(0x70070071c,6),(0x640640659,8),(0x540540555,8),(0x34034034d,8)] (by decide) (aC p103 (aC p39 (aC p113 (aC p115 (aC p74 (aC p116 (aC p118 aN))))))) (by decide +kernel)
lemma p120 : Imp 0xd34d 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p121 : Imp 0x1d75d 7 := pOne [(0xd34d,6)] (by decide) (aC p120 aN) (by decide +kernel)
lemma p122 : Imp 0x70001c71c 8 := pOne [(0x70001c01c,7)] (by decide) (aC p12 aN) (by decide +kernel)
lemma p123 : Imp 0x540000555 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p124 : Imp 0x540015555 6 := pOne [(0x540000555,5)] (by decide) (aC p123 aN) (by decide +kernel)
lemma p125 : Imp 0x34000d34d 8 := pOne [(0x34000d00d,7)] (by decide) (aC p49 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p126 : Imp 0x74001d75d 10 := pOne [(0x74001d740,7),(0x74001d01d,8),(0x1d75d,7),(0x70001c71c,8),(0x640019659,8),(0x540015555,6),(0x34000d34d,8)] (by decide) (aC p104 (aC p40 (aC p121 (aC p122 (aC p81 (aC p124 (aC p125 aN))))))) (by decide +kernel)
lemma p127 : Imp 0x75d75d 9 := pOne [(0x75d740,8)] (by decide) (aC p105 aN) (by decide +kernel)
lemma p128 : Imp 0x70071c71c 9 := pOne [(0x70071c01c,8)] (by decide) (aC p13 aN) (by decide +kernel)
lemma p129 : Imp 0x540555555 9 := pOne [(0x540555540,8)] (by decide) (aC p107 aN) (by decide +kernel)
lemma p130 : Imp 0x34034d34d 9 := pOne [(0x34034d340,8)] (by decide) (aC p108 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p131 : Imp 0x74075d75d 12 := pOne [(0x74075d740,10),(0x74075d01d,10),(0x74074075d,10),(0x74001d75d,10),(0x75d75d,9),(0x70071c71c,9),(0x640659659,9),(0x540555555,9),(0x34034d34d,9)] (by decide) (aC p109 (aC p44 (aC p119 (aC p126 (aC p127 (aC p128 (aC p87 (aC p129 (aC p130 aN))))))))) (by decide +kernel)
lemma p132 : Imp 0x3df7d 9 := pOne [(0x39e79,8)] (by decide) (aC p77 aN) (by decide +kernel)
lemma p133 : Imp 0xf00000f3c 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p134 : Imp 0x2cb2c 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p135 : Imp 0x3cf3c 6 := pOne [(0x2cb2c,5)] (by decide) (aC p134 aN) (by decide +kernel)
lemma p136 : Imp 0xd00000d34 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p137 : Imp 0xd00034d34 5 := pOne [(0xd00000d34,4)] (by decide) (aC p136 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p138 : Imp 0xf0003cf3c 10 := pOne [(0xf0003cf00,7),(0xf0003c03c,8),(0xf00000f3c,7),(0x3cf3c,6),(0xe00038e38,7),(0xd00034d34,5),(0x70001c71c,8)] (by decide) (aC p89 (aC p5 (aC p133 (aC p135 (aC p78 (aC p137 (aC p122 aN))))))) (by decide +kernel)
lemma p139 : Imp 0xb4002db6d 9 := pOne [(0xb4002d02d,8)] (by decide) (aC p18 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p140 : Imp 0xf4003df7d 12 := pOne [(0xf4003df40,8),(0xf4003d03d,9),(0x3df7d,9),(0xf0003cf3c,10),(0xe40039e79,10),(0xb4002db6d,9),(0x74001d75d,10)] (by decide) (aC p90 (aC p45 (aC p132 (aC p138 (aC p82 (aC p139 (aC p126 aN))))))) (by decide +kernel)
lemma p141 : Imp 0xb40b6db6d 12 := pOne [(0xb40b6d02d,11)] (by decide) (aC p25 aN) (by decide +kernel)
lemma p142 : Imp 0x940965 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p143 : Imp 0xd40d75 6 := pOne [(0x940965,5)] (by decide) (aC p142 aN) (by decide +kernel)
lemma p144 : Imp 0xd00d00d34 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p145 : Imp 0x940940965 6 := pOne [(0x940940025,5)] (by decide) (aC p16 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p146 : Imp 0xd40d40d75 10 := pOne [(0xd40d40035,7),(0xd40d75,6),(0xd00d00d34,7),(0xc40c40c71,8),(0x940940965,6),(0x540540555,8)] (by decide) (aC p51 (aC p143 (aC p144 (aC p70 (aC p145 (aC p116 aN)))))) (by decide +kernel)
lemma p147 : Imp 0xd40d75d75 11 := pOne [(0xd40d40d75,10)] (by decide) (aC p146 aN) (by decide +kernel)
lemma p148 : Imp 0xb40b6d 7 := pOne [(0xa40a69,6)] (by decide) (aC p66 aN) (by decide +kernel)
lemma p149 : Imp 0x2db6d 8 := pOne [(0x29a69,7)] (by decide) (aC p76 aN) (by decide +kernel)
lemma p150 : Imp 0xa69a69 8 := pOne [(0xa69029,7)] (by decide) (aC p31 aN) (by decide +kernel)
lemma p151 : Imp 0x965965 6 := pOne [(0x940965,5)] (by decide) (aC p142 aN) (by decide +kernel)
lemma p152 : Imp 0x34d34d 8 := pOne [(0x34d340,7)] (by decide) (aC p91 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p153 : Imp 0xb6db6d 10 := pOne [(0xb6db40,8),(0xb6d02d,8),(0xb40b6d,7),(0x2db6d,8),(0xa69a69,8),(0x965965,6),(0x34d34d,8)] (by decide) (aC p92 (aC p19 (aC p148 (aC p149 (aC p150 (aC p151 (aC p152 aN))))))) (by decide +kernel)
lemma p154 : Imp 0xf7df7d 11 := pOne [(0xb6db6d,10)] (by decide) (aC p153 aN) (by decide +kernel)
lemma p155 : Imp 0xb00b2c 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p156 : Imp 0xf00f3c 6 := pOne [(0xb00b2c,5)] (by decide) (aC p155 aN) (by decide +kernel)
lemma p157 : Imp 0xb00b00b2c 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p158 : Imp 0xf00f00f3c 10 := pOne [(0xf00f00f00,7),(0xf00f0003c,6),(0xf00000f3c,7),(0xf00f3c,6),(0xe00e00e38,6),(0xd00d00d34,7),(0xb00b00b2c,7),(0x70070071c,6)] (by decide) (aC p94 (aC p3 (aC p133 (aC p156 (aC p69 (aC p144 (aC p157 (aC p115 aN)))))))) (by decide +kernel)
lemma p159 : Imp 0xf40f40f7d 11 := pOne [(0xf00f00f3c,10)] (by decide) (aC p158 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p160 : Imp 0xb40b40b6d 10 := pOne [(0xb40b4002d,6),(0xb40b6d,7),(0xb00b00b2c,7),(0xa40a40a69,8),(0x940940965,6),(0x34034034d,8)] (by decide) (aC p17 (aC p148 (aC p157 (aC p72 (aC p145 (aC p118 aN)))))) (by decide +kernel)
def q161 : List (ℕ × ℕ) := [(0xf40f7d03d,13),(0xe40e79e79,12),(0xf40f7df40,12),(0xf00f3cf3c,12),(0x74075d75d,12),(0xf4003df7d,12),(0xb40b6db6d,12),(0xb40b6d02d,11),(0xf00f3c03c,11),(0xd40d75d75,11),(0xf7df7d,11),(0xf40f40f7d,11),(0xb6db6d,10),(0xe40e79039,10),(0x74075d01d,10),(0xd40d40d75,10),(0xf00f00f3c,10),(0x74075d740,10),(0xe40e40e79,10),(0xb40b40b6d,10),(0xe40e79e40,10),(0xf00f3cf00,10),(0x74074075d,10),(0x74001d75d,10),(0xf0003cf3c,10),(0xe40039e79,10),(0xb4002db6d,9),(0xf4003d03d,9),(0xe79e79,9),(0x75d75d,9),(0xf40f7d000,9),(0xf7df40,9),(0xe00e38e38,9),(0xf7d03d,9),(0xc40c71c71,9),(0xa40a69a69,9),(0x34034d34d,9),(0x70071c71c,9),(0xb40b6db40,9),(0x540555555,9),(0x3df7d,9),(0x640659659,9),(0x70001c71c,8),(0xf0003c03c,8),(0x34000d34d,8),(0x640019659,8),(0xe40039039,8),(0xa40029a69,8),(0x540540555,8),(0x2db6d,8),(0xb6db40,8),(0x39e79,8),(0x75d01d,8),(0xb4002d02d,8),(0x74001d01d,8),(0xe40000e79,8),(0xb6d02d,8),(0xe79039,8),(0xf3c03c,8),(0xa69a69,8),(0x34d34d,8),(0x75d740,8),(0x540555540,8),(0xc40031c71,8),(0x70071c01c,8),(0xb40b6d000,8),(0xa40a69029,8),(0xb00b2c02c,8),(0x74075d000,8),(0xe00e38038,8),(0x34034d340,8),(0x640659019,8),(0xe40e79000,8),(0xf00f3c000,8),(0x640659640,8),(0xc40c40c71,8),(0xa40a40a69,8),(0x640640659,8),(0x34034034d,8),(0x740740740,8)]
set_option maxHeartbeats 0 in
lemma c161_0 : chk q161 0xf40f7df7d 14 0x7000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_1 : chk q161 0xf40f7df7d 14 0x8000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_2 : chk q161 0xf40f7df7d 14 0x10000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_3 : chk q161 0xf40f7df7d 14 0x20000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_4 : chk q161 0xf40f7df7d 14 0x1c0000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_5 : chk q161 0xf40f7df7d 14 0x200000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_6 : chk q161 0xf40f7df7d 14 0x400000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_7 : chk q161 0xf40f7df7d 14 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_8 : chk q161 0xf40f7df7d 14 0x7000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_9 : chk q161 0xf40f7df7d 14 0x8000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_10 : chk q161 0xf40f7df7d 14 0x70000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_11 : chk q161 0xf40f7df7d 14 0x180000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_12 : chk q161 0xf40f7df7d 14 0x400200000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_13 : chk q161 0xf40f7df7d 14 0x800000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_14 : chk q161 0xf40f7df7d 14 0x7ff000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_15 : chk q161 0xf40f7df7d 14 0x800000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_16 : chk q161 0xf40f7df7d 14 0x1000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_17 : chk q161 0xf40f7df7d 14 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_18 : chk q161 0xf40f7df7d 14 0x1c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_19 : chk q161 0xf40f7df7d 14 0x20000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_20 : chk q161 0xf40f7df7d 14 0x7f00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_21 : chk q161 0xf40f7df7d 14 0x1f8000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_22 : chk q161 0xf40f7df7d 14 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_23 : chk q161 0xf40f7df7d 14 0x7c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_24 : chk q161 0xf40f7df7d 14 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_25 : chk q161 0xf40f7df7d 14 0xf00003ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_26 : chk q161 0xf40f7df7d 14 0x7fc00003ff00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_27 : chk q161 0xf40f7df7d 14 0x1ff000003800000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c161_28 : chk q161 0xf40f7df7d 14 0x300000003c0000003f0000003fc00000200000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p161 : Imp 0xf40f7df7d 15 := pChk q161 [(0x7000000000,FF,1),(0x8000000000,FF,1),(0x10000000000,FF,1),(0x20000000000,FF,1),(0x1c0000000000,FF,1),(0x200000000000,FF,1),(0x400000000000,FF,1),(0x800000000000,FF,1),(0x7000000000000,FF,1),(0x8000000000000,FF,1),(0x70000000000000,FF,1),(0x180000000000000,FF,1),(0x400200000000000000,FF,1),(0x800000000000000000,FF,1),(0x7ff000000000000000000,FF,1),(0x800000000000000000000,FF,1),(0x1000000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x1c000000000000000000000,FF,1),(0x20000000000000000000000,FF,1),(0x7f00000000000000000000000000,FF,1),(0x1f8000000000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x7c0003c00000000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0xf00003ff000000000000000000000000000000000000,FF,1),(0x7fc00003ff00000000000000000000000000000000000000000000,FF,1),(0x1ff000003800000000000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f0000003fc00000200000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p53 (aC p88 (aC p110 (aC p111 (aC p131 (aC p140 (aC p141 (aC p25 (aC p14 (aC p147 (aC p154 (aC p159 (aC p153 (aC p36 (aC p44 (aC p146 (aC p158 (aC p109 (aC p75 (aC p160 (aC p63 (aC p101 (aC p119 (aC p126 (aC p138 (aC p82 (aC p139 (aC p45 (aC p83 (aC p127 (aC p47 (aC p93 (aC p84 (aC p46 (aC p85 (aC p86 (aC p130 (aC p128 (aC p102 (aC p129 (aC p132 (aC p87 (aC p122 (aC p5 (aC p125 (aC p81 (aC p30 (aC p80 (aC p116 (aC p149 (aC p92 (aC p77 (aC p42 (aC p18 (aC p40 (aC p65 (aC p19 (aC p32 (aC p7 (aC p150 (aC p152 (aC p105 (aC p107 (aC p79 (aC p13 (aC p15 (aC p21 (aC p11 (aC p37 (aC p8 (aC p108 (aC p35 (aC p26 (aC p1 (aC p62 (aC p70 (aC p72 (aC p74 (aC p118 (aC p103 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c161_0 (aC c161_1 (aC c161_2 (aC c161_3 (aC c161_4 (aC c161_5 (aC c161_6 (aC c161_7 (aC c161_8 (aC c161_9 (aC c161_10 (aC c161_11 (aC c161_12 (aC c161_13 (aC c161_14 (aC c161_15 (aC c161_16 (aC c161_17 (aC c161_18 (aC c161_19 (aC c161_20 (aC c161_21 (aC c161_22 (aC c161_23 (aC c161_24 (aC c161_25 (aC c161_26 (aC c161_27 (aC c161_28 aN)))))))))))))))))))))))))))))
lemma p162 : Imp 0xf7df7df7d 16 := pOne [(0xf40f7df7d,15)] (by decide) (aC p161 aN) (by decide +kernel)
lemma p163 : Imp 0x3c03cf000 8 := pOne [(0x34034d000,7)] (by decide) (aC p23 aN) (by decide +kernel)
lemma p164 : Imp 0x1c01c0007 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p165 : Imp 0x3c03c000f 6 := pOne [(0x1c01c0007,5)] (by decide) (aC p164 aN) (by decide +kernel)
lemma p166 : Imp 0x38000e00e 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p167 : Imp 0x3c000f00f 8 := pOne [(0x38000e00e,7)] (by decide) (aC p166 aN) (by decide +kernel)
lemma p168 : Imp 0x3cf00f 8 := pOne [(0x34d00d,7)] (by decide) (aC p41 aN) (by decide +kernel)
lemma p169 : Imp 0x38038e00e 8 := pOne [(0x38000e00e,7)] (by decide) (aC p166 aN) (by decide +kernel)
lemma p170 : Imp 0x2cb00b 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p171 : Imp 0x2c02cb00b 8 := pOne [(0x2cb00b,7)] (by decide) (aC p170 aN) (by decide +kernel)
lemma p172 : Imp 0x1c01c7007 6 := pOne [(0x1c01c0007,5)] (by decide) (aC p164 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p173 : Imp 0x3c03cf00f 11 := pOne [(0x3c03cf000,8),(0x3c03c000f,6),(0x3c000f00f,8),(0x3cf00f,8),(0x38038e00e,8),(0x34034d00d,8),(0x2c02cb00b,8),(0x1c01c7007,6)] (by decide) (aC p163 (aC p165 (aC p167 (aC p168 (aC p169 (aC p24 (aC p171 (aC p172 aN)))))))) (by decide +kernel)
lemma p174 : Imp 0xac0aeb000 8 := pOne [(0xa40a69000,7)] (by decide) (aC p20 aN) (by decide +kernel)
lemma p175 : Imp 0x8c08c0023 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p176 : Imp 0xac0ac002b 7 := pOne [(0x8c08c0023,6)] (by decide) (aC p175 aN) (by decide +kernel)
lemma p177 : Imp 0xa8002a02a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p178 : Imp 0xac002b02b 8 := pOne [(0xa8002a02a,7)] (by decide) (aC p177 aN) (by decide +kernel)
lemma p179 : Imp 0xaaa02a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p180 : Imp 0xaeb02b 8 := pOne [(0xaaa02a,7)] (by decide) (aC p179 aN) (by decide +kernel)
lemma p181 : Imp 0xa80aaa02a 8 := pOne [(0xa8002a02a,7)] (by decide) (aC p177 aN) (by decide +kernel)
lemma p182 : Imp 0x8c08e3023 7 := pOne [(0x8c08c0023,6)] (by decide) (aC p175 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p183 : Imp 0xac0aeb02b 10 := pOne [(0xac0aeb000,8),(0xac0ac002b,7),(0xac002b02b,8),(0xaeb02b,8),(0xa80aaa02a,8),(0xa40a69029,8),(0x8c08e3023,7),(0x2c02cb00b,8)] (by decide) (aC p174 (aC p176 (aC p178 (aC p180 (aC p181 (aC p21 (aC p182 (aC p171 aN)))))))) (by decide +kernel)
lemma p184 : Imp 0xb80bae000 8 := pOne [(0xb00b2c000,7)] (by decide) (aC p10 aN) (by decide +kernel)
lemma p185 : Imp 0x980980026 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p186 : Imp 0xb80b8002e 7 := pOne [(0x980980026,6)] (by decide) (aC p185 aN) (by decide +kernel)
lemma p187 : Imp 0xb8002e02e 8 := pOne [(0xb0002c02c,7)] (by decide) (aC p4 aN) (by decide +kernel)
lemma p188 : Imp 0xbae02e 8 := pOne [(0xb2c02c,7)] (by decide) (aC p6 aN) (by decide +kernel)
lemma p189 : Imp 0x9809a6026 7 := pOne [(0x980980026,6)] (by decide) (aC p185 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p190 : Imp 0xb80bae02e 10 := pOne [(0xb80bae000,8),(0xb80b8002e,7),(0xb8002e02e,8),(0xbae02e,8),(0xb00b2c02c,8),(0xa80aaa02a,8),(0x9809a6026,7),(0x38038e00e,8)] (by decide) (aC p184 (aC p186 (aC p187 (aC p188 (aC p11 (aC p181 (aC p189 (aC p169 aN)))))))) (by decide +kernel)
lemma p191 : Imp 0xbc002f02f 9 := pOne [(0xb8002e02e,8)] (by decide) (aC p187 aN) (by decide +kernel)
lemma p192 : Imp 0xbef02f 9 := pOne [(0xbae02e,8)] (by decide) (aC p188 aN) (by decide +kernel)
lemma p193 : Imp 0xbc0bef000 9 := pOne [(0xb80bae000,8)] (by decide) (aC p184 aN) (by decide +kernel)
lemma p194 : Imp 0xbc0bc002f 8 := pOne [(0xb80b8002e,7)] (by decide) (aC p186 aN) (by decide +kernel)
lemma p195 : Imp 0x9c09c0027 7 := pOne [(0x980980026,6)] (by decide) (aC p185 aN) (by decide +kernel)
lemma p196 : Imp 0x9c09e7027 8 := pOne [(0x9c09c0027,7)] (by decide) (aC p195 aN) (by decide +kernel)
def q197 : List (ℕ × ℕ) := [(0xb40b6d02d,11),(0x3c03cf00f,11),(0xac0aeb02b,10),(0xb80bae02e,10),(0xbc002f02f,9),(0xbef02f,9),(0xbc0bef000,9),(0x3cf00f,8),(0xb8002e02e,8),(0xb00b2c02c,8),(0xbae02e,8),(0xb6d02d,8),(0xb4002d02d,8),(0xaeb02b,8),(0x3c03cf000,8),(0x3c000f00f,8),(0xac0aeb000,8),(0xac002b02b,8),(0xb40b6d000,8),(0xb80bae000,8),(0xa80aaa02a,8),(0x2c02cb00b,8),(0x34034d00d,8),(0x38038e00e,8),(0xa40a69029,8),(0x2cb00b,7),(0xa40029029,7),(0x38000e00e,7),(0x34000d00d,7),(0xb2c02c,7),(0xaaa02a,7),(0xa69029,7),(0x34d00d,7),(0xa8002a02a,7),(0xb0002c02c,7),(0x34034d000,7),(0xa40a69000,7),(0xb00b2c000,7),(0xbc0bc002f,8),(0x9c09e7027,8),(0x9c09c0027,7),(0xac0ac002b,7),(0xb80b8002e,7),(0x8c08e3023,7),(0x9809a6026,7),(0x8c08c0023,6),(0x980980026,6)]
set_option maxHeartbeats 0 in
lemma c197_0 : chk q197 0xbc0bef02f 12 0xffc003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c197_1 : chk q197 0xbc0bef02f 12 0x1fc000003ff000003ffc00003fff00003fffc0003ffff0003ff00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c197_2 : chk q197 0xbc0bef02f 12 0x300000003c0000003f00000020000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p197 : Imp 0xbc0bef02f 13 := pChk q197 [(0xffc003fffff000000000,FF,1),(0x1fc000003ff000003ffc00003fff00003fffc0003ffff0003ff00000000000000000000,FF,1),(0x300000003c0000003f00000020000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p25 (aC p173 (aC p183 (aC p190 (aC p191 (aC p192 (aC p193 (aC p168 (aC p187 (aC p11 (aC p188 (aC p19 (aC p18 (aC p180 (aC p163 (aC p167 (aC p174 (aC p178 (aC p15 (aC p184 (aC p181 (aC p171 (aC p24 (aC p169 (aC p21 (aC p170 (aC p29 (aC p166 (aC p49 (aC p6 (aC p179 (aC p31 (aC p41 (aC p177 (aC p4 (aC p23 (aC p20 (aC p10 (aC p194 (aC p196 (aC p195 (aC p176 (aC p186 (aC p182 (aC p189 (aC p175 (aC p185 aN))))))))))))))))))))))))))))))))))))))))))))))) (aC c197_0 (aC c197_1 (aC c197_2 aN)))
lemma p198 : Imp 0xb6db6d02d 12 := pOne [(0xb40b6d02d,11)] (by decide) (aC p25 aN) (by decide +kernel)
lemma p199 : Imp 0xa69029000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p200 : Imp 0xb6d02d000 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p201 : Imp 0xbef02f000 9 := pOne [(0xb6d02d000,8)] (by decide) (aC p200 aN) (by decide +kernel)
lemma p202 : Imp 0xe00e00e 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p203 : Imp 0x2e02e02e 7 := pOne [(0xe00e00e,6)] (by decide) (aC p202 aN) (by decide +kernel)
lemma p204 : Imp 0x2f02f02f 8 := pOne [(0x2e02e02e,7)] (by decide) (aC p203 aN) (by decide +kernel)
lemma p205 : Imp 0xb2c02c000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p206 : Imp 0xbae02e000 7 := pOne [(0xb2c02c000,6)] (by decide) (aC p205 aN) (by decide +kernel)
lemma p207 : Imp 0xb2c02c02c 8 := pOne [(0xb0002c02c,7)] (by decide) (aC p4 aN) (by decide +kernel)
lemma p208 : Imp 0xaaa00002a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p209 : Imp 0xaaa02a02a 8 := pOne [(0xaaa00002a,7)] (by decide) (aC p208 aN) (by decide +kernel)
lemma p210 : Imp 0x9a6000026 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p211 : Imp 0x9a6026026 6 := pOne [(0x9a6000026,5)] (by decide) (aC p210 aN) (by decide +kernel)
lemma p212 : Imp 0x38e00e00e 8 := pOne [(0x38000e00e,7)] (by decide) (aC p166 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p213 : Imp 0xbae02e02e 10 := pOne [(0xbae02e000,7),(0xb8002e02e,8),(0x2e02e02e,7),(0xb2c02c02c,8),(0xaaa02a02a,8),(0x9a6026026,6),(0x38e00e00e,8)] (by decide) (aC p206 (aC p187 (aC p203 (aC p207 (aC p209 (aC p211 (aC p212 aN))))))) (by decide +kernel)
lemma p214 : Imp 0xb6d02d02d 9 := pOne [(0xb6d02d000,8)] (by decide) (aC p200 aN) (by decide +kernel)
lemma p215 : Imp 0xaeb02b000 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p216 : Imp 0xaeb00002b 8 := pOne [(0xaaa00002a,7)] (by decide) (aC p208 aN) (by decide +kernel)
lemma p217 : Imp 0xb00b00b 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p218 : Imp 0x2b02b02b 7 := pOne [(0xb00b00b,6)] (by decide) (aC p217 aN) (by decide +kernel)
lemma p219 : Imp 0xa69029029 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p220 : Imp 0x8e3000023 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p221 : Imp 0x8e3023023 8 := pOne [(0x8e3000023,7)] (by decide) (aC p220 aN) (by decide +kernel)
lemma p222 : Imp 0x2cb00b00b 7 := pOne [(0xb00b00b,6)] (by decide) (aC p217 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p223 : Imp 0xaeb02b02b 10 := pOne [(0xaeb02b000,8),(0xaeb00002b,8),(0xac002b02b,8),(0x2b02b02b,7),(0xaaa02a02a,8),(0xa69029029,8),(0x8e3023023,8),(0x2cb00b00b,7)] (by decide) (aC p215 (aC p216 (aC p178 (aC p218 (aC p209 (aC p219 (aC p221 (aC p222 aN)))))))) (by decide +kernel)
lemma p224 : Imp 0x34d00d000 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p225 : Imp 0x3cf00f000 6 := pOne [(0x34d00d000,5)] (by decide) (aC p224 aN) (by decide +kernel)
lemma p226 : Imp 0x3cf00000f 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p227 : Imp 0xf00f00f 7 := pOne [(0xe00e00e,6)] (by decide) (aC p202 aN) (by decide +kernel)
lemma p228 : Imp 0x1c7000007 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p229 : Imp 0x1c7007007 5 := pOne [(0x1c7000007,4)] (by decide) (aC p228 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p230 : Imp 0x3cf00f00f 10 := pOne [(0x3cf00f000,6),(0x3cf00000f,7),(0x3c000f00f,8),(0xf00f00f,7),(0x38e00e00e,8),(0x2cb00b00b,7),(0x1c7007007,5)] (by decide) (aC p225 (aC p226 (aC p167 (aC p227 (aC p212 (aC p222 (aC p229 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p231 : Imp 0xbef02f02f 12 := pOne [(0xbef02f000,9),(0xbc002f02f,9),(0x2f02f02f,8),(0xbae02e02e,10),(0xb6d02d02d,9),(0xaeb02b02b,10),(0x3cf00f00f,10)] (by decide) (aC p201 (aC p191 (aC p204 (aC p213 (aC p214 (aC p223 (aC p230 aN))))))) (by decide +kernel)
lemma p232 : Imp 0x2cb2c000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p233 : Imp 0x2ebae000 8 := pOne [(0x2cb2c000,7)] (by decide) (aC p232 aN) (by decide +kernel)
lemma p234 : Imp 0x2fbef000 9 := pOne [(0x2ebae000,8)] (by decide) (aC p233 aN) (by decide +kernel)
lemma p235 : Imp 0x2cb0002c 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p236 : Imp 0x2eb8002e 8 := pOne [(0x2cb0002c,7)] (by decide) (aC p235 aN) (by decide +kernel)
lemma p237 : Imp 0x2cb2c02c 8 := pOne [(0x2cb2c000,7)] (by decide) (aC p232 aN) (by decide +kernel)
lemma p238 : Imp 0x2aa8002a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p239 : Imp 0x2aaaa02a 8 := pOne [(0x2aa8002a,7)] (by decide) (aC p238 aN) (by decide +kernel)
lemma p240 : Imp 0x26980026 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p241 : Imp 0x269a6026 8 := pOne [(0x26980026,7)] (by decide) (aC p240 aN) (by decide +kernel)
lemma p242 : Imp 0xe38e00e 7 := pOne [(0xe00e00e,6)] (by decide) (aC p202 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p243 : Imp 0x2ebae02e 10 := pOne [(0x2ebae000,8),(0x2eb8002e,8),(0x2e02e02e,7),(0xbae02e,8),(0x2cb2c02c,8),(0x2aaaa02a,8),(0x269a6026,8),(0xe38e00e,7)] (by decide) (aC p233 (aC p236 (aC p203 (aC p188 (aC p237 (aC p239 (aC p241 (aC p242 aN)))))))) (by decide +kernel)
lemma p244 : Imp 0x2db6d000 8 := pOne [(0x2cb2c000,7)] (by decide) (aC p232 aN) (by decide +kernel)
lemma p245 : Imp 0x2db6d02d 9 := pOne [(0x2db6d000,8)] (by decide) (aC p244 aN) (by decide +kernel)
lemma p246 : Imp 0x29a69000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p247 : Imp 0x2baeb000 7 := pOne [(0x29a69000,6)] (by decide) (aC p246 aN) (by decide +kernel)
lemma p248 : Imp 0x29a69029 8 := pOne [(0xa69029,7)] (by decide) (aC p31 aN) (by decide +kernel)
lemma p249 : Imp 0x238c0023 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p250 : Imp 0x238e3023 6 := pOne [(0x238c0023,5)] (by decide) (aC p249 aN) (by decide +kernel)
lemma p251 : Imp 0xb2cb00b 8 := pOne [(0x2cb00b,7)] (by decide) (aC p170 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p252 : Imp 0x2baeb02b 10 := pOne [(0x2baeb000,7),(0x2b02b02b,7),(0xaeb02b,8),(0x2aaaa02a,8),(0x29a69029,8),(0x238e3023,6),(0xb2cb00b,8)] (by decide) (aC p247 (aC p218 (aC p180 (aC p239 (aC p248 (aC p250 (aC p251 aN))))))) (by decide +kernel)
lemma p253 : Imp 0xd34d000 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p254 : Imp 0xf3cf000 6 := pOne [(0xd34d000,5)] (by decide) (aC p253 aN) (by decide +kernel)
lemma p255 : Imp 0xf3c000f 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p256 : Imp 0x71c0007 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p257 : Imp 0x71c7007 5 := pOne [(0x71c0007,4)] (by decide) (aC p256 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p258 : Imp 0xf3cf00f 10 := pOne [(0xf3cf000,6),(0xf3c000f,7),(0xf00f00f,7),(0x3cf00f,8),(0xe38e00e,7),(0xb2cb00b,8),(0x71c7007,5)] (by decide) (aC p254 (aC p255 (aC p227 (aC p168 (aC p242 (aC p251 (aC p257 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p259 : Imp 0x2fbef02f 12 := pOne [(0x2fbef000,9),(0x2f02f02f,8),(0xbef02f,9),(0x2ebae02e,10),(0x2db6d02d,9),(0x2baeb02b,10),(0xf3cf00f,10)] (by decide) (aC p234 (aC p204 (aC p192 (aC p243 (aC p245 (aC p252 (aC p258 aN))))))) (by decide +kernel)
lemma p260 : Imp 0x3cf3cf00f 12 := pOne [(0x3c03cf00f,11)] (by decide) (aC p173 aN) (by decide +kernel)
lemma p261 : Imp 0xbaebae000 9 := pOne [(0xb80bae000,8)] (by decide) (aC p184 aN) (by decide +kernel)
lemma p262 : Imp 0xb2cb00000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p263 : Imp 0xbaeb80000 7 := pOne [(0xb2cb00000,6)] (by decide) (aC p262 aN) (by decide +kernel)
lemma p264 : Imp 0xb2cb0002c 8 := pOne [(0x2cb0002c,7)] (by decide) (aC p235 aN) (by decide +kernel)
lemma p265 : Imp 0xaaaa8002a 8 := pOne [(0xaaa00002a,7)] (by decide) (aC p208 aN) (by decide +kernel)
lemma p266 : Imp 0x9a6980026 8 := pOne [(0x26980026,7)] (by decide) (aC p240 aN) (by decide +kernel)
lemma p267 : Imp 0x38e00000e 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p268 : Imp 0x38e38000e 6 := pOne [(0x38e00000e,5)] (by decide) (aC p267 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p269 : Imp 0xbaeb8002e 10 := pOne [(0xbaeb80000,7),(0xb80b8002e,7),(0x2eb8002e,8),(0xb2cb0002c,8),(0xaaaa8002a,8),(0x9a6980026,8),(0x38e38000e,6)] (by decide) (aC p263 (aC p186 (aC p236 (aC p264 (aC p265 (aC p266 (aC p268 aN))))))) (by decide +kernel)
lemma p270 : Imp 0xb2cb2c000 8 := pOne [(0xb00b2c000,7)] (by decide) (aC p10 aN) (by decide +kernel)
lemma p271 : Imp 0xb2cb2c02c 9 := pOne [(0xb2cb2c000,8)] (by decide) (aC p270 aN) (by decide +kernel)
lemma p272 : Imp 0xaaaaaa02a 9 := pOne [(0xaaaa8002a,8)] (by decide) (aC p265 aN) (by decide +kernel)
lemma p273 : Imp 0x9a69a6026 9 := pOne [(0x9a6980026,8)] (by decide) (aC p266 aN) (by decide +kernel)
lemma p274 : Imp 0x38e38e00e 9 := pOne [(0x38e00e00e,8)] (by decide) (aC p212 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p275 : Imp 0xbaebae02e 12 := pOne [(0xbaebae000,9),(0xbaeb8002e,10),(0xbae02e02e,10),(0xb80bae02e,10),(0x2ebae02e,10),(0xb2cb2c02c,9),(0xaaaaaa02a,9),(0x9a69a6026,9),(0x38e38e00e,9)] (by decide) (aC p261 (aC p269 (aC p213 (aC p190 (aC p243 (aC p271 (aC p272 (aC p273 (aC p274 aN))))))))) (by decide +kernel)
lemma p276 : Imp 0xaebaeb000 9 := pOne [(0xaeb02b000,8)] (by decide) (aC p215 aN) (by decide +kernel)
lemma p277 : Imp 0xa69a40000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p278 : Imp 0xaebac0000 7 := pOne [(0xa69a40000,6)] (by decide) (aC p277 aN) (by decide +kernel)
lemma p279 : Imp 0xa69000029 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p280 : Imp 0xa69a40029 8 := pOne [(0xa69000029,7)] (by decide) (aC p279 aN) (by decide +kernel)
lemma p281 : Imp 0x8e38c0023 8 := pOne [(0x8e3000023,7)] (by decide) (aC p220 aN) (by decide +kernel)
lemma p282 : Imp 0xb2c000b 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p283 : Imp 0x2cb2c000b 6 := pOne [(0xb2c000b,5)] (by decide) (aC p282 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p284 : Imp 0xaebac002b 10 := pOne [(0xaebac0000,7),(0xaeb00002b,8),(0xac0ac002b,7),(0xaaaa8002a,8),(0xa69a40029,8),(0x8e38c0023,8),(0x2cb2c000b,6)] (by decide) (aC p278 (aC p216 (aC p176 (aC p265 (aC p280 (aC p281 (aC p283 aN))))))) (by decide +kernel)
lemma p285 : Imp 0xa69a69000 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p286 : Imp 0xa69a69029 9 := pOne [(0xa69a69000,8)] (by decide) (aC p285 aN) (by decide +kernel)
lemma p287 : Imp 0x8e38e3023 9 := pOne [(0x8e38c0023,8)] (by decide) (aC p281 aN) (by decide +kernel)
lemma p288 : Imp 0x2cb2cb00b 9 := pOne [(0x2c02cb00b,8)] (by decide) (aC p171 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p289 : Imp 0xaebaeb02b 12 := pOne [(0xaebaeb000,9),(0xaebac002b,10),(0xaeb02b02b,10),(0xac0aeb02b,10),(0x2baeb02b,10),(0xaaaaaa02a,9),(0xa69a69029,9),(0x8e38e3023,9),(0x2cb2cb00b,9)] (by decide) (aC p276 (aC p284 (aC p223 (aC p183 (aC p252 (aC p272 (aC p286 (aC p287 (aC p288 aN))))))))) (by decide +kernel)
lemma p290 : Imp 0x965940000 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p291 : Imp 0x9e79c0000 6 := pOne [(0x965940000,5)] (by decide) (aC p290 aN) (by decide +kernel)
lemma p292 : Imp 0x965940025 6 := pOne [(0x965940000,5)] (by decide) (aC p290 aN) (by decide +kernel)
lemma p293 : Imp 0x1c71c0007 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p294 : Imp 0x9e79c0027 10 := pOne [(0x9e79c0000,6),(0x9c09c0027,7),(0x9a6980026,8),(0x965940025,6),(0x8e38c0023,8),(0x1c71c0007,7)] (by decide) (aC p291 (aC p195 (aC p266 (aC p292 (aC p281 (aC p293 aN)))))) (by decide +kernel)
lemma p295 : Imp 0x9e79e7027 11 := pOne [(0x9e79c0027,10)] (by decide) (aC p294 aN) (by decide +kernel)
lemma p296 : Imp 0xb6db40000 7 := pOne [(0xb2cb00000,6)] (by decide) (aC p262 aN) (by decide +kernel)
lemma p297 : Imp 0x965965000 6 := pOne [(0x965940000,5)] (by decide) (aC p290 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p298 : Imp 0xb6db6d000 10 := pOne [(0xb6db40000,7),(0xb6d02d000,8),(0xb40b6d000,8),(0x2db6d000,8),(0xb2cb2c000,8),(0xa69a69000,8),(0x965965000,6)] (by decide) (aC p296 (aC p200 (aC p15 (aC p244 (aC p270 (aC p285 (aC p297 aN))))))) (by decide +kernel)
lemma p299 : Imp 0xbefbef000 11 := pOne [(0xb6db6d000,10)] (by decide) (aC p298 aN) (by decide +kernel)
lemma p300 : Imp 0xbefbc002f 11 := pOne [(0xbaeb8002e,10)] (by decide) (aC p269 aN) (by decide +kernel)
lemma p301 : Imp 0x34d340000 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p302 : Imp 0x3cf3c0000 6 := pOne [(0x34d340000,5)] (by decide) (aC p301 aN) (by decide +kernel)
lemma p303 : Imp 0x34d34000d 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p304 : Imp 0x3cf3c000f 10 := pOne [(0x3cf3c0000,6),(0x3cf00000f,7),(0x3c03c000f,6),(0xf3c000f,7),(0x38e38000e,6),(0x34d34000d,7),(0x2cb2c000b,6),(0x1c71c0007,7)] (by decide) (aC p302 (aC p226 (aC p165 (aC p255 (aC p268 (aC p303 (aC p283 (aC p293 aN)))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p305 : Imp 0xb6db4002d 10 := pOne [(0xb6db40000,7),(0xb40b4002d,6),(0xb2cb0002c,8),(0xa69a40029,8),(0x965940025,6),(0x34d34000d,7)] (by decide) (aC p296 (aC p17 (aC p264 (aC p280 (aC p292 (aC p303 aN)))))) (by decide +kernel)
def q306 : List (ℕ × ℕ) := [(0xbc0bef02f,13),(0xb6db6d02d,12),(0xbef02f02f,12),(0x2fbef02f,12),(0x3cf3cf00f,12),(0xbaebae02e,12),(0xaebaeb02b,12),(0xb40b6d02d,11),(0x3c03cf00f,11),(0x9e79e7027,11),(0xbefbef000,11),(0xbefbc002f,11),(0x9e79c0027,10),(0xac0aeb02b,10),(0x3cf3c000f,10),(0xbae02e02e,10),(0xaeb02b02b,10),(0xf3cf00f,10),(0x3cf00f00f,10),(0x2baeb02b,10),(0x2ebae02e,10),(0xb80bae02e,10),(0xb6db6d000,10),(0xaebac002b,10),(0xb6db4002d,10),(0xbaeb8002e,10),(0xbaebae000,9),(0x9a69a6026,9),(0xbef02f000,9),(0xa69a69029,9),(0xaaaaaa02a,9),(0xaebaeb000,9),(0x2db6d02d,9),(0x2fbef000,9),(0xb2cb2c02c,9),(0xb6d02d02d,9),(0x2cb2cb00b,9),(0xbc002f02f,9),(0xbc0bef000,9),(0x38e38e00e,9),(0xbef02f,9),(0x8e38e3023,9),(0xac002b02b,8),(0x3c000f00f,8),(0x2aaaa02a,8),(0xb4002d02d,8),(0xb8002e02e,8),(0x3c03cf000,8),(0xac0aeb000,8),(0x2cb2c02c,8),(0x29a69029,8),(0x269a6026,8),(0x3cf00f,8),(0xb2cb00b,8),(0xaeb02b,8),(0x2ebae000,8),(0xa80aaa02a,8),(0x2db6d000,8),(0x2eb8002e,8),(0xb6d02d,8),(0xbae02e,8),(0xb40b6d000,8),(0xb2cb2c000,8),(0xa69a69000,8),(0xb2cb0002c,8),(0xaaaa8002a,8),(0xa69a40029,8),(0x9a6980026,8),(0x8e38c0023,8),(0xb2c02c02c,8),(0xaaa02a02a,8),(0xa69029029,8),(0x8e3023023,8),(0x38e00e00e,8),(0xb6d02d000,8),(0xaeb02b000,8),(0xaeb00002b,8),(0xb00b2c02c,8),(0xa40a69029,8),(0xb80bae000,8)]
set_option maxHeartbeats 0 in
lemma c306_0 : chk q306 0xbefbef02f 14 0x7000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_1 : chk q306 0xbefbef02f 14 0x8000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_2 : chk q306 0xbefbef02f 14 0x10000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_3 : chk q306 0xbefbef02f 14 0x20000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_4 : chk q306 0xbefbef02f 14 0x1c0000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_5 : chk q306 0xbefbef02f 14 0x200000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_6 : chk q306 0xbefbef02f 14 0x400000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_7 : chk q306 0xbefbef02f 14 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_8 : chk q306 0xbefbef02f 14 0x1000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_9 : chk q306 0xbefbef02f 14 0x2000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_10 : chk q306 0xbefbef02f 14 0x4000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_11 : chk q306 0xbefbef02f 14 0x8000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_12 : chk q306 0xbefbef02f 14 0x1f0000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_13 : chk q306 0xbefbef02f 14 0x10003ffffc00200000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_14 : chk q306 0xbefbef02f 14 0x600000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_15 : chk q306 0xbefbef02f 14 0x800000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_16 : chk q306 0xbefbef02f 14 0x7000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_17 : chk q306 0xbefbef02f 14 0x18000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_18 : chk q306 0xbefbef02f 14 0x60000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_19 : chk q306 0xbefbef02f 14 0x180000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_20 : chk q306 0xbefbef02f 14 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_21 : chk q306 0xbefbef02f 14 0x7c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_22 : chk q306 0xbefbef02f 14 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_23 : chk q306 0xbefbef02f 14 0x1ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_24 : chk q306 0xbefbef02f 14 0x200000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_25 : chk q306 0xbefbef02f 14 0x7f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_26 : chk q306 0xbefbef02f 14 0x1800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_27 : chk q306 0xbefbef02f 14 0x2000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_28 : chk q306 0xbefbef02f 14 0x1ffc00003c000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_29 : chk q306 0xbefbef02f 14 0x7c000003ff000002000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c306_30 : chk q306 0xbefbef02f 14 0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p306 : Imp 0xbefbef02f 15 := pChk q306 [(0x7000000000,FF,1),(0x8000000000,FF,1),(0x10000000000,FF,1),(0x20000000000,FF,1),(0x1c0000000000,FF,1),(0x200000000000,FF,1),(0x400000000000,FF,1),(0x800000000000,FF,1),(0x1000000000000,FF,1),(0x2000000000000,FF,1),(0x4000000000000,FF,1),(0x8000000000000,FF,1),(0x1f0000000000000,FF,1),(0x10003ffffc00200000000000000,FF,1),(0x600000000000000000000000000,FF,1),(0x800000000000000000000000000,FF,1),(0x7000000000000000000000000000,FF,1),(0x18000000000000000000000000000,FF,1),(0x60000000000000000000000000000,FF,1),(0x180000000000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x7c0003c00000000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0x1ff000000000000000000000000000000000000,FF,1),(0x200000000000000000000000000000000000000,FF,1),(0x7f0000000000000000000000000000000000000000000,FF,1),(0x1800000000000000000000000000000000000000000000,FF,1),(0x2000000000000000000000000000000000000000000000,FF,1),(0x1ffc00003c000000000000000000000000000000000000000000000,FF,1),(0x7c000003ff000002000000000000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p197 (aC p198 (aC p231 (aC p259 (aC p260 (aC p275 (aC p289 (aC p25 (aC p173 (aC p295 (aC p299 (aC p300 (aC p294 (aC p183 (aC p304 (aC p213 (aC p223 (aC p258 (aC p230 (aC p252 (aC p243 (aC p190 (aC p298 (aC p284 (aC p305 (aC p269 (aC p261 (aC p273 (aC p201 (aC p286 (aC p272 (aC p276 (aC p245 (aC p234 (aC p271 (aC p214 (aC p288 (aC p191 (aC p193 (aC p274 (aC p192 (aC p287 (aC p178 (aC p167 (aC p239 (aC p18 (aC p187 (aC p163 (aC p174 (aC p237 (aC p248 (aC p241 (aC p168 (aC p251 (aC p180 (aC p233 (aC p181 (aC p244 (aC p236 (aC p19 (aC p188 (aC p15 (aC p270 (aC p285 (aC p264 (aC p265 (aC p280 (aC p266 (aC p281 (aC p207 (aC p209 (aC p219 (aC p221 (aC p212 (aC p200 (aC p215 (aC p216 (aC p11 (aC p21 (aC p184 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c306_0 (aC c306_1 (aC c306_2 (aC c306_3 (aC c306_4 (aC c306_5 (aC c306_6 (aC c306_7 (aC c306_8 (aC c306_9 (aC c306_10 (aC c306_11 (aC c306_12 (aC c306_13 (aC c306_14 (aC c306_15 (aC c306_16 (aC c306_17 (aC c306_18 (aC c306_19 (aC c306_20 (aC c306_21 (aC c306_22 (aC c306_23 (aC c306_24 (aC c306_25 (aC c306_26 (aC c306_27 (aC c306_28 (aC c306_29 (aC c306_30 aN)))))))))))))))))))))))))))))))
lemma p307 : Imp 0xffffff03f 16 := pOne [(0xbefbef02f,15)] (by decide) (aC p306 aN) (by decide +kernel)
lemma p308 : Imp 0xe38e00000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p309 : Imp 0xe79e40000 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p310 : Imp 0xe79e79000 9 := pOne [(0xe79e40000,8)] (by decide) (aC p309 aN) (by decide +kernel)
lemma p311 : Imp 0xc71000c40 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p312 : Imp 0xe79000e40 8 := pOne [(0xc71000c40,7)] (by decide) (aC p311 aN) (by decide +kernel)
lemma p313 : Imp 0x29a40a40 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p314 : Imp 0x39e40e40 6 := pOne [(0x29a40a40,5)] (by decide) (aC p313 aN) (by decide +kernel)
lemma p315 : Imp 0xe38e00e00 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p316 : Imp 0xc71c40c40 8 := pOne [(0xc71000c40,7)] (by decide) (aC p311 aN) (by decide +kernel)
lemma p317 : Imp 0xa69a40a40 7 := pOne [(0xa69a40000,6)] (by decide) (aC p277 aN) (by decide +kernel)
lemma p318 : Imp 0x659640000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p319 : Imp 0x659640640 8 := pOne [(0x659640000,7)] (by decide) (aC p318 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p320 : Imp 0xe79e40e40 10 := pOne [(0xe79e40000,8),(0xe79000e40,8),(0x39e40e40,6),(0xe38e00e00,8),(0xc71c40c40,8),(0xa69a40a40,7),(0x659640640,8)] (by decide) (aC p309 (aC p312 (aC p314 (aC p315 (aC p316 (aC p317 (aC p319 aN))))))) (by decide +kernel)
lemma p321 : Imp 0xe79039000 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p322 : Imp 0x29029a40 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p323 : Imp 0x39039e40 6 := pOne [(0x29029a40,5)] (by decide) (aC p322 aN) (by decide +kernel)
lemma p324 : Imp 0xe38000e00 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p325 : Imp 0xe38038e00 7 := pOne [(0xe38000e00,6)] (by decide) (aC p324 aN) (by decide +kernel)
lemma p326 : Imp 0xc71031c40 8 := pOne [(0xc71000c40,7)] (by decide) (aC p311 aN) (by decide +kernel)
lemma p327 : Imp 0xa69029a40 8 := pOne [(0xa69029000,7)] (by decide) (aC p199 aN) (by decide +kernel)
lemma p328 : Imp 0x659019000 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p329 : Imp 0x659019640 8 := pOne [(0x659019000,7)] (by decide) (aC p328 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p330 : Imp 0xe79039e40 10 := pOne [(0xe79039000,8),(0xe79000e40,8),(0xe40039e40,7),(0x39039e40,6),(0xe38038e00,7),(0xc71031c40,8),(0xa69029a40,8),(0x659019640,8)] (by decide) (aC p321 (aC p312 (aC p55 (aC p323 (aC p325 (aC p326 (aC p327 (aC p329 aN)))))))) (by decide +kernel)
lemma p331 : Imp 0x39e79000 7 := pOne [(0x29a69000,6)] (by decide) (aC p246 aN) (by decide +kernel)
lemma p332 : Imp 0x39e79e40 8 := pOne [(0x39e79000,7)] (by decide) (aC p331 aN) (by decide +kernel)
lemma p333 : Imp 0xe38e38000 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p334 : Imp 0xe38e38e00 9 := pOne [(0xe38e38000,8)] (by decide) (aC p333 aN) (by decide +kernel)
lemma p335 : Imp 0xc71c71c40 9 := pOne [(0xc71c40c40,8)] (by decide) (aC p316 aN) (by decide +kernel)
lemma p336 : Imp 0xa69a69a40 9 := pOne [(0xa69a69000,8)] (by decide) (aC p285 aN) (by decide +kernel)
lemma p337 : Imp 0x659659000 8 := pOne [(0x659640000,7)] (by decide) (aC p318 aN) (by decide +kernel)
lemma p338 : Imp 0x659659640 9 := pOne [(0x659659000,8)] (by decide) (aC p337 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p339 : Imp 0xe79e79e40 12 := pOne [(0xe79e79000,9),(0xe79e40e40,10),(0xe79039e40,10),(0xe40e79e40,10),(0x39e79e40,8),(0xe38e38e00,9),(0xc71c71c40,9),(0xa69a69a40,9),(0x659659640,9)] (by decide) (aC p310 (aC p320 (aC p330 (aC p63 (aC p332 (aC p334 (aC p335 (aC p336 (aC p338 aN))))))))) (by decide +kernel)
lemma p340 : Imp 0xe79000039 8 := pOne [(0xa69000029,7)] (by decide) (aC p279 aN) (by decide +kernel)
lemma p341 : Imp 0x29a40029 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p342 : Imp 0x39e40039 6 := pOne [(0x29a40029,5)] (by decide) (aC p341 aN) (by decide +kernel)
lemma p343 : Imp 0xe38e00038 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p344 : Imp 0xc71c40000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p345 : Imp 0xc71c40031 7 := pOne [(0xc71c40000,6)] (by decide) (aC p344 aN) (by decide +kernel)
lemma p346 : Imp 0x659640019 8 := pOne [(0x659640000,7)] (by decide) (aC p318 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p347 : Imp 0xe79e40039 10 := pOne [(0xe79e40000,8),(0xe79000039,8),(0xe40e40039,7),(0x39e40039,6),(0xe38e00038,8),(0xc71c40031,7),(0xa69a40029,8),(0x659640019,8)] (by decide) (aC p309 (aC p340 (aC p28 (aC p342 (aC p343 (aC p345 (aC p280 (aC p346 aN)))))))) (by decide +kernel)
lemma p348 : Imp 0xe79000e79 9 := pOne [(0xe79000e40,8)] (by decide) (aC p312 aN) (by decide +kernel)
lemma p349 : Imp 0x29000a69 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p350 : Imp 0x39000e79 7 := pOne [(0x29000a69,6)] (by decide) (aC p349 aN) (by decide +kernel)
lemma p351 : Imp 0x39e40e79 8 := pOne [(0x39000e79,7)] (by decide) (aC p350 aN) (by decide +kernel)
lemma p352 : Imp 0xe38e00e38 9 := pOne [(0xe38e00e00,8)] (by decide) (aC p315 aN) (by decide +kernel)
lemma p353 : Imp 0xc71c40c71 9 := pOne [(0xc71c40c40,8)] (by decide) (aC p316 aN) (by decide +kernel)
lemma p354 : Imp 0xa69a40a69 9 := pOne [(0xa69a40029,8)] (by decide) (aC p280 aN) (by decide +kernel)
lemma p355 : Imp 0x659640659 9 := pOne [(0x659640640,8)] (by decide) (aC p319 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p356 : Imp 0xe79e40e79 12 := pOne [(0xe79e40e40,10),(0xe79e40039,10),(0xe79000e79,9),(0xe40e40e79,10),(0x39e40e79,8),(0xe38e00e38,9),(0xc71c40c71,9),(0xa69a40a69,9),(0x659640659,9)] (by decide) (aC p320 (aC p347 (aC p348 (aC p75 (aC p351 (aC p352 (aC p353 (aC p354 (aC p355 aN))))))))) (by decide +kernel)
lemma p357 : Imp 0xe79e79039 11 := pOne [(0xe79e40039,10)] (by decide) (aC p347 aN) (by decide +kernel)
lemma p358 : Imp 0xe79039e79 11 := pOne [(0xe79039e40,10)] (by decide) (aC p330 aN) (by decide +kernel)
lemma p359 : Imp 0x39039e79 9 := pOne [(0x39e79,8)] (by decide) (aC p77 aN) (by decide +kernel)
lemma p360 : Imp 0xe79039039 9 := pOne [(0xe79039000,8)] (by decide) (aC p321 aN) (by decide +kernel)
lemma p361 : Imp 0xc71031c71 9 := pOne [(0xc71031c40,8)] (by decide) (aC p326 aN) (by decide +kernel)
lemma p362 : Imp 0xa69029a69 9 := pOne [(0xa69029a40,8)] (by decide) (aC p327 aN) (by decide +kernel)
lemma p363 : Imp 0x659019659 9 := pOne [(0x659019640,8)] (by decide) (aC p329 aN) (by decide +kernel)
lemma p364 : Imp 0x39e79039 9 := pOne [(0xe79039,8)] (by decide) (aC p32 aN) (by decide +kernel)
lemma p365 : Imp 0xe38e38038 9 := pOne [(0xe38e38000,8)] (by decide) (aC p333 aN) (by decide +kernel)
lemma p366 : Imp 0x29a69a69 9 := pOne [(0x29a69029,8)] (by decide) (aC p248 aN) (by decide +kernel)
lemma p367 : Imp 0x659659019 9 := pOne [(0x659659000,8)] (by decide) (aC p337 aN) (by decide +kernel)
lemma p368 : Imp 0x659000640 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p369 : Imp 0x659000659 8 := pOne [(0x659000640,7)] (by decide) (aC p368 aN) (by decide +kernel)
lemma p370 : Imp 0xc71000c71 8 := pOne [(0xc71000c40,7)] (by decide) (aC p311 aN) (by decide +kernel)
lemma p371 : Imp 0x659019019 8 := pOne [(0x659019000,7)] (by decide) (aC p328 aN) (by decide +kernel)
lemma p372 : Imp 0x29029a69 8 := pOne [(0x29a69,7)] (by decide) (aC p76 aN) (by decide +kernel)
lemma p373 : Imp 0xa69000a69 8 := pOne [(0xa69000029,7)] (by decide) (aC p279 aN) (by decide +kernel)
def q374 : List (ℕ × ℕ) := [(0xe40e79e79,12),(0xe79e79e40,12),(0xe79e40e79,12),(0xe79e79039,11),(0xe79039e79,11),(0xe79e40039,10),(0xe40e79039,10),(0xe79039e40,10),(0xe79e40e40,10),(0xe40e79e40,10),(0xe40e40e79,10),(0xe40039e79,10),(0x39039e79,9),(0xe79039039,9),(0xe00e38e38,9),(0xe79e79,9),(0xe79000e79,9),(0x640659659,9),(0xc71031c71,9),(0xa69029a69,9),(0x659019659,9),(0x39e79039,9),(0xa40a69a69,9),(0xc40c71c71,9),(0xe38e38e00,9),(0xc71c71c40,9),(0xa69a69a40,9),(0x659659640,9),(0xe38e38038,9),(0x659640659,9),(0xa69a40a69,9),(0xc71c40c71,9),(0xe38e00e38,9),(0x29a69a69,9),(0xa69a69029,9),(0xe79e79000,9),(0x659659019,9),(0xe79000e40,8),(0x640640659,8),(0xe40000e79,8),(0x659000659,8),(0x640019659,8),(0xe40039039,8),(0xe79000039,8),(0xe00e38e00,8),(0xa40a69a40,8),(0x640659640,8),(0xe00e38038,8),(0xa40029a69,8),(0xa40a69029,8),(0x640659019,8),(0xe40e79000,8),(0xc40031c71,8),(0xc40c40c71,8),(0xa40a40a69,8),(0xc71000c71,8),(0xe38e38000,8),(0x39e79,8),(0xa69a69000,8),(0x659659000,8),(0xe38e00e00,8),(0xc71c40c40,8),(0x659640640,8),(0xe38e00038,8),(0xe79039,8),(0xa69a40029,8),(0x659640019,8),(0xe79e40000,8),(0xa69a69,8),(0x29a69029,8),(0xc71031c40,8),(0xa69029a40,8),(0x659019640,8),(0xa69029029,8),(0x659019019,8),(0xe79039000,8),(0x29029a69,8),(0xa69000a69,8),(0x29a69,7),(0xc40000c71,7)]
set_option maxHeartbeats 0 in
lemma c374_0 : chk q374 0xe79e79e79 13 0x7ff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c374_1 : chk q374 0xe79e79e79 13 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c374_2 : chk q374 0xe79e79e79 13 0x1f0003ffffc003ff000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c374_3 : chk q374 0xe79e79e79 13 0xfffc0003ffe000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c374_4 : chk q374 0xe79e79e79 13 0xfc000003ff000003ffc00003fff0000300000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c374_5 : chk q374 0xe79e79e79 13 0x300000003c0000003f00000030000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p374 : Imp 0xe79e79e79 14 := pChk q374 [(0x7ff000000000,FF,1),(0x800000000000,FF,1),(0x1f0003ffffc003ff000000000000,FF,1),(0xfffc0003ffe000000000000000000000000000,FF,1),(0xfc000003ff000003ffc00003fff0000300000000000000000000000000000000000000,FF,1),(0x300000003c0000003f00000030000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p88 (aC p339 (aC p356 (aC p357 (aC p358 (aC p347 (aC p36 (aC p330 (aC p320 (aC p63 (aC p75 (aC p82 (aC p359 (aC p360 (aC p84 (aC p83 (aC p348 (aC p87 (aC p361 (aC p362 (aC p363 (aC p364 (aC p86 (aC p85 (aC p334 (aC p335 (aC p336 (aC p338 (aC p365 (aC p355 (aC p354 (aC p353 (aC p352 (aC p366 (aC p286 (aC p310 (aC p367 (aC p312 (aC p74 (aC p65 (aC p369 (aC p81 (aC p30 (aC p340 (aC p58 (aC p61 (aC p62 (aC p8 (aC p80 (aC p21 (aC p35 (aC p26 (aC p79 (aC p70 (aC p72 (aC p370 (aC p333 (aC p77 (aC p285 (aC p337 (aC p315 (aC p316 (aC p319 (aC p343 (aC p32 (aC p280 (aC p346 (aC p309 (aC p150 (aC p248 (aC p326 (aC p327 (aC p329 (aC p219 (aC p371 (aC p321 (aC p372 (aC p373 (aC p76 (aC p64 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c374_0 (aC c374_1 (aC c374_2 (aC c374_3 (aC c374_4 (aC c374_5 aN))))))
lemma p375 : Imp 0xe80eba000 8 := pOne [(0xe00e38000,7)] (by decide) (aC p0 aN) (by decide +kernel)
lemma p376 : Imp 0xc80c80032 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p377 : Imp 0xe80e8003a 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p378 : Imp 0xe8003a03a 8 := pOne [(0xa8002a02a,7)] (by decide) (aC p177 aN) (by decide +kernel)
lemma p379 : Imp 0xeba03a 8 := pOne [(0xaaa02a,7)] (by decide) (aC p179 aN) (by decide +kernel)
lemma p380 : Imp 0xc80cb2032 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p381 : Imp 0x68001a01a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p382 : Imp 0x68069a01a 8 := pOne [(0x68001a01a,7)] (by decide) (aC p381 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p383 : Imp 0xe80eba03a 11 := pOne [(0xe80eba000,8),(0xe80e8003a,8),(0xe8003a03a,8),(0xeba03a,8),(0xe00e38038,8),(0xc80cb2032,8),(0xa80aaa02a,8),(0x68069a01a,8)] (by decide) (aC p375 (aC p377 (aC p378 (aC p379 (aC p8 (aC p380 (aC p181 (aC p382 aN)))))))) (by decide +kernel)
lemma p384 : Imp 0xec0efb03b 12 := pOne [(0xe80eba03a,11)] (by decide) (aC p383 aN) (by decide +kernel)
lemma p385 : Imp 0xebae80000 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p386 : Imp 0xeba00003a 8 := pOne [(0xaaa00002a,7)] (by decide) (aC p208 aN) (by decide +kernel)
lemma p387 : Imp 0x3ae8003a 8 := pOne [(0x2aa8002a,7)] (by decide) (aC p238 aN) (by decide +kernel)
lemma p388 : Imp 0xcb2c80032 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p389 : Imp 0x69a00001a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p390 : Imp 0x69a68001a 8 := pOne [(0x69a00001a,7)] (by decide) (aC p389 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p391 : Imp 0xebae8003a 11 := pOne [(0xebae80000,8),(0xeba00003a,8),(0xe80e8003a,8),(0x3ae8003a,8),(0xe38e00038,8),(0xcb2c80032,8),(0xaaaa8002a,8),(0x69a68001a,8)] (by decide) (aC p385 (aC p386 (aC p377 (aC p387 (aC p343 (aC p388 (aC p265 (aC p390 aN)))))))) (by decide +kernel)
lemma p392 : Imp 0xebaeba03a 12 := pOne [(0xebae8003a,11)] (by decide) (aC p391 aN) (by decide +kernel)
lemma p393 : Imp 0x6db6c0000 8 := pOne [(0x659640000,7)] (by decide) (aC p318 aN) (by decide +kernel)
lemma p394 : Imp 0x6db00001b 8 := pOne [(0x69a00001a,7)] (by decide) (aC p389 aN) (by decide +kernel)
lemma p395 : Imp 0x4c04c0013 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p396 : Imp 0x6c06c001b 8 := pOne [(0x4c04c0013,7)] (by decide) (aC p395 aN) (by decide +kernel)
lemma p397 : Imp 0x1b6c001b 6 := pOne [(0xb2c000b,5)] (by decide) (aC p282 aN) (by decide +kernel)
lemma p398 : Imp 0x4d3000013 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p399 : Imp 0x4d34c0013 8 := pOne [(0x4d3000013,7)] (by decide) (aC p398 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p400 : Imp 0x6db6c001b 11 := pOne [(0x6db6c0000,8),(0x6db00001b,8),(0x6c06c001b,8),(0x1b6c001b,6),(0x69a68001a,8),(0x659640019,8),(0x4d34c0013,8),(0x2cb2c000b,6)] (by decide) (aC p393 (aC p394 (aC p396 (aC p397 (aC p390 (aC p346 (aC p399 (aC p283 aN)))))))) (by decide +kernel)
lemma p401 : Imp 0x6db6db01b 12 := pOne [(0x6db6c001b,11)] (by decide) (aC p400 aN) (by decide +kernel)
lemma p402 : Imp 0xefbec003b 12 := pOne [(0xebae8003a,11)] (by decide) (aC p391 aN) (by decide +kernel)
lemma p403 : Imp 0x6c06db000 8 := pOne [(0x640659000,7)] (by decide) (aC p34 aN) (by decide +kernel)
lemma p404 : Imp 0x6c001b01b 8 := pOne [(0x68001a01a,7)] (by decide) (aC p381 aN) (by decide +kernel)
lemma p405 : Imp 0x6db01b 8 := pOne [(0x2cb00b,7)] (by decide) (aC p170 aN) (by decide +kernel)
lemma p406 : Imp 0x4c04d3013 8 := pOne [(0x4c04c0013,7)] (by decide) (aC p395 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p407 : Imp 0x6c06db01b 11 := pOne [(0x6c06db000,8),(0x6c06c001b,8),(0x6c001b01b,8),(0x6db01b,8),(0x68069a01a,8),(0x640659019,8),(0x4c04d3013,8),(0x2c02cb00b,8)] (by decide) (aC p403 (aC p396 (aC p404 (aC p405 (aC p382 (aC p35 (aC p406 (aC p171 aN)))))))) (by decide +kernel)
lemma p408 : Imp 0x3befb03b 11 := pOne [(0x2baeb02b,10)] (by decide) (aC p252 aN) (by decide +kernel)
lemma p409 : Imp 0xefb03b03b 11 := pOne [(0xaeb02b02b,10)] (by decide) (aC p223 aN) (by decide +kernel)
lemma p410 : Imp 0xcf3cc0000 7 := pOne [(0xc71c40000,6)] (by decide) (aC p344 aN) (by decide +kernel)
lemma p411 : Imp 0xcf3000033 8 := pOne [(0x8e3000023,7)] (by decide) (aC p220 aN) (by decide +kernel)
lemma p412 : Imp 0xcc0cc0033 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p413 : Imp 0x33cc0033 6 := pOne [(0x238c0023,5)] (by decide) (aC p249 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p414 : Imp 0xcf3cc0033 10 := pOne [(0xcf3cc0000,7),(0xcf3000033,8),(0xcc0cc0033,8),(0x33cc0033,6),(0xcb2c80032,8),(0xc71c40031,7),(0x8e38c0023,8),(0x4d34c0013,8)] (by decide) (aC p410 (aC p411 (aC p412 (aC p413 (aC p388 (aC p345 (aC p281 (aC p399 aN)))))))) (by decide +kernel)
lemma p415 : Imp 0xcf3cf3033 11 := pOne [(0xcf3cc0033,10)] (by decide) (aC p414 aN) (by decide +kernel)
lemma p416 : Imp 0x6db01b000 8 := pOne [(0x659019000,7)] (by decide) (aC p328 aN) (by decide +kernel)
lemma p417 : Imp 0x1b01b01b 7 := pOne [(0xb00b00b,6)] (by decide) (aC p217 aN) (by decide +kernel)
lemma p418 : Imp 0x69a01a01a 8 := pOne [(0x69a00001a,7)] (by decide) (aC p389 aN) (by decide +kernel)
lemma p419 : Imp 0x4d3013013 8 := pOne [(0x4d3000013,7)] (by decide) (aC p398 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p420 : Imp 0x6db01b01b 10 := pOne [(0x6db01b000,8),(0x6db00001b,8),(0x6c001b01b,8),(0x1b01b01b,7),(0x69a01a01a,8),(0x659019019,8),(0x4d3013013,8),(0x2cb00b00b,7)] (by decide) (aC p416 (aC p394 (aC p404 (aC p417 (aC p418 (aC p371 (aC p419 (aC p222 aN)))))))) (by decide +kernel)
lemma p421 : Imp 0x4d34d3013 9 := pOne [(0x4d34c0013,8)] (by decide) (aC p399 aN) (by decide +kernel)
lemma p422 : Imp 0xec0efb000 9 := pOne [(0xe80eba000,8)] (by decide) (aC p375 aN) (by decide +kernel)
lemma p423 : Imp 0x3aeba03a 9 := pOne [(0x3ae8003a,8)] (by decide) (aC p387 aN) (by decide +kernel)
lemma p424 : Imp 0xefbec0000 9 := pOne [(0xebae80000,8)] (by decide) (aC p385 aN) (by decide +kernel)
lemma p425 : Imp 0xefb03b 9 := pOne [(0xeba03a,8)] (by decide) (aC p379 aN) (by decide +kernel)
lemma p426 : Imp 0xcc0cf3033 9 := pOne [(0xcc0cc0033,8)] (by decide) (aC p412 aN) (by decide +kernel)
lemma p427 : Imp 0xcb2cb2032 9 := pOne [(0xcb2c80032,8)] (by decide) (aC p388 aN) (by decide +kernel)
lemma p428 : Imp 0xeba03a03a 9 := pOne [(0xeba00003a,8)] (by decide) (aC p386 aN) (by decide +kernel)
lemma p429 : Imp 0xcf3033033 9 := pOne [(0xcf3000033,8)] (by decide) (aC p411 aN) (by decide +kernel)
lemma p430 : Imp 0xefb03b000 9 := pOne [(0xe79039000,8)] (by decide) (aC p321 aN) (by decide +kernel)
lemma p431 : Imp 0x1b6db01b 9 := pOne [(0x6db01b,8)] (by decide) (aC p405 aN) (by decide +kernel)
lemma p432 : Imp 0xec0ec003b 9 := pOne [(0xe80e8003a,8)] (by decide) (aC p377 aN) (by decide +kernel)
lemma p433 : Imp 0x69a69a01a 9 := pOne [(0x69a68001a,8)] (by decide) (aC p390 aN) (by decide +kernel)
lemma p434 : Imp 0xebaeba000 9 := pOne [(0xebae80000,8)] (by decide) (aC p385 aN) (by decide +kernel)
lemma p435 : Imp 0x6db6db000 9 := pOne [(0x6db6c0000,8)] (by decide) (aC p393 aN) (by decide +kernel)
lemma p436 : Imp 0xefb00003b 9 := pOne [(0xeba00003a,8)] (by decide) (aC p386 aN) (by decide +kernel)
lemma p437 : Imp 0xec003b03b 9 := pOne [(0xe8003a03a,8)] (by decide) (aC p378 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p438 : Imp 0xefbefb03b 14 := pOne [(0xec0efb03b,12),(0xebaeba03a,12),(0xaebaeb02b,12),(0x6db6db01b,12),(0xefbec003b,12),(0xe80eba03a,11),(0x6c06db01b,11),(0x6db6c001b,11),(0xebae8003a,11),(0xe79e79039,11),(0x3befb03b,11),(0xefb03b03b,11),(0xcf3cf3033,11),(0xaeb02b02b,10),(0xaebac002b,10),(0x2baeb02b,10),(0xac0aeb02b,10),(0xcf3cc0033,10),(0xe40e79039,10),(0x6db01b01b,10),(0xe79e40039,10),(0xa69a69029,9),(0x4d34d3013,9),(0xec0efb000,9),(0x3aeba03a,9),(0xefbec0000,9),(0xe38e38038,9),(0xaaaaaa02a,9),(0xefb03b,9),(0xcc0cf3033,9),(0xcb2cb2032,9),(0xeba03a03a,9),(0xe79039039,9),(0xcf3033033,9),(0xefb03b000,9),(0x39e79039,9),(0x1b6db01b,9),(0x2cb2cb00b,9),(0xec0ec003b,9),(0x8e38e3023,9),(0x69a69a01a,9),(0xebaeba000,9),(0x6db6db000,9),(0xefb00003b,9),(0xaebaeb000,9),(0xe79e79000,9),(0xec003b03b,9),(0x659659019,9),(0xcf3000033,8),(0xaeb00002b,8),(0xe00e38038,8),(0x2aaaa02a,8),(0x6c06c001b,8),(0x6db00001b,8),(0xe80eba000,8),(0xe8003a03a,8),(0xcc0cc0033,8),(0xe40039039,8),(0xe80e8003a,8),(0xac002b02b,8),(0x6c06db000,8),(0xac0aeb000,8),(0xe40e79000,8),(0xc80cb2032,8),(0x2c02cb00b,8),(0x4c04d3013,8),(0x640659019,8),(0x68069a01a,8),(0x6c001b01b,8),(0xa40a69029,8),(0xa80aaa02a,8),(0x8e38c0023,8),(0xeba03a,8),(0xe79039,8),(0xaeb02b,8),(0xe79e40000,8),(0xebae80000,8),(0x4d34c0013,8),(0x659640019,8),(0x69a68001a,8)] (by decide) (aC p384 (aC p392 (aC p289 (aC p401 (aC p402 (aC p383 (aC p407 (aC p400 (aC p391 (aC p357 (aC p408 (aC p409 (aC p415 (aC p223 (aC p284 (aC p252 (aC p183 (aC p414 (aC p36 (aC p420 (aC p347 (aC p286 (aC p421 (aC p422 (aC p423 (aC p424 (aC p365 (aC p272 (aC p425 (aC p426 (aC p427 (aC p428 (aC p360 (aC p429 (aC p430 (aC p364 (aC p431 (aC p288 (aC p432 (aC p287 (aC p433 (aC p434 (aC p435 (aC p436 (aC p276 (aC p310 (aC p437 (aC p367 (aC p411 (aC p216 (aC p8 (aC p239 (aC p396 (aC p394 (aC p375 (aC p378 (aC p412 (aC p30 (aC p377 (aC p178 (aC p403 (aC p174 (aC p26 (aC p380 (aC p171 (aC p406 (aC p35 (aC p382 (aC p404 (aC p21 (aC p181 (aC p281 (aC p379 (aC p32 (aC p180 (aC p309 (aC p385 (aC p399 (aC p346 (aC p390 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p439 : Imp 0x69a000680 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p440 : Imp 0x6db0006c0 8 := pOne [(0x69a000680,7)] (by decide) (aC p439 aN) (by decide +kernel)
lemma p441 : Imp 0x68000069a 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p442 : Imp 0x6c00006db 8 := pOne [(0x68000069a,7)] (by decide) (aC p441 aN) (by decide +kernel)
lemma p443 : Imp 0xb0002cb 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p444 : Imp 0x1b0006db 6 := pOne [(0xb0002cb,5)] (by decide) (aC p443 aN) (by decide +kernel)
lemma p445 : Imp 0x69a00069a 8 := pOne [(0x69a000680,7)] (by decide) (aC p439 aN) (by decide +kernel)
lemma p446 : Imp 0x4d30004c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p447 : Imp 0x4d30004d3 8 := pOne [(0x4d30004c0,7)] (by decide) (aC p446 aN) (by decide +kernel)
lemma p448 : Imp 0x2cb0002cb 6 := pOne [(0xb0002cb,5)] (by decide) (aC p443 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p449 : Imp 0x6db0006db 11 := pOne [(0x6db0006c0,8),(0x6db00001b,8),(0x6c00006db,8),(0x1b0006db,6),(0x69a00069a,8),(0x659000659,8),(0x4d30004d3,8),(0x2cb0002cb,6)] (by decide) (aC p440 (aC p394 (aC p442 (aC p444 (aC p445 (aC p369 (aC p447 (aC p448 aN)))))))) (by decide +kernel)
lemma p450 : Imp 0x68001a680 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p451 : Imp 0x6c001b6c0 8 := pOne [(0x68001a680,7)] (by decide) (aC p450 aN) (by decide +kernel)
lemma p452 : Imp 0xb00b2c0 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p453 : Imp 0x1b01b6c0 6 := pOne [(0xb00b2c0,5)] (by decide) (aC p452 aN) (by decide +kernel)
lemma p454 : Imp 0x69a01a680 8 := pOne [(0x69a000680,7)] (by decide) (aC p439 aN) (by decide +kernel)
lemma p455 : Imp 0x4d30134c0 8 := pOne [(0x4d30004c0,7)] (by decide) (aC p446 aN) (by decide +kernel)
lemma p456 : Imp 0x2cb00b2c0 6 := pOne [(0xb00b2c0,5)] (by decide) (aC p452 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p457 : Imp 0x6db01b6c0 11 := pOne [(0x6db01b000,8),(0x6db0006c0,8),(0x6c001b6c0,8),(0x1b01b6c0,6),(0x69a01a680,8),(0x659019640,8),(0x4d30134c0,8),(0x2cb00b2c0,6)] (by decide) (aC p416 (aC p440 (aC p451 (aC p453 (aC p454 (aC p329 (aC p455 (aC p456 aN)))))))) (by decide +kernel)
lemma p458 : Imp 0xb2cb 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p459 : Imp 0x1b6db 7 := pOne [(0xb2cb,6)] (by decide) (aC p458 aN) (by decide +kernel)
lemma p460 : Imp 0x68001a69a 8 := pOne [(0x68001a680,7)] (by decide) (aC p450 aN) (by decide +kernel)
lemma p461 : Imp 0x4c00004d3 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p462 : Imp 0x4c00134d3 8 := pOne [(0x4c00004d3,7)] (by decide) (aC p461 aN) (by decide +kernel)
lemma p463 : Imp 0x2c000b2cb 7 := pOne [(0xb2cb,6)] (by decide) (aC p458 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p464 : Imp 0x6c001b6db 10 := pOne [(0x6c001b6c0,8),(0x6c001b01b,8),(0x6c00006db,8),(0x1b6db,7),(0x68001a69a,8),(0x640019659,8),(0x4c00134d3,8),(0x2c000b2cb,7)] (by decide) (aC p451 (aC p404 (aC p442 (aC p459 (aC p460 (aC p81 (aC p462 (aC p463 aN)))))))) (by decide +kernel)
lemma p465 : Imp 0x69a01a69a 9 := pOne [(0x69a01a680,8)] (by decide) (aC p454 aN) (by decide +kernel)
lemma p466 : Imp 0x4d30134d3 9 := pOne [(0x4d30134c0,8)] (by decide) (aC p455 aN) (by decide +kernel)
lemma p467 : Imp 0x640000659 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p468 : Imp 0x659000019 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p469 : Imp 0x2cb00b2cb 8 := pOne [(0x2cb00b00b,7)] (by decide) (aC p222 aN) (by decide +kernel)
lemma p470 : Imp 0x1b01b6db 8 := pOne [(0x1b01b01b,7)] (by decide) (aC p417 aN) (by decide +kernel)
lemma p471 : Imp 0xb00b2cb 7 := pOne [(0xb00b00b,6)] (by decide) (aC p217 aN) (by decide +kernel)
def q472 : List (ℕ × ℕ) := [(0x6db0006db,11),(0x6db01b6c0,11),(0x6c001b6db,10),(0x6db01b01b,10),(0x659019659,9),(0x69a01a69a,9),(0x4d30134d3,9),(0x6c001b6c0,8),(0x4c00134d3,8),(0x6c001b01b,8),(0x640019659,8),(0x68001a69a,8),(0x6c00006db,8),(0x6db0006c0,8),(0x4d30004d3,8),(0x6db00001b,8),(0x659000659,8),(0x69a00069a,8),(0x6db01b000,8),(0x69a01a680,8),(0x4d3013013,8),(0x659019019,8),(0x69a01a01a,8),(0x4d30134c0,8),(0x659019640,8),(0x659019000,7),(0x4c00004d3,7),(0x640000659,7),(0x68000069a,7),(0x640019019,7),(0x68001a01a,7),(0x68001a680,7),(0x4d3000013,7),(0x659000019,7),(0x69a00001a,7),(0x4d30004c0,7),(0x659000640,7),(0x69a000680,7),(0x2cb00b2cb,8),(0x1b01b6db,8),(0x2c000b2cb,7),(0x2cb00b00b,7),(0xb00b2cb,7),(0x1b01b01b,7),(0x1b6db,7),(0xb00b00b,6),(0xb2cb,6)]
set_option maxHeartbeats 0 in
lemma c472_0 : chk q472 0x6db01b6db 12 0x3ffc003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c472_1 : chk q472 0x6db01b6db 12 0x1c000003ff000003ffc00003fff00003fffc0003ffff0003fc00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c472_2 : chk q472 0x6db01b6db 12 0x300000003c0000003f0000003e000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p472 : Imp 0x6db01b6db 13 := pChk q472 [(0x3ffc003fffff000000000,FF,1),(0x1c000003ff000003ffc00003fff00003fffc0003ffff0003fc00000000000000000000,FF,1),(0x300000003c0000003f0000003e000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p449 (aC p457 (aC p464 (aC p420 (aC p363 (aC p465 (aC p466 (aC p451 (aC p462 (aC p404 (aC p81 (aC p460 (aC p442 (aC p440 (aC p447 (aC p394 (aC p369 (aC p445 (aC p416 (aC p454 (aC p419 (aC p371 (aC p418 (aC p455 (aC p329 (aC p328 (aC p461 (aC p467 (aC p441 (aC p48 (aC p381 (aC p450 (aC p398 (aC p468 (aC p389 (aC p446 (aC p368 (aC p439 (aC p469 (aC p470 (aC p463 (aC p222 (aC p471 (aC p417 (aC p459 (aC p217 (aC p458 aN))))))))))))))))))))))))))))))))))))))))))))))) (aC c472_0 (aC c472_1 (aC c472_2 aN)))
lemma p473 : Imp 0xefb03befb 14 := pOne [(0x6db01b6db,13)] (by decide) (aC p472 aN) (by decide +kernel)
lemma p474 : Imp 0x6c06c06c0 8 := pOne [(0x640640640,7)] (by decide) (aC p73 aN) (by decide +kernel)
lemma p475 : Imp 0xb2c02c0 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p476 : Imp 0x1b6c06c0 7 := pOne [(0xb2c02c0,6)] (by decide) (aC p475 aN) (by decide +kernel)
lemma p477 : Imp 0x69a680680 8 := pOne [(0x69a000680,7)] (by decide) (aC p439 aN) (by decide +kernel)
lemma p478 : Imp 0x4d34c04c0 8 := pOne [(0x4d30004c0,7)] (by decide) (aC p446 aN) (by decide +kernel)
lemma p479 : Imp 0x2cb2c02c0 7 := pOne [(0xb2c02c0,6)] (by decide) (aC p475 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p480 : Imp 0x6db6c06c0 10 := pOne [(0x6db6c0000,8),(0x6db0006c0,8),(0x6c06c06c0,8),(0x1b6c06c0,7),(0x69a680680,8),(0x659640640,8),(0x4d34c04c0,8),(0x2cb2c02c0,7)] (by decide) (aC p393 (aC p440 (aC p474 (aC p476 (aC p477 (aC p319 (aC p478 (aC p479 aN)))))))) (by decide +kernel)
lemma p481 : Imp 0x2c02cb 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p482 : Imp 0x6c06db 7 := pOne [(0x2c02cb,6)] (by decide) (aC p481 aN) (by decide +kernel)
lemma p483 : Imp 0x68068069a 8 := pOne [(0x68000069a,7)] (by decide) (aC p441 aN) (by decide +kernel)
lemma p484 : Imp 0x4c04c04c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p485 : Imp 0x4c04c04d3 8 := pOne [(0x4c04c04c0,7)] (by decide) (aC p484 aN) (by decide +kernel)
lemma p486 : Imp 0x2c02c02cb 7 := pOne [(0x2c02cb,6)] (by decide) (aC p481 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p487 : Imp 0x6c06c06db 10 := pOne [(0x6c06c06c0,8),(0x6c06c001b,8),(0x6c00006db,8),(0x6c06db,7),(0x68068069a,8),(0x640640659,8),(0x4c04c04d3,8),(0x2c02c02cb,7)] (by decide) (aC p474 (aC p396 (aC p442 (aC p482 (aC p483 (aC p74 (aC p485 (aC p486 aN)))))))) (by decide +kernel)
lemma p488 : Imp 0x4d34c04d3 9 := pOne [(0x4d34c04c0,8)] (by decide) (aC p478 aN) (by decide +kernel)
lemma p489 : Imp 0x69a68069a 9 := pOne [(0x69a680680,8)] (by decide) (aC p477 aN) (by decide +kernel)
lemma p490 : Imp 0x2cb2c02cb 8 := pOne [(0x2cb2c02c0,7)] (by decide) (aC p479 aN) (by decide +kernel)
lemma p491 : Imp 0x1b6c06db 8 := pOne [(0x1b6c06c0,7)] (by decide) (aC p476 aN) (by decide +kernel)
lemma p492 : Imp 0xb2c02cb 7 := pOne [(0xb2c02c0,6)] (by decide) (aC p475 aN) (by decide +kernel)
def q493 : List (ℕ × ℕ) := [(0x6db0006db,11),(0x6db6c001b,11),(0x6db6c06c0,10),(0x6c06c06db,10),(0x659640659,9),(0x4d34c04d3,9),(0x69a68069a,9),(0x659000659,8),(0x6db00001b,8),(0x4d30004d3,8),(0x6db0006c0,8),(0x68068069a,8),(0x640640659,8),(0x4c04c04d3,8),(0x6c06c06c0,8),(0x6c06c001b,8),(0x6c00006db,8),(0x69a00069a,8),(0x6db6c0000,8),(0x4d34c0013,8),(0x69a680680,8),(0x659640019,8),(0x69a68001a,8),(0x4d34c04c0,8),(0x659640640,8),(0x659640000,7),(0x4c00004d3,7),(0x640000659,7),(0x68000069a,7),(0x4c04c0013,7),(0x4c04c04c0,7),(0x640640640,7),(0x4d3000013,7),(0x659000019,7),(0x69a00001a,7),(0x4d30004c0,7),(0x659000640,7),(0x69a000680,7),(0x2cb2c02cb,8),(0x1b6c06db,8),(0x2c02c02cb,7),(0x2cb2c02c0,7),(0xb2c02cb,7),(0x1b6c06c0,7),(0x6c06db,7),(0xb2c02c0,6),(0x2c02cb,6)]
set_option maxHeartbeats 0 in
lemma c493_0 : chk q493 0x6db6c06db 12 0x1fffc003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c493_1 : chk q493 0x6db6c06db 12 0xf000003ffc00003fff00003fffc0003ffff0003e000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c493_2 : chk q493 0x6db6c06db 12 0x300000003c0000003f0000003fc000003f0000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p493 : Imp 0x6db6c06db 13 := pChk q493 [(0x1fffc003fffff000000000,FF,1),(0xf000003ffc00003fff00003fffc0003ffff0003e000000000000000000000,FF,1),(0x300000003c0000003f0000003fc000003f0000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p449 (aC p400 (aC p480 (aC p487 (aC p355 (aC p488 (aC p489 (aC p369 (aC p394 (aC p447 (aC p440 (aC p483 (aC p74 (aC p485 (aC p474 (aC p396 (aC p442 (aC p445 (aC p393 (aC p399 (aC p477 (aC p346 (aC p390 (aC p478 (aC p319 (aC p318 (aC p461 (aC p467 (aC p441 (aC p395 (aC p484 (aC p73 (aC p398 (aC p468 (aC p389 (aC p446 (aC p368 (aC p439 (aC p490 (aC p491 (aC p486 (aC p479 (aC p492 (aC p476 (aC p482 (aC p475 (aC p481 aN))))))))))))))))))))))))))))))))))))))))))))))) (aC c493_0 (aC c493_1 (aC c493_2 aN)))
lemma p494 : Imp 0x6db6db6db 14 := pOne [(0x6db6c06db,13)] (by decide) (aC p493 aN) (by decide +kernel)
lemma p495 : Imp 0x2cb2c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p496 : Imp 0x6db6c0 8 := pOne [(0x2cb2c0,7)] (by decide) (aC p495 aN) (by decide +kernel)
lemma p497 : Imp 0x68069a680 8 := pOne [(0x68001a680,7)] (by decide) (aC p450 aN) (by decide +kernel)
lemma p498 : Imp 0x4c04d34c0 8 := pOne [(0x4c04c04c0,7)] (by decide) (aC p484 aN) (by decide +kernel)
lemma p499 : Imp 0x2c02cb2c0 8 := pOne [(0x2cb2c0,7)] (by decide) (aC p495 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p500 : Imp 0x6c06db6c0 11 := pOne [(0x6c06db000,8),(0x6c06c06c0,8),(0x6c001b6c0,8),(0x6db6c0,8),(0x68069a680,8),(0x640659640,8),(0x4c04d34c0,8),(0x2c02cb2c0,8)] (by decide) (aC p403 (aC p474 (aC p451 (aC p496 (aC p497 (aC p62 (aC p498 (aC p499 aN)))))))) (by decide +kernel)
lemma p501 : Imp 0xec0efbec0 12 := pOne [(0x6c06db6c0,11)] (by decide) (aC p500 aN) (by decide +kernel)
lemma p502 : Imp 0xeba000e80 8 := pOne [(0x69a000680,7)] (by decide) (aC p439 aN) (by decide +kernel)
lemma p503 : Imp 0xefb000ec0 9 := pOne [(0xeba000e80,8)] (by decide) (aC p502 aN) (by decide +kernel)
lemma p504 : Imp 0x238c08c0 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p505 : Imp 0x33cc0cc0 7 := pOne [(0x238c08c0,6)] (by decide) (aC p504 aN) (by decide +kernel)
lemma p506 : Imp 0x3bec0ec0 8 := pOne [(0x33cc0cc0,7)] (by decide) (aC p505 aN) (by decide +kernel)
lemma p507 : Imp 0xe80e80e80 6 := pOne [(0xe00e00e00,5)] (by decide) (aC p68 aN) (by decide +kernel)
lemma p508 : Imp 0x2aa80a80 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p509 : Imp 0x3ae80e80 6 := pOne [(0x2aa80a80,5)] (by decide) (aC p508 aN) (by decide +kernel)
lemma p510 : Imp 0xc80c80c80 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p511 : Imp 0xcb2c80c80 6 := pOne [(0xc80c80c80,5)] (by decide) (aC p510 aN) (by decide +kernel)
lemma p512 : Imp 0xaaa000a80 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p513 : Imp 0xaaaa80a80 6 := pOne [(0xaaa000a80,5)] (by decide) (aC p512 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p514 : Imp 0xebae80e80 10 := pOne [(0xebae80000,8),(0xeba000e80,8),(0xe80e80e80,6),(0x3ae80e80,6),(0xe38e00e00,8),(0xcb2c80c80,6),(0xaaaa80a80,6),(0x69a680680,8)] (by decide) (aC p385 (aC p502 (aC p507 (aC p509 (aC p315 (aC p511 (aC p513 (aC p477 aN)))))))) (by decide +kernel)
lemma p515 : Imp 0xcf3000cc0 8 := pOne [(0xc71000c40,7)] (by decide) (aC p311 aN) (by decide +kernel)
lemma p516 : Imp 0x8e30008c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p517 : Imp 0x8e38c08c0 8 := pOne [(0x8e30008c0,7)] (by decide) (aC p516 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p518 : Imp 0xcf3cc0cc0 10 := pOne [(0xcf3cc0000,7),(0xcf3000cc0,8),(0x33cc0cc0,7),(0xcb2c80c80,6),(0xc71c40c40,8),(0x8e38c08c0,8),(0x4d34c04c0,8)] (by decide) (aC p410 (aC p515 (aC p505 (aC p511 (aC p316 (aC p517 (aC p478 aN))))))) (by decide +kernel)
lemma p519 : Imp 0xaeb000ac0 8 := pOne [(0x8e30008c0,7)] (by decide) (aC p516 aN) (by decide +kernel)
lemma p520 : Imp 0xaebac0ac0 9 := pOne [(0xaeb000ac0,8)] (by decide) (aC p519 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p521 : Imp 0xefbec0ec0 12 := pOne [(0xefbec0000,9),(0xefb000ec0,9),(0x3bec0ec0,8),(0xebae80e80,10),(0xe79e40e40,10),(0xcf3cc0cc0,10),(0xaebac0ac0,9),(0x6db6c06c0,10)] (by decide) (aC p424 (aC p503 (aC p506 (aC p514 (aC p320 (aC p518 (aC p520 (aC p480 aN)))))))) (by decide +kernel)
lemma p522 : Imp 0x6db6db6c0 12 := pOne [(0x6db01b6c0,11)] (by decide) (aC p457 aN) (by decide +kernel)
lemma p523 : Imp 0xefb03bec0 12 := pOne [(0x6db01b6c0,11)] (by decide) (aC p457 aN) (by decide +kernel)
lemma p524 : Imp 0xa8002aa80 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p525 : Imp 0xac002bac0 6 := pOne [(0xa8002aa80,5)] (by decide) (aC p524 aN) (by decide +kernel)
lemma p526 : Imp 0x2b02bac0 6 := pOne [(0x29029a40,5)] (by decide) (aC p322 aN) (by decide +kernel)
lemma p527 : Imp 0xaaa02aa80 6 := pOne [(0xaaa000a80,5)] (by decide) (aC p512 aN) (by decide +kernel)
lemma p528 : Imp 0x8e30238c0 8 := pOne [(0x8e30008c0,7)] (by decide) (aC p516 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p529 : Imp 0xaeb02bac0 10 := pOne [(0xaeb02b000,8),(0xaeb000ac0,8),(0xac002bac0,6),(0x2b02bac0,6),(0xaaa02aa80,6),(0xa69029a40,8),(0x8e30238c0,8),(0x2cb00b2c0,6)] (by decide) (aC p215 (aC p519 (aC p525 (aC p526 (aC p527 (aC p327 (aC p528 (aC p456 aN)))))))) (by decide +kernel)
lemma p530 : Imp 0xaebaebac0 11 := pOne [(0xaeb02bac0,10)] (by decide) (aC p529 aN) (by decide +kernel)
lemma p531 : Imp 0xcf3cf3cc0 11 := pOne [(0xcf3cc0cc0,10)] (by decide) (aC p518 aN) (by decide +kernel)
lemma p532 : Imp 0xebaebae80 11 := pOne [(0xebae80e80,10)] (by decide) (aC p514 aN) (by decide +kernel)
lemma p533 : Imp 0xa40a40a40 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p534 : Imp 0xac0ac0ac0 6 := pOne [(0xa40a40a40,5)] (by decide) (aC p533 aN) (by decide +kernel)
lemma p535 : Imp 0xaebac0 8 := pOne [(0x2cb2c0,7)] (by decide) (aC p495 aN) (by decide +kernel)
lemma p536 : Imp 0xa80aaaa80 6 := pOne [(0xa8002aa80,5)] (by decide) (aC p524 aN) (by decide +kernel)
lemma p537 : Imp 0x8c08c08c0 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p538 : Imp 0x8c08e38c0 6 := pOne [(0x8c08c08c0,5)] (by decide) (aC p537 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p539 : Imp 0xac0aebac0 10 := pOne [(0xac0aeb000,8),(0xac0ac0ac0,6),(0xac002bac0,6),(0xaebac0,8),(0xa80aaaa80,6),(0xa40a69a40,8),(0x8c08e38c0,6),(0x2c02cb2c0,8)] (by decide) (aC p174 (aC p534 (aC p525 (aC p535 (aC p536 (aC p61 (aC p538 (aC p499 aN)))))))) (by decide +kernel)
lemma p540 : Imp 0xe8003ae80 8 := pOne [(0x68001a680,7)] (by decide) (aC p450 aN) (by decide +kernel)
lemma p541 : Imp 0xaaaa80 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p542 : Imp 0xebae80 6 := pOne [(0xaaaa80,5)] (by decide) (aC p541 aN) (by decide +kernel)
lemma p543 : Imp 0xc80cb2c80 6 := pOne [(0xc80c80c80,5)] (by decide) (aC p510 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p544 : Imp 0xe80ebae80 10 := pOne [(0xe80eba000,8),(0xe80e80e80,6),(0xe8003ae80,8),(0xebae80,6),(0xe00e38e00,8),(0xc80cb2c80,6),(0xa80aaaa80,6),(0x68069a680,8)] (by decide) (aC p375 (aC p507 (aC p540 (aC p542 (aC p58 (aC p543 (aC p536 (aC p497 aN)))))))) (by decide +kernel)
lemma p545 : Imp 0xcf3033cc0 9 := pOne [(0xcf3000cc0,8)] (by decide) (aC p515 aN) (by decide +kernel)
lemma p546 : Imp 0xec003bec0 9 := pOne [(0xe8003ae80,8)] (by decide) (aC p540 aN) (by decide +kernel)
lemma p547 : Imp 0xeba03ae80 9 := pOne [(0xeba000e80,8)] (by decide) (aC p502 aN) (by decide +kernel)
lemma p548 : Imp 0x8e38e38c0 9 := pOne [(0x8e38c08c0,8)] (by decide) (aC p517 aN) (by decide +kernel)
lemma p549 : Imp 0x2baebac0 9 := pOne [(0xaebac0,8)] (by decide) (aC p535 aN) (by decide +kernel)
lemma p550 : Imp 0x1b6db6c0 9 := pOne [(0x6db6c0,8)] (by decide) (aC p496 aN) (by decide +kernel)
lemma p551 : Imp 0x69a69a680 9 := pOne [(0x69a680680,8)] (by decide) (aC p477 aN) (by decide +kernel)
lemma p552 : Imp 0xefbec0 9 := pOne [(0xaebac0,8)] (by decide) (aC p535 aN) (by decide +kernel)
lemma p553 : Imp 0x4d34d34c0 9 := pOne [(0x4d34c04c0,8)] (by decide) (aC p478 aN) (by decide +kernel)
lemma p554 : Imp 0x2cb2cb2c0 9 := pOne [(0x2c02cb2c0,8)] (by decide) (aC p499 aN) (by decide +kernel)
lemma p555 : Imp 0xb2cb2c0 8 := pOne [(0x2cb2c0,7)] (by decide) (aC p495 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p556 : Imp 0xefbefbec0 14 := pOne [(0xec0efbec0,12),(0xefbec0ec0,12),(0x6db6db6c0,12),(0xefb03bec0,12),(0xe79e79e40,12),(0x6db01b6c0,11),(0x6c06db6c0,11),(0xaebaebac0,11),(0xcf3cf3cc0,11),(0xebaebae80,11),(0xaeb02bac0,10),(0xe79039e40,10),(0xac0aebac0,10),(0xe80ebae80,10),(0xe40e79e40,10),(0x6db6c06c0,10),(0xcf3cc0cc0,10),(0xe79e40e40,10),(0xebae80e80,10),(0x6db6db000,9),(0xefb03b000,9),(0xefb000ec0,9),(0xe38e38e00,9),(0xc71c71c40,9),(0xcf3033cc0,9),(0xec003bec0,9),(0xa69a69a40,9),(0xeba03ae80,9),(0x8e38e38c0,9),(0x2baebac0,9),(0x1b6db6c0,9),(0x69a69a680,9),(0xefbec0000,9),(0xefbec0,9),(0x4d34d34c0,9),(0xaebaeb000,9),(0xec0efb000,9),(0xe79e79000,9),(0xebaeba000,9),(0xaebac0ac0,9),(0x659659640,9),(0x2cb2cb2c0,9),(0xe00e38e00,8),(0x4c04d34c0,8),(0xaeb02b000,8),(0x6db01b000,8),(0x640659640,8),(0xeba000e80,8),(0xe79000e40,8),(0x2c02cb2c0,8),(0x6c06c06c0,8),(0xe80eba000,8),(0x68069a680,8),(0xe40e79000,8),(0xac0aeb000,8),(0xcf3000cc0,8),(0xaeb000ac0,8),(0x6c06db000,8),(0x6db0006c0,8),(0xa40a69a40,8),(0x4d30134c0,8),(0xe38e38000,8),(0x6db6c0,8),(0xa69a69000,8),(0x659659000,8),(0xe38e00e00,8),(0xc71c40c40,8),(0xaebac0,8),(0x8e38c08c0,8),(0x69a680680,8),(0x659640640,8),(0x4d34c04c0,8),(0xebae80000,8),(0xe79e40000,8),(0xb2cb2c0,8),(0x6c001b6c0,8),(0x6db6c0000,8),(0xe8003ae80,8),(0xc71031c40,8),(0xa69029a40,8)] (by decide) (aC p501 (aC p521 (aC p522 (aC p523 (aC p339 (aC p457 (aC p500 (aC p530 (aC p531 (aC p532 (aC p529 (aC p330 (aC p539 (aC p544 (aC p63 (aC p480 (aC p518 (aC p320 (aC p514 (aC p435 (aC p430 (aC p503 (aC p334 (aC p335 (aC p545 (aC p546 (aC p336 (aC p547 (aC p548 (aC p549 (aC p550 (aC p551 (aC p424 (aC p552 (aC p553 (aC p276 (aC p422 (aC p310 (aC p434 (aC p520 (aC p338 (aC p554 (aC p58 (aC p498 (aC p215 (aC p416 (aC p62 (aC p502 (aC p312 (aC p499 (aC p474 (aC p375 (aC p497 (aC p26 (aC p174 (aC p515 (aC p519 (aC p403 (aC p440 (aC p61 (aC p455 (aC p333 (aC p496 (aC p285 (aC p337 (aC p315 (aC p316 (aC p535 (aC p517 (aC p477 (aC p319 (aC p478 (aC p385 (aC p309 (aC p555 (aC p451 (aC p393 (aC p540 (aC p326 (aC p327 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p557 : Imp 0xefbec0efb 14 := pOne [(0x6db6c06db,13)] (by decide) (aC p493 aN) (by decide +kernel)
lemma p558 : Imp 0xe80000eba 8 := pOne [(0x68000069a,7)] (by decide) (aC p441 aN) (by decide +kernel)
lemma p559 : Imp 0xec0000efb 9 := pOne [(0xe80000eba,8)] (by decide) (aC p558 aN) (by decide +kernel)
lemma p560 : Imp 0xec0efb 8 := pOne [(0xe40e79,7)] (by decide) (aC p67 aN) (by decide +kernel)
lemma p561 : Imp 0xa80aaa 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p562 : Imp 0xe80eba 6 := pOne [(0xa80aaa,5)] (by decide) (aC p561 aN) (by decide +kernel)
lemma p563 : Imp 0xc80c80cb2 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p564 : Imp 0xa80000aaa 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p565 : Imp 0xa80a80aaa 6 := pOne [(0xa80000aaa,5)] (by decide) (aC p564 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p566 : Imp 0xe80e80eba 10 := pOne [(0xe80e80e80,6),(0xe80e8003a,8),(0xe80000eba,8),(0xe80eba,6),(0xe00e00e38,6),(0xc80c80cb2,8),(0xa80a80aaa,6),(0x68068069a,8)] (by decide) (aC p507 (aC p377 (aC p558 (aC p562 (aC p69 (aC p563 (aC p565 (aC p483 aN)))))))) (by decide +kernel)
lemma p567 : Imp 0xcc0000cf3 8 := pOne [(0xc40000c71,7)] (by decide) (aC p64 aN) (by decide +kernel)
lemma p568 : Imp 0x8c08e3 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p569 : Imp 0xcc0cf3 6 := pOne [(0x8c08e3,5)] (by decide) (aC p568 aN) (by decide +kernel)
lemma p570 : Imp 0x8c08c08e3 7 := pOne [(0x8c08c0023,6)] (by decide) (aC p175 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p571 : Imp 0xcc0cc0cf3 10 := pOne [(0xcc0cc0033,8),(0xcc0000cf3,8),(0xcc0cf3,6),(0xc80c80cb2,8),(0xc40c40c71,8),(0x8c08c08e3,7),(0x4c04c04d3,8)] (by decide) (aC p412 (aC p567 (aC p569 (aC p563 (aC p70 (aC p570 (aC p485 aN))))))) (by decide +kernel)
lemma p572 : Imp 0xac0000aeb 8 := pOne [(0xa40000a69,7)] (by decide) (aC p71 aN) (by decide +kernel)
lemma p573 : Imp 0xac0ac0aeb 9 := pOne [(0xac0000aeb,8)] (by decide) (aC p572 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p574 : Imp 0xec0ec0efb 12 := pOne [(0xec0ec003b,9),(0xec0000efb,9),(0xec0efb,8),(0xe80e80eba,10),(0xe40e40e79,10),(0xcc0cc0cf3,10),(0xac0ac0aeb,9),(0x6c06c06db,10)] (by decide) (aC p432 (aC p559 (aC p560 (aC p566 (aC p75 (aC p571 (aC p573 (aC p487 aN)))))))) (by decide +kernel)
lemma p575 : Imp 0x3befb 9 := pOne [(0x39e79,8)] (by decide) (aC p77 aN) (by decide +kernel)
lemma p576 : Imp 0x2aaaa 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p577 : Imp 0x3aeba 6 := pOne [(0x2aaaa,5)] (by decide) (aC p576 aN) (by decide +kernel)
lemma p578 : Imp 0xc80000cb2 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p579 : Imp 0xc80032cb2 7 := pOne [(0xc80000cb2,6)] (by decide) (aC p578 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p580 : Imp 0xe8003aeba 10 := pOne [(0xe8003ae80,8),(0xe8003a03a,8),(0xe80000eba,8),(0x3aeba,6),(0xe00038e38,7),(0xc80032cb2,7),(0x68001a69a,8)] (by decide) (aC p540 (aC p378 (aC p558 (aC p577 (aC p78 (aC p579 (aC p460 aN))))))) (by decide +kernel)
lemma p581 : Imp 0xcc0033cf3 9 := pOne [(0xcc0000cf3,8)] (by decide) (aC p567 aN) (by decide +kernel)
lemma p582 : Imp 0x2baeb 8 := pOne [(0x29a69,7)] (by decide) (aC p76 aN) (by decide +kernel)
lemma p583 : Imp 0x8c00008e3 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p584 : Imp 0x8c00238e3 7 := pOne [(0x8c00008e3,6)] (by decide) (aC p583 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p585 : Imp 0xac002baeb 10 := pOne [(0xac002bac0,6),(0xac002b02b,8),(0xac0000aeb,8),(0x2baeb,8),(0xa40029a69,8),(0x8c00238e3,7),(0x2c000b2cb,7)] (by decide) (aC p525 (aC p178 (aC p572 (aC p582 (aC p80 (aC p584 (aC p463 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p586 : Imp 0xec003befb 12 := pOne [(0xec003bec0,9),(0xec003b03b,9),(0xec0000efb,9),(0x3befb,9),(0xe8003aeba,10),(0xe40039e79,10),(0xcc0033cf3,9),(0xac002baeb,10),(0x6c001b6db,10)] (by decide) (aC p546 (aC p437 (aC p559 (aC p575 (aC p580 (aC p82 (aC p581 (aC p585 (aC p464 aN))))))))) (by decide +kernel)
lemma p587 : Imp 0xac0aeb 7 := pOne [(0xa40a69,6)] (by decide) (aC p66 aN) (by decide +kernel)
lemma p588 : Imp 0x8e38e3 6 := pOne [(0x8c08e3,5)] (by decide) (aC p568 aN) (by decide +kernel)
lemma p589 : Imp 0x2cb2cb 8 := pOne [(0x2cb2c0,7)] (by decide) (aC p495 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p590 : Imp 0xaebaeb 10 := pOne [(0xaebac0,8),(0xaeb02b,8),(0xac0aeb,7),(0x2baeb,8),(0xa69a69,8),(0x8e38e3,6),(0x2cb2cb,8)] (by decide) (aC p535 (aC p180 (aC p587 (aC p582 (aC p150 (aC p588 (aC p589 aN))))))) (by decide +kernel)
lemma p591 : Imp 0xefbefb 11 := pOne [(0xaebaeb,10)] (by decide) (aC p590 aN) (by decide +kernel)
lemma p592 : Imp 0xe80ebaeba 12 := pOne [(0xe80eba03a,11)] (by decide) (aC p383 aN) (by decide +kernel)
lemma p593 : Imp 0xcc0cf3cf3 11 := pOne [(0xcc0cc0cf3,10)] (by decide) (aC p571 aN) (by decide +kernel)
lemma p594 : Imp 0x8c08e38e3 8 := pOne [(0x8c08e3023,7)] (by decide) (aC p182 aN) (by decide +kernel)
lemma p595 : Imp 0x2c02cb2cb 9 := pOne [(0x2c02cb2c0,8)] (by decide) (aC p499 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p596 : Imp 0xac0aebaeb 12 := pOne [(0xac0aebac0,10),(0xac0aeb02b,10),(0xac0ac0aeb,9),(0xac002baeb,10),(0xaebaeb,10),(0xa40a69a69,9),(0x8c08e38e3,8),(0x2c02cb2cb,9)] (by decide) (aC p539 (aC p183 (aC p573 (aC p585 (aC p590 (aC p86 (aC p594 (aC p595 aN)))))))) (by decide +kernel)
lemma p597 : Imp 0x6c06db6db 12 := pOne [(0x6c06db6c0,11)] (by decide) (aC p500 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p598 : Imp 0xec0efbefb 14 := pOne [(0xec0efbec0,12),(0xec0efb03b,12),(0xec0ec0efb,12),(0xec003befb,12),(0xefbefb,11),(0xe80ebaeba,12),(0xe40e79e79,12),(0xcc0cf3cf3,11),(0xac0aebaeb,12),(0x6c06db6db,12)] (by decide) (aC p501 (aC p384 (aC p574 (aC p586 (aC p591 (aC p592 (aC p88 (aC p593 (aC p596 (aC p597 aN)))))))))) (by decide +kernel)
lemma p599 : Imp 0xebaebaeba 13 := pOne [(0xebaeba03a,12)] (by decide) (aC p392 aN) (by decide +kernel)
lemma p600 : Imp 0xaebaebaeb 13 := pOne [(0xaebaeb02b,12)] (by decide) (aC p289 aN) (by decide +kernel)
lemma p601 : Imp 0xcf3000cf3 9 := pOne [(0xcf3000cc0,8)] (by decide) (aC p515 aN) (by decide +kernel)
lemma p602 : Imp 0x33cc0cf3 8 := pOne [(0x33cc0cc0,7)] (by decide) (aC p505 aN) (by decide +kernel)
lemma p603 : Imp 0xcb2c80cb2 9 := pOne [(0xcb2c80032,8)] (by decide) (aC p388 aN) (by decide +kernel)
lemma p604 : Imp 0x8e38c08e3 9 := pOne [(0x8e38c08c0,8)] (by decide) (aC p517 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p605 : Imp 0xcf3cc0cf3 12 := pOne [(0xcf3cc0cc0,10),(0xcf3cc0033,10),(0xcf3000cf3,9),(0xcc0cc0cf3,10),(0x33cc0cf3,8),(0xcb2c80cb2,9),(0xc71c40c71,9),(0x8e38c08e3,9),(0x4d34c04d3,9)] (by decide) (aC p518 (aC p414 (aC p601 (aC p571 (aC p602 (aC p603 (aC p353 (aC p604 (aC p488 aN))))))))) (by decide +kernel)
lemma p606 : Imp 0xcf3cf3cf3 13 := pOne [(0xcf3cc0cf3,12)] (by decide) (aC p605 aN) (by decide +kernel)
lemma p607 : Imp 0xebae80eba 12 := pOne [(0xebae8003a,11)] (by decide) (aC p391 aN) (by decide +kernel)
lemma p608 : Imp 0xefb000efb 12 := pOne [(0x6db0006db,11)] (by decide) (aC p449 aN) (by decide +kernel)
lemma p609 : Imp 0x2b000aeb 7 := pOne [(0x29000a69,6)] (by decide) (aC p349 aN) (by decide +kernel)
lemma p610 : Imp 0x8e30008e3 8 := pOne [(0x8e30008c0,7)] (by decide) (aC p516 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p611 : Imp 0xaeb000aeb 10 := pOne [(0xaeb000ac0,8),(0xaeb00002b,8),(0xac0000aeb,8),(0x2b000aeb,7),(0xa69000a69,8),(0x8e30008e3,8),(0x2cb0002cb,6)] (by decide) (aC p519 (aC p216 (aC p572 (aC p609 (aC p373 (aC p610 (aC p448 aN))))))) (by decide +kernel)
lemma p612 : Imp 0x2b02baeb 9 := pOne [(0x2baeb,8)] (by decide) (aC p582 aN) (by decide +kernel)
lemma p613 : Imp 0x8e30238e3 9 := pOne [(0x8e30238c0,8)] (by decide) (aC p528 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p614 : Imp 0xaeb02baeb 12 := pOne [(0xaeb02bac0,10),(0xaeb02b02b,10),(0xaeb000aeb,10),(0xac002baeb,10),(0x2b02baeb,9),(0xa69029a69,9),(0x8e30238e3,9),(0x2cb00b2cb,8)] (by decide) (aC p529 (aC p223 (aC p611 (aC p585 (aC p612 (aC p362 (aC p613 (aC p469 aN)))))))) (by decide +kernel)
lemma p615 : Imp 0x2a000aaa 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p616 : Imp 0x3a000eba 6 := pOne [(0x2a000aaa,5)] (by decide) (aC p615 aN) (by decide +kernel)
lemma p617 : Imp 0xe38000e38 7 := pOne [(0xe38000e00,6)] (by decide) (aC p324 aN) (by decide +kernel)
lemma p618 : Imp 0xcb2000cb2 7 := pOne [(0xc80000cb2,6)] (by decide) (aC p578 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p619 : Imp 0xeba000eba 10 := pOne [(0xeba000e80,8),(0xeba00003a,8),(0xe80000eba,8),(0x3a000eba,6),(0xe38000e38,7),(0xcb2000cb2,7),(0x69a00069a,8)] (by decide) (aC p502 (aC p386 (aC p558 (aC p616 (aC p617 (aC p618 (aC p445 aN))))))) (by decide +kernel)
lemma p620 : Imp 0xeba03aeba 11 := pOne [(0xeba000eba,10)] (by decide) (aC p619 aN) (by decide +kernel)
lemma p621 : Imp 0x2baebaeb 11 := pOne [(0x2baeb02b,10)] (by decide) (aC p252 aN) (by decide +kernel)
lemma p622 : Imp 0xaebac0aeb 11 := pOne [(0xaebac002b,10)] (by decide) (aC p284 aN) (by decide +kernel)
def q623 : List (ℕ × ℕ) := [(0xe79e79e79,14),(0xefbefb03b,14),(0xefb03befb,14),(0x6db6db6db,14),(0xefbefbec0,14),(0xefbec0efb,14),(0xec0efbefb,14),(0x6db6c06db,13),(0x6db01b6db,13),(0xebaebaeba,13),(0xaebaebaeb,13),(0xcf3cf3cf3,13),(0xe79e40e79,12),(0xcf3cc0cf3,12),(0xec0efbec0,12),(0x6c06db6db,12),(0x6db6db01b,12),(0xebae80eba,12),(0xefbec0ec0,12),(0xec0ec0efb,12),(0xaebaeb02b,12),(0xec003befb,12),(0xefbec003b,12),(0xefb000efb,12),(0xe79e79e40,12),(0xefb03bec0,12),(0xaeb02baeb,12),(0xec0efb03b,12),(0xe40e79e79,12),(0xe80ebaeba,12),(0x6db6db6c0,12),(0xac0aebaeb,12),(0xebaeba03a,12),(0x6db6c001b,11),(0x6c06db6c0,11),(0x6db0006db,11),(0x6c06db01b,11),(0xebae8003a,11),(0x6db01b6c0,11),(0xe80eba03a,11),(0xeba03aeba,11),(0xcf3cf3033,11),(0xcc0cf3cf3,11),(0xe79e79039,11),(0xefb03b03b,11),(0x2baebaeb,11),(0xefbefb,11),(0xaebac0aeb,11),(0x3befb03b,11),(0xebaebae80,11),(0xe79039e79,11),(0xaebaebac0,11),(0xcf3cf3cc0,11),(0xaebaeb,10),(0x6db01b01b,10),(0xaeb02b02b,10),(0xac0aeb02b,10),(0x6c06c06db,10),(0xaebac002b,10),(0xeba000eba,10),(0xcf3cc0033,10),(0xcc0cc0cf3,10),(0xe79e40039,10),(0xe40e40e79,10),(0xe8003aeba,10),(0xebae80e80,10),(0x2baeb02b,10),(0xe40e79e40,10),(0xaeb02bac0,10),(0xac0aebac0,10),(0x6c001b6db,10),(0xe79039e40,10),(0xac002baeb,10),(0xe80ebae80,10),(0xe79e40e40,10),(0xaeb000aeb,10),(0xcf3cc0cc0,10),(0xe40039e79,10),(0xe80e80eba,10),(0xe40e79039,10)]
set_option maxHeartbeats 0 in
lemma c623_0 : chk q623 0xefbefbefb 15 0x7ff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_1 : chk q623 0xefbefbefb 15 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_2 : chk q623 0xefbefbefb 15 0x1ff000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_3 : chk q623 0xefbefbefb 15 0x1fffc00200000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_4 : chk q623 0xefbefbefb 15 0x1fff0003e000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_5 : chk q623 0xefbefbefb 15 0xfc0003e00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_6 : chk q623 0xefbefbefb 15 0x1fff00003ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_7 : chk q623 0xefbefbefb 15 0x3c000003ff000003ffc000020000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c623_8 : chk q623 0xefbefbefb 15 0x300000003c0000003f0000003c000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p623 : Imp 0xefbefbefb 16 := pChk q623 [(0x7ff000000000,FF,1),(0x800000000000,FF,1),(0x1ff000000000000,FF,1),(0x1fffc00200000000000000,FF,1),(0x1fff0003e000000000000000000000,FF,1),(0xfc0003e00000000000000000000000000000,FF,1),(0x1fff00003ff000000000000000000000000000000000000,FF,1),(0x3c000003ff000003ffc000020000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f0000003c000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p374 (aC p438 (aC p473 (aC p494 (aC p556 (aC p557 (aC p598 (aC p493 (aC p472 (aC p599 (aC p600 (aC p606 (aC p356 (aC p605 (aC p501 (aC p597 (aC p401 (aC p607 (aC p521 (aC p574 (aC p289 (aC p586 (aC p402 (aC p608 (aC p339 (aC p523 (aC p614 (aC p384 (aC p88 (aC p592 (aC p522 (aC p596 (aC p392 (aC p400 (aC p500 (aC p449 (aC p407 (aC p391 (aC p457 (aC p383 (aC p620 (aC p415 (aC p593 (aC p357 (aC p409 (aC p621 (aC p591 (aC p622 (aC p408 (aC p532 (aC p358 (aC p530 (aC p531 (aC p590 (aC p420 (aC p223 (aC p183 (aC p487 (aC p284 (aC p619 (aC p414 (aC p571 (aC p347 (aC p75 (aC p580 (aC p514 (aC p252 (aC p63 (aC p529 (aC p539 (aC p464 (aC p330 (aC p585 (aC p544 (aC p320 (aC p611 (aC p518 (aC p82 (aC p566 (aC p36 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c623_0 (aC c623_1 (aC c623_2 (aC c623_3 (aC c623_4 (aC c623_5 (aC c623_6 (aC c623_7 (aC c623_8 aN)))))))))
lemma p624 : Imp 0x2bac0ac0 7 := pOne [(0x238c08c0,6)] (by decide) (aC p504 aN) (by decide +kernel)
lemma p625 : Imp 0x29a40a69 7 := pOne [(0x29000a69,6)] (by decide) (aC p349 aN) (by decide +kernel)
lemma p626 : Imp 0x238c08e3 7 := pOne [(0x238c08c0,6)] (by decide) (aC p504 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p627 : Imp 0x2bac0aeb 9 := pOne [(0x2bac0ac0,7),(0x2b000aeb,7),(0xac0aeb,7),(0x29a40a69,7),(0x238c08e3,7),(0xb2c02cb,7)] (by decide) (aC p624 (aC p609 (aC p587 (aC p625 (aC p626 (aC p492 aN)))))) (by decide +kernel)
def q628 : List (ℕ × ℕ) := [(0x6db6c06db,13),(0xe79e40e79,12),(0xefb000efb,12),(0xcf3cc0cf3,12),(0xefbec003b,12),(0xebae80eba,12),(0xec0ec0efb,12),(0xefbec0ec0,12),(0x6db6c001b,11),(0xebae8003a,11),(0x6db0006db,11),(0xaebac0aeb,11),(0xe80e80eba,10),(0xaebac002b,10),(0xcf3cc0033,10),(0xeba000eba,10),(0xe79e40039,10),(0xaeb000aeb,10),(0x6db6c06c0,10),(0x6c06c06db,10),(0xcf3cc0cc0,10),(0xe79e40e40,10),(0xebae80e80,10),(0xcc0cc0cf3,10),(0xe40e40e79,10),(0xefb00003b,9),(0xac0ac0aeb,9),(0xcf3000cf3,9),(0xe79000e79,9),(0xec0ec003b,9),(0xec0000efb,9),(0x2bac0aeb,9),(0xefbec0000,9),(0xefb000ec0,9),(0x4d34c04d3,9),(0xc71c40c71,9),(0xcb2c80cb2,9),(0x659640659,9),(0xe38e00e38,9),(0x69a68069a,9),(0xa69a40a69,9),(0xaebac0ac0,9),(0x8e38c08e3,9),(0xe40000e79,8),(0x6c00006db,8),(0xcc0000cf3,8),(0x6db00001b,8),(0xac0000aeb,8),(0xaeb00002b,8),(0xcf3000033,8),(0xe79000039,8),(0xeba00003a,8),(0xc71c40c40,8),(0xa69a40029,8),(0xe80000eba,8),(0xe38e00e00,8),(0xc80c80cb2,8),(0xc40c40c71,8),(0xa40a40a69,8),(0x68068069a,8),(0x640640659,8),(0x4c04c04d3,8),(0x6c06c06c0,8),(0xe80e8003a,8),(0xcc0cc0033,8),(0x6c06c001b,8),(0x8e30008e3,8),(0xaaaa8002a,8),(0xebae80000,8),(0xe79e40000,8),(0x8e38c0023,8),(0x6db6c0000,8),(0x3ae8003a,8),(0xcb2c80032,8),(0xe38e00038,8),(0x4d34c04c0,8),(0x659640640,8),(0xc71000c71,8),(0x69a680680,8),(0xa69000a69,8)]
set_option maxHeartbeats 0 in
lemma c628_0 : chk q628 0xefbec0efb 14 0x1f000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_1 : chk q628 0xefbec0efb 14 0x20000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_2 : chk q628 0xefbec0efb 14 0x40000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_3 : chk q628 0xefbec0efb 14 0x80000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_4 : chk q628 0xefbec0efb 14 0x700000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_5 : chk q628 0xefbec0efb 14 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_6 : chk q628 0xefbec0efb 14 0x1000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_7 : chk q628 0xefbec0efb 14 0x2000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_8 : chk q628 0xefbec0efb 14 0x7c000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_9 : chk q628 0xefbec0efb 14 0x1c00380000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_10 : chk q628 0xefbec0efb 14 0x1e000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_11 : chk q628 0xefbec0efb 14 0x1e0000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_12 : chk q628 0xefbec0efb 14 0x200000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_13 : chk q628 0xefbec0efb 14 0x1c00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_14 : chk q628 0xefbec0efb 14 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_15 : chk q628 0xefbec0efb 14 0x1c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_16 : chk q628 0xefbec0efb 14 0x100020000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_17 : chk q628 0xefbec0efb 14 0x7c0003fffe00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_18 : chk q628 0xefbec0efb 14 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_19 : chk q628 0xefbec0efb 14 0x1ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_20 : chk q628 0xefbec0efb 14 0x70000200000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_21 : chk q628 0xefbec0efb 14 0x80000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_22 : chk q628 0xefbec0efb 14 0x1f00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_23 : chk q628 0xefbec0efb 14 0x6000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_24 : chk q628 0xefbec0efb 14 0xff000003ffc000038000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c628_25 : chk q628 0xefbec0efb 14 0x300000003c0000003f0000003fc00000300000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p628 : Imp 0xefbec0efb 15 := pChk q628 [(0x1f000000000,FF,1),(0x20000000000,FF,1),(0x40000000000,FF,1),(0x80000000000,FF,1),(0x700000000000,FF,1),(0x800000000000,FF,1),(0x1000000000000,FF,1),(0x2000000000000,FF,1),(0x7c000000000000,FF,1),(0x1c00380000000000000,FF,1),(0x1e000000000000000000,FF,1),(0x1e0000000000000000000,FF,1),(0x200000000000000000000,FF,1),(0x1c00000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x1c000000000000000000000,FF,1),(0x100020000000000000000000000,FF,1),(0x7c0003fffe00000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0x1ff000000000000000000000000000000000000,FF,1),(0x70000200000000000000000000000000000000000000,FF,1),(0x80000000000000000000000000000000000000000000,FF,1),(0x1f00000000000000000000000000000000000000000000,FF,1),(0x6000000000000000000000000000000000000000000000,FF,1),(0xff000003ffc000038000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f0000003fc00000300000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p493 (aC p356 (aC p608 (aC p605 (aC p402 (aC p607 (aC p574 (aC p521 (aC p400 (aC p391 (aC p449 (aC p622 (aC p566 (aC p284 (aC p414 (aC p619 (aC p347 (aC p611 (aC p480 (aC p487 (aC p518 (aC p320 (aC p514 (aC p571 (aC p75 (aC p436 (aC p573 (aC p601 (aC p348 (aC p432 (aC p559 (aC p627 (aC p424 (aC p503 (aC p488 (aC p353 (aC p603 (aC p355 (aC p352 (aC p489 (aC p354 (aC p520 (aC p604 (aC p65 (aC p442 (aC p567 (aC p394 (aC p572 (aC p216 (aC p411 (aC p340 (aC p386 (aC p316 (aC p280 (aC p558 (aC p315 (aC p563 (aC p70 (aC p72 (aC p483 (aC p74 (aC p485 (aC p474 (aC p377 (aC p412 (aC p396 (aC p610 (aC p265 (aC p385 (aC p309 (aC p281 (aC p393 (aC p387 (aC p388 (aC p343 (aC p478 (aC p319 (aC p370 (aC p477 (aC p373 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c628_0 (aC c628_1 (aC c628_2 (aC c628_3 (aC c628_4 (aC c628_5 (aC c628_6 (aC c628_7 (aC c628_8 (aC c628_9 (aC c628_10 (aC c628_11 (aC c628_12 (aC c628_13 (aC c628_14 (aC c628_15 (aC c628_16 (aC c628_17 (aC c628_18 (aC c628_19 (aC c628_20 (aC c628_21 (aC c628_22 (aC c628_23 (aC c628_24 (aC c628_25 aN))))))))))))))))))))))))))
lemma p629 : Imp 0xffffc0fff 16 := pOne [(0xefbec0efb,15)] (by decide) (aC p628 aN) (by decide +kernel)
lemma p630 : Imp 0xbefbefbef 16 := pOne [(0xbefbef02f,15)] (by decide) (aC p306 aN) (by decide +kernel)
lemma p631 : Imp 0x7c07df01f 12 := pOne [(0x6c06db01b,11)] (by decide) (aC p407 aN) (by decide +kernel)
lemma p632 : Imp 0x3c03c03c0 8 := pOne [(0x340340340,7)] (by decide) (aC p117 aN) (by decide +kernel)
lemma p633 : Imp 0x38000e380 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p634 : Imp 0x3c000f3c0 6 := pOne [(0x38000e380,5)] (by decide) (aC p633 aN) (by decide +kernel)
lemma p635 : Imp 0x3cf3c0 8 := pOne [(0x34d340,7)] (by decide) (aC p91 aN) (by decide +kernel)
lemma p636 : Imp 0x38038e380 6 := pOne [(0x38000e380,5)] (by decide) (aC p633 aN) (by decide +kernel)
lemma p637 : Imp 0x1c01c01c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p638 : Imp 0x1c01c71c0 8 := pOne [(0x1c01c01c0,7)] (by decide) (aC p637 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p639 : Imp 0x3c03cf3c0 11 := pOne [(0x3c03cf000,8),(0x3c03c03c0,8),(0x3c000f3c0,6),(0x3cf3c0,8),(0x38038e380,6),(0x34034d340,8),(0x2c02cb2c0,8),(0x1c01c71c0,8)] (by decide) (aC p163 (aC p632 (aC p634 (aC p635 (aC p636 (aC p108 (aC p499 (aC p638 aN)))))))) (by decide +kernel)
lemma p640 : Imp 0x3c03cf3cf 12 := pOne [(0x3c03cf3c0,11)] (by decide) (aC p639 aN) (by decide +kernel)
lemma p641 : Imp 0x7c07c07c0 9 := pOne [(0x740740740,8)] (by decide) (aC p103 aN) (by decide +kernel)
lemma p642 : Imp 0x7c07c001f 9 := pOne [(0x6c06c001b,8)] (by decide) (aC p396 aN) (by decide +kernel)
lemma p643 : Imp 0x7c07df 8 := pOne [(0x74075d,7)] (by decide) (aC p113 aN) (by decide +kernel)
lemma p644 : Imp 0x5c05c05c0 8 := pOne [(0x540540540,7)] (by decide) (aC p106 aN) (by decide +kernel)
lemma p645 : Imp 0x5c05c05d7 9 := pOne [(0x5c05c05c0,8)] (by decide) (aC p644 aN) (by decide +kernel)
lemma p646 : Imp 0x3c00003cf 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p647 : Imp 0x3c03cf 7 := pOne [(0x34034d,6)] (by decide) (aC p112 aN) (by decide +kernel)
lemma p648 : Imp 0x38000038e 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p649 : Imp 0x38038038e 5 := pOne [(0x38000038e,4)] (by decide) (aC p648 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p650 : Imp 0x3c03c03cf 10 := pOne [(0x3c03c03c0,8),(0x3c03c000f,6),(0x3c00003cf,7),(0x3c03cf,7),(0x38038038e,5),(0x34034034d,8),(0x2c02c02cb,7)] (by decide) (aC p632 (aC p165 (aC p646 (aC p647 (aC p649 (aC p118 (aC p486 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p651 : Imp 0x7c07c07df 12 := pOne [(0x7c07c07c0,9),(0x7c07c001f,9),(0x7c07df,8),(0x74074075d,10),(0x6c06c06db,10),(0x5c05c05d7,9),(0x3c03c03cf,10)] (by decide) (aC p641 (aC p642 (aC p643 (aC p119 (aC p487 (aC p645 (aC p650 aN))))))) (by decide +kernel)
lemma p652 : Imp 0x78001e780 8 := pOne [(0x68001a680,7)] (by decide) (aC p450 aN) (by decide +kernel)
lemma p653 : Imp 0x7c001f7c0 9 := pOne [(0x78001e780,8)] (by decide) (aC p652 aN) (by decide +kernel)
lemma p654 : Imp 0x78001e01e 8 := pOne [(0x70001c01c,7)] (by decide) (aC p12 aN) (by decide +kernel)
lemma p655 : Imp 0x7c001f01f 9 := pOne [(0x78001e01e,8)] (by decide) (aC p654 aN) (by decide +kernel)
lemma p656 : Imp 0x1f7df 8 := pOne [(0x1d75d,7)] (by decide) (aC p121 aN) (by decide +kernel)
lemma p657 : Imp 0x78001e79e 9 := pOne [(0x78001e780,8)] (by decide) (aC p652 aN) (by decide +kernel)
lemma p658 : Imp 0xf3cf 7 := pOne [(0xd34d,6)] (by decide) (aC p120 aN) (by decide +kernel)
lemma p659 : Imp 0x1c00001c7 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p660 : Imp 0x1c00071c7 5 := pOne [(0x1c00001c7,4)] (by decide) (aC p659 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p661 : Imp 0x3c000f3cf 10 := pOne [(0x3c000f3c0,6),(0x3c000f00f,8),(0x3c00003cf,7),(0xf3cf,7),(0x34000d34d,8),(0x2c000b2cb,7),(0x1c00071c7,5)] (by decide) (aC p634 (aC p167 (aC p646 (aC p658 (aC p125 (aC p463 (aC p660 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p662 : Imp 0x7c001f7df 12 := pOne [(0x7c001f7c0,9),(0x7c001f01f,9),(0x1f7df,8),(0x78001e79e,9),(0x74001d75d,10),(0x6c001b6db,10),(0x3c000f3cf,10)] (by decide) (aC p653 (aC p655 (aC p656 (aC p657 (aC p126 (aC p464 (aC p661 aN))))))) (by decide +kernel)
lemma p663 : Imp 0x7c07df7c0 12 := pOne [(0x6c06db6c0,11)] (by decide) (aC p500 aN) (by decide +kernel)
lemma p664 : Imp 0x7df7c0 9 := pOne [(0x75d740,8)] (by decide) (aC p105 aN) (by decide +kernel)
lemma p665 : Imp 0x7c07df000 9 := pOne [(0x74075d000,8)] (by decide) (aC p37 aN) (by decide +kernel)
lemma p666 : Imp 0x7df01f 9 := pOne [(0x75d01d,8)] (by decide) (aC p42 aN) (by decide +kernel)
lemma p667 : Imp 0x5c05c0017 8 := pOne [(0x4c04c0013,7)] (by decide) (aC p395 aN) (by decide +kernel)
lemma p668 : Imp 0x5c05d7017 9 := pOne [(0x5c05c0017,8)] (by decide) (aC p667 aN) (by decide +kernel)
lemma p669 : Imp 0x78079e780 9 := pOne [(0x78001e780,8)] (by decide) (aC p652 aN) (by decide +kernel)
lemma p670 : Imp 0x4c04d34d3 9 := pOne [(0x4c04d34c0,8)] (by decide) (aC p498 aN) (by decide +kernel)
lemma p671 : Imp 0x5c05d75c0 9 := pOne [(0x5c05c05c0,8)] (by decide) (aC p644 aN) (by decide +kernel)
lemma p672 : Imp 0x68069a69a 9 := pOne [(0x68069a680,8)] (by decide) (aC p497 aN) (by decide +kernel)
lemma p673 : Imp 0x6db6db 9 := pOne [(0x6db6c0,8)] (by decide) (aC p496 aN) (by decide +kernel)
lemma p674 : Imp 0x78079e01e 9 := pOne [(0x78001e01e,8)] (by decide) (aC p654 aN) (by decide +kernel)
lemma p675 : Imp 0x3cf3cf 9 := pOne [(0x3cf3c0,8)] (by decide) (aC p635 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p676 : Imp 0x7c07df7df 14 := pOne [(0x6c06db6db,12),(0x74075d75d,12),(0x7c07df01f,12),(0x3c03cf3cf,12),(0x7c07c07df,12),(0x7c001f7df,12),(0x7c07df7c0,12),(0x6c06db6c0,11),(0x6c06db01b,11),(0x3c03cf00f,11),(0x3c03cf3c0,11),(0x74075d740,10),(0x74075d01d,10),(0x3c000f3cf,10),(0x3c03c03cf,10),(0x6c001b6db,10),(0x74001d75d,10),(0x74074075d,10),(0x6c06c06db,10),(0x78001e79e,9),(0x7df7c0,9),(0x70071c71c,9),(0x7c07df000,9),(0x7df01f,9),(0x7c07c07c0,9),(0x5c05d7017,9),(0x5c05c05d7,9),(0x7c001f7c0,9),(0x7c07c001f,9),(0x640659659,9),(0x2c02cb2cb,9),(0x78079e780,9),(0x34034d34d,9),(0x4c04d34d3,9),(0x5c05d75c0,9),(0x540555555,9),(0x7c001f01f,9),(0x75d75d,9),(0x68069a69a,9),(0x6db6db,9),(0x78079e01e,9),(0x3cf3cf,9),(0x3c03c03c0,8),(0x6c00006db,8),(0x75d740,8),(0x6c06c001b,8),(0x6db6c0,8),(0x5c05c0017,8),(0x78001e780,8),(0x2cb2cb,8),(0x3c000f00f,8),(0x6c001b01b,8),(0x74001d01d,8),(0x78001e01e,8),(0x70001c71c,8),(0x68001a69a,8),(0x640019659,8),(0x4c00134d3,8),(0x6c001b6c0,8),(0x34000d34d,8),(0x34d34d,8),(0x2c02cb00b,8),(0x68069a680,8),(0x640659640,8),(0x540555540,8),(0x4c04d34c0,8),(0x34034d340,8),(0x2c02cb2c0,8),(0x1c01c71c0,8),(0x70071c01c,8),(0x68069a01a,8),(0x640659019,8),(0x3cf00f,8),(0x4c04d3013,8),(0x38038e00e,8),(0x34034d00d,8),(0x540540555,8),(0x3cf3c0,8),(0x5c05c05c0,8),(0x6c06c06c0,8)] (by decide) (aC p597 (aC p131 (aC p631 (aC p640 (aC p651 (aC p662 (aC p663 (aC p500 (aC p407 (aC p173 (aC p639 (aC p109 (aC p44 (aC p661 (aC p650 (aC p464 (aC p126 (aC p119 (aC p487 (aC p657 (aC p664 (aC p128 (aC p665 (aC p666 (aC p641 (aC p668 (aC p645 (aC p653 (aC p642 (aC p87 (aC p595 (aC p669 (aC p130 (aC p670 (aC p671 (aC p129 (aC p655 (aC p127 (aC p672 (aC p673 (aC p674 (aC p675 (aC p632 (aC p442 (aC p105 (aC p396 (aC p496 (aC p667 (aC p652 (aC p589 (aC p167 (aC p404 (aC p40 (aC p654 (aC p122 (aC p460 (aC p81 (aC p462 (aC p451 (aC p125 (aC p152 (aC p171 (aC p497 (aC p62 (aC p107 (aC p498 (aC p108 (aC p499 (aC p638 (aC p13 (aC p382 (aC p35 (aC p168 (aC p406 (aC p169 (aC p24 (aC p116 (aC p635 (aC p644 (aC p474 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p677 : Imp 0x7df01f7df 14 := pOne [(0x6db01b6db,13)] (by decide) (aC p472 aN) (by decide +kernel)
lemma p678 : Imp 0x7df7c07df 14 := pOne [(0x6db6c06db,13)] (by decide) (aC p493 aN) (by decide +kernel)
lemma p679 : Imp 0x75d740000 8 := pOne [(0x659640000,7)] (by decide) (aC p318 aN) (by decide +kernel)
lemma p680 : Imp 0x75d01d000 8 := pOne [(0x659019000,7)] (by decide) (aC p328 aN) (by decide +kernel)
lemma p681 : Imp 0x1d75d000 6 := pOne [(0xd34d000,5)] (by decide) (aC p253 aN) (by decide +kernel)
lemma p682 : Imp 0x71c01c000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p683 : Imp 0x71c71c000 7 := pOne [(0x71c01c000,6)] (by decide) (aC p682 aN) (by decide +kernel)
lemma p684 : Imp 0x555540000 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p685 : Imp 0x555555000 7 := pOne [(0x555540000,6)] (by decide) (aC p684 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p686 : Imp 0x75d75d000 10 := pOne [(0x75d740000,8),(0x75d01d000,8),(0x74075d000,8),(0x1d75d000,6),(0x71c71c000,7),(0x659659000,8),(0x555555000,7)] (by decide) (aC p679 (aC p680 (aC p37 (aC p681 (aC p683 (aC p337 (aC p685 aN))))))) (by decide +kernel)
lemma p687 : Imp 0x7df7df000 11 := pOne [(0x75d75d000,10)] (by decide) (aC p686 aN) (by decide +kernel)
lemma p688 : Imp 0x7df7c001f 12 := pOne [(0x6db6c001b,11)] (by decide) (aC p400 aN) (by decide +kernel)
lemma p689 : Imp 0x7df01f000 9 := pOne [(0x75d01d000,8)] (by decide) (aC p680 aN) (by decide +kernel)
lemma p690 : Imp 0x1e01e01e 7 := pOne [(0xe00e00e,6)] (by decide) (aC p202 aN) (by decide +kernel)
lemma p691 : Imp 0x1f01f01f 8 := pOne [(0x1e01e01e,7)] (by decide) (aC p690 aN) (by decide +kernel)
lemma p692 : Imp 0x79e01e000 7 := pOne [(0x71c01c000,6)] (by decide) (aC p682 aN) (by decide +kernel)
lemma p693 : Imp 0x71c01c01c 8 := pOne [(0x70001c01c,7)] (by decide) (aC p12 aN) (by decide +kernel)
lemma p694 : Imp 0x596000016 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p695 : Imp 0x596016016 6 := pOne [(0x596000016,5)] (by decide) (aC p694 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p696 : Imp 0x79e01e01e 10 := pOne [(0x79e01e000,7),(0x78001e01e,8),(0x1e01e01e,7),(0x71c01c01c,8),(0x69a01a01a,8),(0x596016016,6),(0x38e00e00e,8)] (by decide) (aC p692 (aC p654 (aC p690 (aC p693 (aC p418 (aC p695 (aC p212 aN))))))) (by decide +kernel)
lemma p697 : Imp 0x75d01d01d 9 := pOne [(0x75d01d000,8)] (by decide) (aC p680 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p698 : Imp 0x7df01f01f 12 := pOne [(0x7df01f000,9),(0x7c001f01f,9),(0x1f01f01f,8),(0x79e01e01e,10),(0x75d01d01d,9),(0x6db01b01b,10),(0x3cf00f00f,10)] (by decide) (aC p689 (aC p655 (aC p691 (aC p696 (aC p697 (aC p420 (aC p230 aN))))))) (by decide +kernel)
lemma p699 : Imp 0x1f7df01f 11 := pOne [(0xf3cf00f,10)] (by decide) (aC p258 aN) (by decide +kernel)
lemma p700 : Imp 0x79e79e01e 11 := pOne [(0x79e01e01e,10)] (by decide) (aC p696 aN) (by decide +kernel)
lemma p701 : Imp 0xd34000d 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p702 : Imp 0x1d74001d 5 := pOne [(0xd34000d,4)] (by decide) (aC p701 aN) (by decide +kernel)
lemma p703 : Imp 0x71c00001c 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p704 : Imp 0x71c70001c 6 := pOne [(0x71c00001c,5)] (by decide) (aC p703 aN) (by decide +kernel)
lemma p705 : Imp 0x555540015 7 := pOne [(0x555540000,6)] (by decide) (aC p684 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p706 : Imp 0x75d74001d 10 := pOne [(0x75d740000,8),(0x74074001d,7),(0x1d74001d,5),(0x71c70001c,6),(0x659640019,8),(0x555540015,7),(0x34d34000d,7)] (by decide) (aC p679 (aC p39 (aC p702 (aC p704 (aC p346 (aC p705 (aC p303 aN))))))) (by decide +kernel)
lemma p707 : Imp 0x71c71c01c 9 := pOne [(0x71c01c01c,8)] (by decide) (aC p693 aN) (by decide +kernel)
lemma p708 : Imp 0x555555015 8 := pOne [(0x555555000,7)] (by decide) (aC p685 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p709 : Imp 0x75d75d01d 12 := pOne [(0x75d75d000,10),(0x75d74001d,10),(0x75d01d01d,9),(0x74075d01d,10),(0x71c71c01c,9),(0x659659019,9),(0x555555015,8)] (by decide) (aC p686 (aC p706 (aC p697 (aC p44 (aC p707 (aC p367 (aC p708 aN))))))) (by decide +kernel)
lemma p710 : Imp 0x5d75c0000 7 := pOne [(0x555540000,6)] (by decide) (aC p684 aN) (by decide +kernel)
lemma p711 : Imp 0x175c0017 5 := pOne [(0x71c0007,4)] (by decide) (aC p256 aN) (by decide +kernel)
lemma p712 : Imp 0x596580016 6 := pOne [(0x596000016,5)] (by decide) (aC p694 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p713 : Imp 0x5d75c0017 10 := pOne [(0x5d75c0000,7),(0x5c05c0017,8),(0x175c0017,5),(0x596580016,6),(0x555540015,7),(0x4d34c0013,8),(0x1c71c0007,7)] (by decide) (aC p710 (aC p667 (aC p711 (aC p712 (aC p705 (aC p399 (aC p293 aN))))))) (by decide +kernel)
lemma p714 : Imp 0x5d75d7017 11 := pOne [(0x5d75c0017,10)] (by decide) (aC p713 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p715 : Imp 0x7df7df01f 14 := pOne [(0x7df7df000,11),(0x7df7c001f,12),(0x7df01f01f,12),(0x7c07df01f,12),(0x1f7df01f,11),(0x79e79e01e,11),(0x75d75d01d,12),(0x6db6db01b,12),(0x5d75d7017,11),(0x3cf3cf00f,12)] (by decide) (aC p687 (aC p688 (aC p698 (aC p631 (aC p699 (aC p700 (aC p709 (aC p401 (aC p714 (aC p260 aN)))))))))) (by decide +kernel)
lemma p716 : Imp 0x7df7c0000 9 := pOne [(0x75d740000,8)] (by decide) (aC p679 aN) (by decide +kernel)
lemma p717 : Imp 0x1f7c07c0 8 := pOne [(0x1b6c06c0,7)] (by decide) (aC p476 aN) (by decide +kernel)
lemma p718 : Imp 0x75d740740 9 := pOne [(0x75d740000,8)] (by decide) (aC p679 aN) (by decide +kernel)
lemma p719 : Imp 0x71c01c0 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p720 : Imp 0x175c05c0 7 := pOne [(0x71c01c0,6)] (by decide) (aC p719 aN) (by decide +kernel)
lemma p721 : Imp 0x596000580 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p722 : Imp 0x596580580 6 := pOne [(0x596000580,5)] (by decide) (aC p721 aN) (by decide +kernel)
lemma p723 : Imp 0x555540540 8 := pOne [(0x540540540,7)] (by decide) (aC p106 aN) (by decide +kernel)
lemma p724 : Imp 0x1c71c01c0 8 := pOne [(0x1c01c01c0,7)] (by decide) (aC p637 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p725 : Imp 0x5d75c05c0 10 := pOne [(0x5d75c0000,7),(0x5c05c05c0,8),(0x175c05c0,7),(0x596580580,6),(0x555540540,8),(0x4d34c04c0,8),(0x1c71c01c0,8)] (by decide) (aC p710 (aC p644 (aC p720 (aC p722 (aC p723 (aC p478 (aC p724 aN))))))) (by decide +kernel)
lemma p726 : Imp 0x3cf0003c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p727 : Imp 0xf3c03c0 7 := pOne [(0xb2c02c0,6)] (by decide) (aC p475 aN) (by decide +kernel)
lemma p728 : Imp 0x38e000380 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p729 : Imp 0x38e380380 5 := pOne [(0x38e000380,4)] (by decide) (aC p728 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p730 : Imp 0x3cf3c03c0 10 := pOne [(0x3cf3c0000,6),(0x3cf0003c0,7),(0x3c03c03c0,8),(0xf3c03c0,7),(0x38e380380,5),(0x2cb2c02c0,7),(0x1c71c01c0,8)] (by decide) (aC p302 (aC p726 (aC p632 (aC p727 (aC p729 (aC p479 (aC p724 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p731 : Imp 0x7df7c07c0 12 := pOne [(0x7df7c0000,9),(0x7c07c07c0,9),(0x1f7c07c0,8),(0x75d740740,9),(0x6db6c06c0,10),(0x5d75c05c0,10),(0x3cf3c03c0,10)] (by decide) (aC p716 (aC p641 (aC p717 (aC p718 (aC p480 (aC p725 (aC p730 aN))))))) (by decide +kernel)
lemma p732 : Imp 0x7df01f7c0 12 := pOne [(0x6db01b6c0,11)] (by decide) (aC p457 aN) (by decide +kernel)
lemma p733 : Imp 0xf00f3c0 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p734 : Imp 0xe00e380 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p735 : Imp 0xe38e380 5 := pOne [(0xe00e380,4)] (by decide) (aC p734 aN) (by decide +kernel)
lemma p736 : Imp 0x71c71c0 7 := pOne [(0x71c01c0,6)] (by decide) (aC p719 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p737 : Imp 0xf3cf3c0 10 := pOne [(0xf3cf000,6),(0xf3c03c0,7),(0xf00f3c0,7),(0x3cf3c0,8),(0xe38e380,5),(0xb2cb2c0,8),(0x71c71c0,7)] (by decide) (aC p254 (aC p727 (aC p733 (aC p635 (aC p735 (aC p555 (aC p736 aN))))))) (by decide +kernel)
lemma p738 : Imp 0x1f7df7c0 11 := pOne [(0xf3cf3c0,10)] (by decide) (aC p737 aN) (by decide +kernel)
lemma p739 : Imp 0x1e01e780 5 := pOne [(0xe00e380,4)] (by decide) (aC p734 aN) (by decide +kernel)
lemma p740 : Imp 0x71c01c700 7 := pOne [(0x71c01c000,6)] (by decide) (aC p682 aN) (by decide +kernel)
lemma p741 : Imp 0x596016580 6 := pOne [(0x596000580,5)] (by decide) (aC p721 aN) (by decide +kernel)
lemma p742 : Imp 0x38e00e380 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p743 : Imp 0x79e01e780 10 := pOne [(0x79e01e000,7),(0x78001e780,8),(0x1e01e780,5),(0x71c01c700,7),(0x69a01a680,8),(0x596016580,6),(0x38e00e380,7)] (by decide) (aC p692 (aC p652 (aC p739 (aC p740 (aC p454 (aC p741 (aC p742 aN))))))) (by decide +kernel)
lemma p744 : Imp 0x79e79e780 11 := pOne [(0x79e01e780,10)] (by decide) (aC p743 aN) (by decide +kernel)
lemma p745 : Imp 0xd00d340 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p746 : Imp 0x1d01d740 5 := pOne [(0xd00d340,4)] (by decide) (aC p745 aN) (by decide +kernel)
lemma p747 : Imp 0x555000540 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p748 : Imp 0x555015540 6 := pOne [(0x555000540,5)] (by decide) (aC p747 aN) (by decide +kernel)
lemma p749 : Imp 0x34d00d340 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p750 : Imp 0x75d01d740 10 := pOne [(0x75d01d000,8),(0x74001d740,7),(0x1d01d740,5),(0x71c01c700,7),(0x659019640,8),(0x555015540,6),(0x34d00d340,7)] (by decide) (aC p680 (aC p104 (aC p746 (aC p740 (aC p329 (aC p748 (aC p749 aN))))))) (by decide +kernel)
lemma p751 : Imp 0x71c71c700 8 := pOne [(0x71c71c000,7)] (by decide) (aC p683 aN) (by decide +kernel)
lemma p752 : Imp 0x555555540 9 := pOne [(0x555540540,8)] (by decide) (aC p723 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p753 : Imp 0x75d75d740 12 := pOne [(0x75d75d000,10),(0x75d740740,9),(0x75d01d740,10),(0x74075d740,10),(0x71c71c700,8),(0x659659640,9),(0x555555540,9)] (by decide) (aC p686 (aC p718 (aC p750 (aC p109 (aC p751 (aC p338 (aC p752 aN))))))) (by decide +kernel)
lemma p754 : Imp 0x5d75d75c0 11 := pOne [(0x5d75c05c0,10)] (by decide) (aC p725 aN) (by decide +kernel)
lemma p755 : Imp 0x3cf3cf3c0 12 := pOne [(0x3c03cf3c0,11)] (by decide) (aC p639 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p756 : Imp 0x7df7df7c0 14 := pOne [(0x7df7df000,11),(0x7df7c07c0,12),(0x7df01f7c0,12),(0x7c07df7c0,12),(0x1f7df7c0,11),(0x79e79e780,11),(0x75d75d740,12),(0x6db6db6c0,12),(0x5d75d75c0,11),(0x3cf3cf3c0,12)] (by decide) (aC p687 (aC p731 (aC p732 (aC p663 (aC p738 (aC p744 (aC p753 (aC p522 (aC p754 (aC p755 aN)))))))))) (by decide +kernel)
lemma p757 : Imp 0x75d75d75d 13 := pOne [(0x75d75d740,12)] (by decide) (aC p753 aN) (by decide +kernel)
lemma p758 : Imp 0x3cf3cf3cf 13 := pOne [(0x3cf3cf3c0,12)] (by decide) (aC p755 aN) (by decide +kernel)
lemma p759 : Imp 0xf3cf3cf 11 := pOne [(0xf3cf3c0,10)] (by decide) (aC p737 aN) (by decide +kernel)
lemma p760 : Imp 0x1c70001c0 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p761 : Imp 0x1c70071c0 6 := pOne [(0x1c70001c0,5)] (by decide) (aC p760 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p762 : Imp 0x3cf00f3c0 10 := pOne [(0x3cf00f000,6),(0x3cf0003c0,7),(0x3c000f3c0,6),(0xf00f3c0,7),(0x38e00e380,7),(0x34d00d340,7),(0x2cb00b2c0,6),(0x1c70071c0,6)] (by decide) (aC p225 (aC p726 (aC p634 (aC p733 (aC p742 (aC p749 (aC p456 (aC p761 aN)))))))) (by decide +kernel)
lemma p763 : Imp 0x3cf00f3cf 11 := pOne [(0x3cf00f3c0,10)] (by decide) (aC p762 aN) (by decide +kernel)
lemma p764 : Imp 0x75d01d75d 11 := pOne [(0x75d01d740,10)] (by decide) (aC p750 aN) (by decide +kernel)
lemma p765 : Imp 0x79e01e79e 11 := pOne [(0x79e01e780,10)] (by decide) (aC p743 aN) (by decide +kernel)
lemma p766 : Imp 0x5d75c05d7 11 := pOne [(0x5d75c05c0,10)] (by decide) (aC p725 aN) (by decide +kernel)
lemma p767 : Imp 0x3cf3c03cf 11 := pOne [(0x3cf3c03c0,10)] (by decide) (aC p730 aN) (by decide +kernel)
lemma p768 : Imp 0x75d74075d 11 := pOne [(0x75d74001d,10)] (by decide) (aC p706 aN) (by decide +kernel)
def q769 : List (ℕ × ℕ) := [(0x6db6db6db,14),(0x7c07df7df,14),(0x7df01f7df,14),(0x7df7c07df,14),(0x7df7df01f,14),(0x7df7df7c0,14),(0x6db6c06db,13),(0x6db01b6db,13),(0x75d75d75d,13),(0x3cf3cf3cf,13),(0x6db6db01b,12),(0x7df7c07c0,12),(0x7c001f7df,12),(0x7df7c001f,12),(0x75d75d740,12),(0x7c07c07df,12),(0x3cf3cf00f,12),(0x7df01f7c0,12),(0x7c07df01f,12),(0x75d75d01d,12),(0x7df01f01f,12),(0x7c07df7c0,12),(0x3cf3cf3c0,12),(0x3c03cf3cf,12),(0x6c06db6db,12),(0x74075d75d,12),(0x6db6db6c0,12),(0x6db6c001b,11),(0x6db01b6c0,11),(0x6c06db01b,11),(0x3c03cf3c0,11),(0x6c06db6c0,11),(0x3c03cf00f,11),(0x6db0006db,11),(0xf3cf3cf,11),(0x79e79e780,11),(0x79e79e01e,11),(0x3cf00f3cf,11),(0x5d75d7017,11),(0x1f7df01f,11),(0x75d01d75d,11),(0x79e01e79e,11),(0x7df7df000,11),(0x1f7df7c0,11),(0x5d75d75c0,11),(0x5d75c05d7,11),(0x3cf3c03cf,11),(0x75d74075d,11),(0x6db01b01b,10),(0x5d75c05c0,10),(0x74075d740,10),(0x79e01e01e,10),(0x3cf00f3c0,10),(0xf3cf00f,10),(0x75d01d740,10),(0x79e01e780,10),(0x3cf00f00f,10),(0x74075d01d,10),(0x3c000f3cf,10),(0x6c001b6db,10),(0xf3cf3c0,10),(0x6db6c06c0,10),(0x74074075d,10),(0x3cf3c000f,10),(0x6c06c06db,10),(0x5d75c0017,10),(0x3cf3c03c0,10),(0x3c03c03cf,10),(0x75d75d000,10),(0x75d74001d,10),(0x74001d75d,10),(0x7df7c0,9),(0x4c04d34d3,9),(0x68069a69a,9),(0x78079e780,9),(0x34034d34d,9),(0x70071c71c,9),(0x75d75d,9),(0x2c02cb2cb,9),(0x640659659,9)]
set_option maxHeartbeats 0 in
lemma c769_0 : chk q769 0x7df7df7df 15 0x7ff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_1 : chk q769 0x7df7df7df 15 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_2 : chk q769 0x7df7df7df 15 0x1000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_3 : chk q769 0x7df7df7df 15 0x2000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_4 : chk q769 0x7df7df7df 15 0x4000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_5 : chk q769 0x7df7df7df 15 0x8000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_6 : chk q769 0x7df7df7df 15 0x1ffc003f0000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_7 : chk q769 0x7df7df7df 15 0x200000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_8 : chk q769 0x7df7df7df 15 0x1c00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_9 : chk q769 0x7df7df7df 15 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_10 : chk q769 0x7df7df7df 15 0x1fff0003c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_11 : chk q769 0x7df7df7df 15 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_12 : chk q769 0x7df7df7df 15 0x7c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_13 : chk q769 0x7df7df7df 15 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_14 : chk q769 0x7df7df7df 15 0x1f00003ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_15 : chk q769 0x7df7df7df 15 0x400003fe00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_16 : chk q769 0x7df7df7df 15 0x1000003ff8000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_17 : chk q769 0x7df7df7df 15 0x40000003f0000003fc000003fe000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c769_18 : chk q769 0x7df7df7df 15 0x30000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p769 : Imp 0x7df7df7df 16 := pChk q769 [(0x7ff000000000,FF,1),(0x800000000000,FF,1),(0x1000000000000,FF,1),(0x2000000000000,FF,1),(0x4000000000000,FF,1),(0x8000000000000,FF,1),(0x1ffc003f0000000000000,FF,1),(0x200000000000000000000,FF,1),(0x1c00000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x1fff0003c000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x7c0003c00000000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0x1f00003ff000000000000000000000000000000000000,FF,1),(0x400003fe00000000000000000000000000000000000000000000,FF,1),(0x1000003ff8000000000000000000000000000000000000000000000000000,FF,1),(0x40000003f0000003fc000003fe000000000000000000000000000000000000000000000000000000000000,FF,1),(0x30000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p494 (aC p676 (aC p677 (aC p678 (aC p715 (aC p756 (aC p493 (aC p472 (aC p757 (aC p758 (aC p401 (aC p731 (aC p662 (aC p688 (aC p753 (aC p651 (aC p260 (aC p732 (aC p631 (aC p709 (aC p698 (aC p663 (aC p755 (aC p640 (aC p597 (aC p131 (aC p522 (aC p400 (aC p457 (aC p407 (aC p639 (aC p500 (aC p173 (aC p449 (aC p759 (aC p744 (aC p700 (aC p763 (aC p714 (aC p699 (aC p764 (aC p765 (aC p687 (aC p738 (aC p754 (aC p766 (aC p767 (aC p768 (aC p420 (aC p725 (aC p109 (aC p696 (aC p762 (aC p258 (aC p750 (aC p743 (aC p230 (aC p44 (aC p661 (aC p464 (aC p737 (aC p480 (aC p119 (aC p304 (aC p487 (aC p713 (aC p730 (aC p650 (aC p686 (aC p706 (aC p126 (aC p664 (aC p670 (aC p672 (aC p669 (aC p130 (aC p128 (aC p127 (aC p595 (aC p87 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c769_0 (aC c769_1 (aC c769_2 (aC c769_3 (aC c769_4 (aC c769_5 (aC c769_6 (aC c769_7 (aC c769_8 (aC c769_9 (aC c769_10 (aC c769_11 (aC c769_12 (aC c769_13 (aC c769_14 (aC c769_15 (aC c769_16 (aC c769_17 (aC c769_18 aN)))))))))))))))))))
lemma p770 : Imp 0xfc0ffffff 16 := pOne [(0xf40f7df7d,15)] (by decide) (aC p161 aN) (by decide +kernel)
lemma p771 : Imp 0xf3cf00000 8 := pOne [(0xe38e00000,7)] (by decide) (aC p308 aN) (by decide +kernel)
lemma p772 : Imp 0xf3c03c000 7 := pOne [(0xb2c02c000,6)] (by decide) (aC p205 aN) (by decide +kernel)
lemma p773 : Imp 0x3cf3c000 8 := pOne [(0x2cb2c000,7)] (by decide) (aC p232 aN) (by decide +kernel)
lemma p774 : Imp 0xd34d00000 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p775 : Imp 0xd34d34000 6 := pOne [(0xd34d00000,5)] (by decide) (aC p774 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p776 : Imp 0xf3cf3c000 10 := pOne [(0xf3cf00000,8),(0xf3c03c000,7),(0xf00f3c000,8),(0x3cf3c000,8),(0xe38e38000,8),(0xd34d34000,6),(0xb2cb2c000,8),(0x71c71c000,7)] (by decide) (aC p771 (aC p772 (aC p1 (aC p773 (aC p333 (aC p775 (aC p270 (aC p683 aN)))))))) (by decide +kernel)
lemma p777 : Imp 0xf3cf00f00 9 := pOne [(0xf3cf00000,8)] (by decide) (aC p771 aN) (by decide +kernel)
lemma p778 : Imp 0x2c02cb00 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p779 : Imp 0x3c03cf00 5 := pOne [(0x2c02cb00,4)] (by decide) (aC p778 aN) (by decide +kernel)
lemma p780 : Imp 0xd34000d00 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p781 : Imp 0xd34034d00 5 := pOne [(0xd34000d00,4)] (by decide) (aC p780 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p782 : Imp 0xf3c03cf00 9 := pOne [(0xf3c03c000,7),(0xf0003cf00,7),(0x3c03cf00,5),(0xe38038e00,7),(0xd34034d00,5),(0x71c01c700,7)] (by decide) (aC p772 (aC p89 (aC p779 (aC p325 (aC p781 (aC p740 aN)))))) (by decide +kernel)
lemma p783 : Imp 0xd34d00d00 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p784 : Imp 0xd34d34d00 8 := pOne [(0xd34d00d00,7)] (by decide) (aC p783 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p785 : Imp 0xf3cf3cf00 12 := pOne [(0xf3cf3c000,10),(0xf3cf00f00,9),(0xf3c03cf00,9),(0xf00f3cf00,10),(0xe38e38e00,9),(0xd34d34d00,8),(0x71c71c700,8)] (by decide) (aC p776 (aC p777 (aC p782 (aC p101 (aC p334 (aC p784 (aC p751 aN))))))) (by decide +kernel)
lemma p786 : Imp 0xf7d03d000 9 := pOne [(0xe79039000,8)] (by decide) (aC p321 aN) (by decide +kernel)
lemma p787 : Imp 0x2d02db40 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p788 : Imp 0x3d03df40 8 := pOne [(0x2d02db40,7)] (by decide) (aC p787 aN) (by decide +kernel)
lemma p789 : Imp 0xb6d02db40 9 := pOne [(0xb6d02d000,8)] (by decide) (aC p200 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p790 : Imp 0xf7d03df40 12 := pOne [(0xf7d03d000,9),(0xf4003df40,8),(0x3d03df40,8),(0xf3c03cf00,9),(0xe79039e40,10),(0xb6d02db40,9),(0x75d01d740,10)] (by decide) (aC p786 (aC p90 (aC p788 (aC p782 (aC p330 (aC p789 (aC p750 aN))))))) (by decide +kernel)
lemma p791 : Imp 0xf7df40000 9 := pOne [(0xf3cf00000,8)] (by decide) (aC p771 aN) (by decide +kernel)
lemma p792 : Imp 0x3df7d000 9 := pOne [(0x3cf3c000,8)] (by decide) (aC p773 aN) (by decide +kernel)
lemma p793 : Imp 0xd75d40000 7 := pOne [(0xc71c40000,6)] (by decide) (aC p344 aN) (by decide +kernel)
lemma p794 : Imp 0xd75d75000 8 := pOne [(0xd75d40000,7)] (by decide) (aC p793 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p795 : Imp 0xf7df7d000 12 := pOne [(0xf7df40000,9),(0xf7d03d000,9),(0xf40f7d000,9),(0x3df7d000,9),(0xf3cf3c000,10),(0xe79e79000,9),(0xd75d75000,8),(0xb6db6d000,10),(0x75d75d000,10)] (by decide) (aC p791 (aC p786 (aC p47 (aC p792 (aC p776 (aC p310 (aC p794 (aC p298 (aC p686 aN))))))))) (by decide +kernel)
lemma p796 : Imp 0x25940940 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p797 : Imp 0x35d40d40 6 := pOne [(0x25940940,5)] (by decide) (aC p796 aN) (by decide +kernel)
lemma p798 : Imp 0x965940940 6 := pOne [(0x965940000,5)] (by decide) (aC p290 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p799 : Imp 0xd75d40d40 10 := pOne [(0xd75d40000,7),(0x35d40d40,6),(0xd34d00d00,7),(0xc71c40c40,8),(0x965940940,6),(0x555540540,8)] (by decide) (aC p793 (aC p797 (aC p783 (aC p316 (aC p798 (aC p723 aN)))))) (by decide +kernel)
lemma p800 : Imp 0xd75d75d40 11 := pOne [(0xd75d40d40,10)] (by decide) (aC p799 aN) (by decide +kernel)
lemma p801 : Imp 0xb6db6db40 11 := pOne [(0xb6db6d000,10)] (by decide) (aC p298 aN) (by decide +kernel)
lemma p802 : Imp 0x2db40b40 6 := pOne [(0x29a40a40,5)] (by decide) (aC p313 aN) (by decide +kernel)
lemma p803 : Imp 0x29a69a40 7 := pOne [(0x29a69000,6)] (by decide) (aC p246 aN) (by decide +kernel)
lemma p804 : Imp 0x25965940 6 := pOne [(0x25940940,5)] (by decide) (aC p796 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p805 : Imp 0x2db6db40 10 := pOne [(0x2db6d000,8),(0x2db40b40,6),(0x2d02db40,7),(0xb6db40,8),(0x29a69a40,7),(0x25965940,6)] (by decide) (aC p244 (aC p802 (aC p787 (aC p92 (aC p803 (aC p804 aN)))))) (by decide +kernel)
lemma p806 : Imp 0x3df7df40 11 := pOne [(0x2db6db40,10)] (by decide) (aC p805 aN) (by decide +kernel)
lemma p807 : Imp 0xf7df40f40 11 := pOne [(0xe79e40e40,10)] (by decide) (aC p320 aN) (by decide +kernel)
lemma p808 : Imp 0xb6db40b40 9 := pOne [(0xb6db40000,7),(0x2db40b40,6),(0xa69a40a40,7),(0x965940940,6)] (by decide) (aC p296 (aC p802 (aC p317 (aC p798 aN)))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p809 : Imp 0xf7df7df40 14 := pOne [(0xe79e79e40,12),(0xf3cf3cf00,12),(0xf7d03df40,12),(0xf40f7df40,12),(0x75d75d740,12),(0xf7df7d000,12),(0xd75d75d40,11),(0xb6db6db40,11),(0x3df7df40,11),(0xf7df40f40,11),(0x2db6db40,10),(0x75d01d740,10),(0x75d75d000,10),(0xe79e40e40,10),(0xd75d40d40,10),(0x74075d740,10),(0xe40e79e40,10),(0xf00f3cf00,10),(0xe79039e40,10),(0xb6db6d000,10),(0xf3cf3c000,10),(0x659659640,9),(0xa69a69a40,9),(0xb40b6db40,9),(0x555555540,9),(0xf7df40000,9),(0xc71c71c40,9),(0x75d740740,9),(0xf40f7d000,9),(0xb6db40b40,9),(0xf3c03cf00,9),(0xe38e38e00,9),(0xe79e79000,9),(0xf3cf00f00,9),(0xf7df40,9),(0xf7d03d000,9),(0xb6d02db40,9),(0x3df7d000,9),(0x75d740,8),(0xb6d02d000,8),(0x75d01d000,8),(0xe79000e40,8),(0x659019640,8),(0xe79039000,8),(0xb6db40,8),(0xe00e38e00,8),(0xa40a69a40,8),(0x640659640,8),(0x540555540,8),(0x34034d340,8),(0xf00f3c000,8),(0xe40e79000,8),(0xb40b6d000,8),(0x74075d000,8),(0x740740740,8),(0x2db6d000,8),(0x3cf3c000,8),(0xa69029a40,8),(0xe79e40000,8),(0xf3cf00000,8),(0x555540540,8),(0x659640640,8),(0xc71c40c40,8),(0xe38e00e00,8),(0x75d740000,8),(0x659659000,8),(0xa69a69000,8),(0xb2cb2c000,8),(0xc71031c40,8),(0xe38e38000,8),(0x640640640,7),(0x540540540,7),(0x34034d000,7),(0x340340340,7),(0x640659000,7),(0xa40a69000,7),(0xb00b2c000,7),(0xe00e38000,7),(0x2cb2c000,7),(0x34d340,7)] (by decide) (aC p339 (aC p785 (aC p790 (aC p110 (aC p753 (aC p795 (aC p800 (aC p801 (aC p806 (aC p807 (aC p805 (aC p750 (aC p686 (aC p320 (aC p799 (aC p109 (aC p63 (aC p101 (aC p330 (aC p298 (aC p776 (aC p338 (aC p336 (aC p102 (aC p752 (aC p791 (aC p335 (aC p718 (aC p47 (aC p808 (aC p782 (aC p334 (aC p310 (aC p777 (aC p93 (aC p786 (aC p789 (aC p792 (aC p105 (aC p200 (aC p680 (aC p312 (aC p329 (aC p321 (aC p92 (aC p58 (aC p61 (aC p62 (aC p107 (aC p108 (aC p1 (aC p26 (aC p15 (aC p37 (aC p103 (aC p244 (aC p773 (aC p327 (aC p309 (aC p771 (aC p723 (aC p319 (aC p316 (aC p315 (aC p679 (aC p337 (aC p285 (aC p270 (aC p326 (aC p333 (aC p73 (aC p106 (aC p23 (aC p117 (aC p34 (aC p20 (aC p10 (aC p0 (aC p232 (aC p91 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p810 : Imp 0xf80fbe000 9 := pOne [(0xf00f3c000,8)] (by decide) (aC p1 aN) (by decide +kernel)
lemma p811 : Imp 0xf80f80f80 8 := pOne [(0xf00f00f00,7)] (by decide) (aC p94 aN) (by decide +kernel)
lemma p812 : Imp 0xf8003ef80 9 := pOne [(0xe8003ae80,8)] (by decide) (aC p540 aN) (by decide +kernel)
lemma p813 : Imp 0xfbef80 7 := pOne [(0xf3cf00,6)] (by decide) (aC p96 aN) (by decide +kernel)
lemma p814 : Imp 0xd80d80d80 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p815 : Imp 0xd80db6d80 8 := pOne [(0xd80d80d80,7)] (by decide) (aC p814 aN) (by decide +kernel)
lemma p816 : Imp 0xb00b00b00 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p817 : Imp 0xb80b80b80 5 := pOne [(0xb00b00b00,4)] (by decide) (aC p816 aN) (by decide +kernel)
lemma p818 : Imp 0xb8002eb80 6 := pOne [(0xa8002aa80,5)] (by decide) (aC p524 aN) (by decide +kernel)
lemma p819 : Imp 0xbaeb80 6 := pOne [(0xb2cb00,5)] (by decide) (aC p95 aN) (by decide +kernel)
lemma p820 : Imp 0x980980980 4 := pOne [] (by decide) aN (by decide +kernel)
lemma p821 : Imp 0x9809a6980 5 := pOne [(0x980980980,4)] (by decide) (aC p820 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p822 : Imp 0xb80baeb80 9 := pOne [(0xb80bae000,8),(0xb80b80b80,5),(0xb8002eb80,6),(0xbaeb80,6),(0xa80aaaa80,6),(0x9809a6980,5),(0x38038e380,6)] (by decide) (aC p184 (aC p817 (aC p818 (aC p819 (aC p536 (aC p821 (aC p636 aN))))))) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p823 : Imp 0xf80fbef80 12 := pOne [(0xf80fbe000,9),(0xf80f80f80,8),(0xf8003ef80,9),(0xfbef80,7),(0xf00f3cf00,10),(0xe80ebae80,10),(0xd80db6d80,8),(0xb80baeb80,9),(0x78079e780,9)] (by decide) (aC p810 (aC p811 (aC p812 (aC p813 (aC p101 (aC p544 (aC p815 (aC p822 (aC p669 aN))))))))) (by decide +kernel)
lemma p824 : Imp 0xbc0befbc0 12 := pOne [(0x3c03cf3c0,11)] (by decide) (aC p639 aN) (by decide +kernel)
lemma p825 : Imp 0xbefbc0 9 := pOne [(0xb6db40,8)] (by decide) (aC p92 aN) (by decide +kernel)
def q826 : List (ℕ × ℕ) := [(0xf40f7df40,12),(0xf80fbef80,12),(0x7c07df7c0,12),(0xbc0befbc0,12),(0xec0efbec0,12),(0x3c03cf3c0,11),(0x6c06db6c0,11),(0xe40e79e40,10),(0x74075d740,10),(0xf00f3cf00,10),(0xac0aebac0,10),(0xe80ebae80,10),(0xbc0bef000,9),(0xf8003ef80,9),(0xec003bec0,9),(0xec0efb000,9),(0x7c001f7c0,9),(0xf40f7d000,9),(0xf80fbe000,9),(0xf7df40,9),(0xefbec0,9),(0xbefbc0,9),(0x5c05d75c0,9),(0x7c07c07c0,9),(0x7c07df000,9),(0x7df7c0,9),(0x78079e780,9),(0xb80baeb80,9),(0xb40b6db40,9),(0x740740740,8),(0x6c06c06c0,8),(0x5c05c05c0,8),(0x3c03cf000,8),(0x3c03c03c0,8),(0x6c06db000,8),(0xe8003ae80,8),(0x78001e780,8),(0x6c001b6c0,8),(0xb6db40,8),(0xaebac0,8),(0x3cf3c0,8),(0x6db6c0,8),(0x75d740,8),(0xb40b6d000,8),(0xe40e79000,8),(0xe80eba000,8),(0xf00f3c000,8),(0x1c01c71c0,8),(0x2c02cb2c0,8),(0xb80bae000,8),(0x34034d340,8),(0x4c04d34c0,8),(0x540555540,8),(0x640659640,8),(0xac0aeb000,8),(0x68069a680,8),(0xa40a69a40,8),(0xe00e38e00,8),(0x74075d000,8),(0x2cb2c0,7),(0x68001a680,7),(0x34d340,7),(0x640659000,7),(0x34034d000,7),(0xe00e38000,7),(0x1c01c01c0,7),(0x340340340,7),(0x4c04c04c0,7),(0x540540540,7),(0x640640640,7),(0xb00b2c000,7),(0xa40a69000,7),(0xf80f80f80,8),(0xf4003df40,8),(0xd80db6d80,8),(0xe79e40,7),(0xf00f00f00,7),(0xd80d80d80,7),(0x70071c700,7),(0xf0003cf00,7)]
set_option maxHeartbeats 0 in
lemma c826_0 : chk q826 0xfc0ffffc0 13 0x1ffc003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c826_1 : chk q826 0xfc0ffffc0 13 0x3fe00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c826_2 : chk q826 0xfc0ffffc0 13 0x3fffc0003ffff00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c826_3 : chk q826 0xfc0ffffc0 13 0x300000003c0000003f0000003fc000003ff000003ffc00003fff0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p826 : Imp 0xfc0ffffc0 14 := pChk q826 [(0x1ffc003fffff000000000,FF,1),(0x3fe00000000000000000000,FF,1),(0x3fffc0003ffff00000000000000000000000000,FF,1),(0x300000003c0000003f0000003fc000003ff000003ffc00003fff0000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p110 (aC p823 (aC p663 (aC p824 (aC p501 (aC p639 (aC p500 (aC p63 (aC p109 (aC p101 (aC p539 (aC p544 (aC p193 (aC p812 (aC p546 (aC p422 (aC p653 (aC p47 (aC p810 (aC p93 (aC p552 (aC p825 (aC p671 (aC p641 (aC p665 (aC p664 (aC p669 (aC p822 (aC p102 (aC p103 (aC p474 (aC p644 (aC p163 (aC p632 (aC p403 (aC p540 (aC p652 (aC p451 (aC p92 (aC p535 (aC p635 (aC p496 (aC p105 (aC p15 (aC p26 (aC p375 (aC p1 (aC p638 (aC p499 (aC p184 (aC p108 (aC p498 (aC p107 (aC p62 (aC p174 (aC p497 (aC p61 (aC p58 (aC p37 (aC p495 (aC p450 (aC p91 (aC p34 (aC p23 (aC p0 (aC p637 (aC p117 (aC p484 (aC p106 (aC p73 (aC p10 (aC p20 (aC p811 (aC p90 (aC p815 (aC p57 (aC p94 (aC p814 (aC p100 (aC p89 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c826_0 (aC c826_1 (aC c826_2 (aC c826_3 aN))))
lemma p827 : Imp 0xdb6d80000 6 := pOne [(0xd34d00000,5)] (by decide) (aC p774 aN) (by decide +kernel)
lemma p828 : Imp 0xdb6000d80 7 := pOne [] (by decide) aN (by decide +kernel)
lemma p829 : Imp 0x26980980 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p830 : Imp 0x36d80d80 6 := pOne [(0x26980980,5)] (by decide) (aC p829 aN) (by decide +kernel)
lemma p831 : Imp 0x9a6980980 7 := pOne [] (by decide) aN (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p832 : Imp 0xdb6d80d80 10 := pOne [(0xdb6d80000,6),(0xdb6000d80,7),(0xd80d80d80,7),(0x36d80d80,6),(0xd34d00d00,7),(0xcb2c80c80,6),(0x9a6980980,7),(0x596580580,6)] (by decide) (aC p827 (aC p828 (aC p814 (aC p830 (aC p783 (aC p511 (aC p831 (aC p722 aN)))))))) (by decide +kernel)
lemma p833 : Imp 0xfbef80000 9 := pOne [(0xf3cf00000,8)] (by decide) (aC p771 aN) (by decide +kernel)
lemma p834 : Imp 0xbaeb80b80 8 := pOne [(0x9a6980980,7)] (by decide) (aC p831 aN) (by decide +kernel)
lemma p835 : Imp 0x3ef80f80 7 := pOne [(0x3ae80e80,6)] (by decide) (aC p509 aN) (by decide +kernel)
lemma p836 : Imp 0x28a00000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p837 : Imp 0x38e00000 4 := pOne [(0x28a00000,3)] (by decide) (aC p836 aN) (by decide +kernel)
lemma p838 : Imp 0x3cf00000 5 := pOne [(0x38e00000,4)] (by decide) (aC p837 aN) (by decide +kernel)
lemma p839 : Imp 0x3ef80000 6 := pOne [(0x3cf00000,5)] (by decide) (aC p838 aN) (by decide +kernel)
lemma p840 : Imp 0x2eb80b80 6 := pOne [(0x2aa80a80,5)] (by decide) (aC p508 aN) (by decide +kernel)
lemma p841 : Imp 0x600000600 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p842 : Imp 0x680000680 4 := pOne [(0x600000600,3)] (by decide) (aC p841 aN) (by decide +kernel)
lemma p843 : Imp 0x680680680 5 := pOne [(0x680000680,4)] (by decide) (aC p842 aN) (by decide +kernel)
lemma p844 : Imp 0x3ae80000 5 := pOne [(0x38e00000,4)] (by decide) (aC p837 aN) (by decide +kernel)
lemma p845 : Imp 0x24900000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p846 : Imp 0x34d00000 4 := pOne [(0x24900000,3)] (by decide) (aC p845 aN) (by decide +kernel)
lemma p847 : Imp 0x36d80000 5 := pOne [(0x34d00000,4)] (by decide) (aC p846 aN) (by decide +kernel)
lemma p848 : Imp 0xa28000000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p849 : Imp 0xe38000000 4 := pOne [(0xa28000000,3)] (by decide) (aC p848 aN) (by decide +kernel)
lemma p850 : Imp 0xeba000000 5 := pOne [(0xe38000000,4)] (by decide) (aC p849 aN) (by decide +kernel)
lemma p851 : Imp 0x2cb00000 4 := pOne [(0x28a00000,3)] (by decide) (aC p836 aN) (by decide +kernel)
lemma p852 : Imp 0x2eb80000 5 := pOne [(0x2cb00000,4)] (by decide) (aC p851 aN) (by decide +kernel)
lemma p853 : Imp 0x618000000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p854 : Imp 0x618600000 4 := pOne [(0x618000000,3)] (by decide) (aC p853 aN) (by decide +kernel)
lemma p855 : Imp 0x618600600 5 := pOne [(0x618600000,4)] (by decide) (aC p854 aN) (by decide +kernel)
lemma p856 : Imp 0x69a000000 4 := pOne [(0x618000000,3)] (by decide) (aC p853 aN) (by decide +kernel)
lemma p857 : Imp 0x69a680000 5 := pOne [(0x69a000000,4)] (by decide) (aC p856 aN) (by decide +kernel)
lemma p858 : Imp 0xaaa000000 4 := pOne [(0xa28000000,3)] (by decide) (aC p848 aN) (by decide +kernel)
lemma p859 : Imp 0xaaaa80000 5 := pOne [(0xaaa000000,4)] (by decide) (aC p858 aN) (by decide +kernel)
lemma p860 : Imp 0x480000480 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p861 : Imp 0x492000480 4 := pOne [(0x480000480,3)] (by decide) (aC p860 aN) (by decide +kernel)
lemma p862 : Imp 0x492480480 5 := pOne [(0x492000480,4)] (by decide) (aC p861 aN) (by decide +kernel)
lemma p863 : Imp 0x2aa80000 4 := pOne [(0x28a00000,3)] (by decide) (aC p836 aN) (by decide +kernel)
lemma p864 : Imp 0x26980000 4 := pOne [(0x24900000,3)] (by decide) (aC p845 aN) (by decide +kernel)
lemma p865 : Imp 0x480480480 4 := pOne [(0x480000480,3)] (by decide) (aC p860 aN) (by decide +kernel)
lemma p866 : Imp 0x600600600 4 := pOne [(0x600000600,3)] (by decide) (aC p841 aN) (by decide +kernel)
lemma p867 : Imp 0x618000600 4 := pOne [(0x618000000,3)] (by decide) (aC p853 aN) (by decide +kernel)
lemma p868 : Imp 0xa28a00000 4 := pOne [(0xa28000000,3)] (by decide) (aC p848 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p869 : Imp 0xfbef80f80 12 := pOne [(0xebae80e80,10),(0xdb6d80d80,10),(0xf3cf00f00,9),(0xfbef80000,9),(0x69a680680,8),(0xeba000e80,8),(0xe38e00e00,8),(0xf3cf00000,8),(0xebae80000,8),(0x69a000680,7),(0xe38e00000,7),(0xbaeb80b80,8),(0xf80f80f80,8),(0xd80d80d80,7),(0xf00f00f00,7),(0xdb6000d80,7),(0xbaeb80000,7),(0x9a6980980,7),(0xd34d00d00,7),(0xb2cb00000,6),(0xe38000e00,6),(0x3ef80f80,7),(0xdb6d80000,6),(0xaaaa80a80,6),(0xcb2c80c80,6),(0xe80e80e80,6),(0x3ef80000,6),(0x596580580,6),(0x2eb80b80,6),(0x3ae80e80,6),(0x36d80d80,6),(0x26980980,5),(0x3cf00000,5),(0x680680680,5),(0xc80c80c80,5),(0x2aa80a80,5),(0xe00e00e00,5),(0xd34d00000,5),(0x3ae80000,5),(0x36d80000,5),(0xeba000000,5),(0x2eb80000,5),(0x596000580,5),(0x618600600,5),(0xaaa000a80,5),(0x69a680000,5),(0xaaaa80000,5),(0x492480480,5),(0x38e00000,4),(0x34d00000,4),(0x2cb00000,4),(0xe38000000,4),(0x2aa80000,4),(0x26980000,4),(0x680000680,4),(0x480480480,4),(0x600600600,4),(0x69a000000,4),(0xaaa000000,4),(0x492000480,4),(0x618000600,4),(0x618600000,4),(0xa28a00000,4),(0x480000480,3),(0x600000600,3),(0x618000000,3),(0xa28000000,3),(0x28a00000,3),(0x24900000,3)] (by decide) (aC p514 (aC p832 (aC p777 (aC p833 (aC p477 (aC p502 (aC p315 (aC p771 (aC p385 (aC p439 (aC p308 (aC p834 (aC p811 (aC p814 (aC p94 (aC p828 (aC p263 (aC p831 (aC p783 (aC p262 (aC p324 (aC p835 (aC p827 (aC p513 (aC p511 (aC p507 (aC p839 (aC p722 (aC p840 (aC p509 (aC p830 (aC p829 (aC p838 (aC p843 (aC p510 (aC p508 (aC p68 (aC p774 (aC p844 (aC p847 (aC p850 (aC p852 (aC p721 (aC p855 (aC p512 (aC p857 (aC p859 (aC p862 (aC p837 (aC p846 (aC p851 (aC p849 (aC p863 (aC p864 (aC p842 (aC p865 (aC p866 (aC p856 (aC p858 (aC p861 (aC p867 (aC p854 (aC p868 (aC p860 (aC p841 (aC p853 (aC p848 (aC p836 (aC p845 aN))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p870 : Imp 0xdb6db6d80 11 := pOne [(0xdb6d80d80,10)] (by decide) (aC p832 aN) (by decide +kernel)
lemma p871 : Imp 0xfbe03ef80 11 := pOne [(0x79e01e780,10)] (by decide) (aC p743 aN) (by decide +kernel)
lemma p872 : Imp 0xfbefbe000 11 := pOne [(0xf3cf3c000,10)] (by decide) (aC p776 aN) (by decide +kernel)
lemma p873 : Imp 0x3efbe000 9 := pOne [(0x3cf3c000,8)] (by decide) (aC p773 aN) (by decide +kernel)
lemma p874 : Imp 0x2e02eb80 5 := pOne [(0x2c02cb00,4)] (by decide) (aC p778 aN) (by decide +kernel)
lemma p875 : Imp 0x2aaaaa80 6 := pOne [(0x2aa80a80,5)] (by decide) (aC p508 aN) (by decide +kernel)
lemma p876 : Imp 0x269a6980 6 := pOne [(0x26980980,5)] (by decide) (aC p829 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p877 : Imp 0x2ebaeb80 9 := pOne [(0x2ebae000,8),(0x2eb80b80,6),(0x2e02eb80,5),(0xbaeb80,6),(0x2aaaaa80,6),(0x269a6980,6),(0xe38e380,5)] (by decide) (aC p233 (aC p840 (aC p874 (aC p819 (aC p875 (aC p876 (aC p735 aN))))))) (by decide +kernel)
lemma p878 : Imp 0xdb6036d80 8 := pOne [(0xdb6000d80,7)] (by decide) (aC p828 aN) (by decide +kernel)
lemma p879 : Imp 0xbae02eb80 8 := pOne [(0x38e00e380,7)] (by decide) (aC p742 aN) (by decide +kernel)
lemma p880 : Imp 0xfbe03e000 8 := pOne [(0xf3c03c000,7)] (by decide) (aC p772 aN) (by decide +kernel)
lemma p881 : Imp 0x9a69a6980 8 := pOne [(0x9a6980980,7)] (by decide) (aC p831 aN) (by decide +kernel)
lemma p882 : Imp 0x38e38e380 8 := pOne [(0x38e00e380,7)] (by decide) (aC p742 aN) (by decide +kernel)
lemma p883 : Imp 0x79e79e000 8 := pOne [(0x79e01e000,7)] (by decide) (aC p692 aN) (by decide +kernel)
def q884 : List (ℕ × ℕ) := [(0xf3cf3cf00,12),(0xf80fbef80,12),(0xfbef80f80,12),(0xebaebae80,11),(0xdb6db6d80,11),(0xfbe03ef80,11),(0x79e79e780,11),(0xfbefbe000,11),(0x79e01e780,10),(0xf00f3cf00,10),(0xe80ebae80,10),(0xdb6d80d80,10),(0xebae80e80,10),(0xf3cf3c000,10),(0xbaebae000,9),(0xe38e38e00,9),(0xeba03ae80,9),(0xf3c03cf00,9),(0x3efbe000,9),(0x69a69a680,9),(0xb80baeb80,9),(0xfbef80000,9),(0x78079e780,9),(0xf80fbe000,9),(0x2ebaeb80,9),(0xf3cf00f00,9),(0xebaeba000,9),(0xf8003ef80,9),(0xf00f3c000,8),(0x68069a680,8),(0xe80eba000,8),(0xe00e38e00,8),(0xb80bae000,8),(0x3cf3c000,8),(0x2ebae000,8),(0xe8003ae80,8),(0xeba000e80,8),(0x78001e780,8),(0x69a01a680,8),(0xe38e00e00,8),(0x69a680680,8),(0xf3cf00000,8),(0xebae80000,8),(0xb2cb2c000,8),(0xe38e38000,8),(0x69a000680,7),(0xe00e38000,7),(0xb00b2c000,7),(0xe38e00000,7),(0x2cb2c000,7),(0x68001a680,7),(0xd80db6d80,8),(0xdb6036d80,8),(0xd34d34d00,8),(0xbaeb80b80,8),(0xbae02eb80,8),(0xf80f80f80,8),(0xfbe03e000,8),(0x9a69a6980,8),(0x71c71c700,8),(0x38e38e380,8),(0x79e79e000,8),(0xf00f00f00,7),(0xd80d80d80,7),(0x9a6980980,7),(0xf0003cf00,7),(0xd34d00d00,7),(0x71c01c700,7),(0x38e00e380,7),(0xf3c03c000,7),(0xbae02e000,7),(0x79e01e000,7),(0xe38038e00,7),(0xdb6000d80,7),(0xbaeb80000,7),(0x70071c700,7),(0x71c71c000,7),(0xe38000e00,6),(0xe00038e00,6),(0x71c01c000,6)]
set_option maxHeartbeats 0 in
lemma c884_0 : chk q884 0xfbefbef80 13 0x7ffc003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c884_1 : chk q884 0xfbefbef80 13 0x1fff0003f800000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c884_2 : chk q884 0xfbefbef80 13 0x3f00003fffc0003e00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c884_3 : chk q884 0xfbefbef80 13 0x40000003f0000003fc000003ff000003ffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c884_4 : chk q884 0xfbefbef80 13 0x30000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p884 : Imp 0xfbefbef80 14 := pChk q884 [(0x7ffc003fffff000000000,FF,1),(0x1fff0003f800000000000000000000,FF,1),(0x3f00003fffc0003e00000000000000000000000000000,FF,1),(0x40000003f0000003fc000003ff000003ffc00003fc00000000000000000000000000000000000000000000,FF,1),(0x30000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p785 (aC p823 (aC p869 (aC p532 (aC p870 (aC p871 (aC p744 (aC p872 (aC p743 (aC p101 (aC p544 (aC p832 (aC p514 (aC p776 (aC p261 (aC p334 (aC p547 (aC p782 (aC p873 (aC p551 (aC p822 (aC p833 (aC p669 (aC p810 (aC p877 (aC p777 (aC p434 (aC p812 (aC p1 (aC p497 (aC p375 (aC p58 (aC p184 (aC p773 (aC p233 (aC p540 (aC p502 (aC p652 (aC p454 (aC p315 (aC p477 (aC p771 (aC p385 (aC p270 (aC p333 (aC p439 (aC p0 (aC p10 (aC p308 (aC p232 (aC p450 (aC p815 (aC p878 (aC p784 (aC p834 (aC p879 (aC p811 (aC p880 (aC p881 (aC p751 (aC p882 (aC p883 (aC p94 (aC p814 (aC p831 (aC p89 (aC p783 (aC p740 (aC p742 (aC p772 (aC p206 (aC p692 (aC p325 (aC p828 (aC p263 (aC p100 (aC p683 (aC p324 (aC p54 (aC p682 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c884_0 (aC c884_1 (aC c884_2 (aC c884_3 (aC c884_4 aN)))))
lemma p885 : Imp 0xfff03ffc0 13 := pOne [(0xf7d03df40,12)] (by decide) (aC p790 aN) (by decide +kernel)
lemma p886 : Imp 0xffffff000 13 := pOne [(0xf7df7d000,12)] (by decide) (aC p795 aN) (by decide +kernel)
lemma p887 : Imp 0x2fbc0bc0 8 := pOne [(0x2bac0ac0,7)] (by decide) (aC p624 aN) (by decide +kernel)
lemma p888 : Imp 0x2f02fbc0 8 := pOne [(0x2d02db40,7)] (by decide) (aC p787 aN) (by decide +kernel)
lemma p889 : Imp 0x279c09c0 7 := pOne [(0x238c08c0,6)] (by decide) (aC p504 aN) (by decide +kernel)
lemma p890 : Imp 0x279e79c0 8 := pOne [(0x279c09c0,7)] (by decide) (aC p889 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p891 : Imp 0x2fbefbc0 12 := pOne [(0x2fbef000,9),(0x2fbc0bc0,8),(0x2f02fbc0,8),(0xbefbc0,9),(0x2ebaeb80,9),(0x2db6db40,10),(0x2baebac0,9),(0x279e79c0,8),(0xf3cf3c0,10)] (by decide) (aC p234 (aC p887 (aC p888 (aC p825 (aC p877 (aC p805 (aC p549 (aC p890 (aC p737 aN))))))))) (by decide +kernel)
lemma p892 : Imp 0x3fffffc0 13 := pOne [(0x2fbefbc0,12)] (by decide) (aC p891 aN) (by decide +kernel)
lemma p893 : Imp 0xa69000a40 6 := pOne [] (by decide) aN (by decide +kernel)
lemma p894 : Imp 0xbc002fbc0 7 := pOne [(0xb8002eb80,6)] (by decide) (aC p818 aN) (by decide +kernel)
lemma p895 : Imp 0xa00028000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p896 : Imp 0xb0002c000 4 := pOne [(0xa00028000,3)] (by decide) (aC p895 aN) (by decide +kernel)
lemma p897 : Imp 0xb8002e000 5 := pOne [(0xb0002c000,4)] (by decide) (aC p896 aN) (by decide +kernel)
lemma p898 : Imp 0xbc002f000 6 := pOne [(0xb8002e000,5)] (by decide) (aC p897 aN) (by decide +kernel)
lemma p899 : Imp 0xb4002d000 5 := pOne [(0xb0002c000,4)] (by decide) (aC p896 aN) (by decide +kernel)
lemma p900 : Imp 0x861000000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p901 : Imp 0x861021000 4 := pOne [(0x861000000,3)] (by decide) (aC p900 aN) (by decide +kernel)
lemma p902 : Imp 0x861021840 5 := pOne [(0x861021000,4)] (by decide) (aC p901 aN) (by decide +kernel)
lemma p903 : Imp 0xa8002a000 4 := pOne [(0xa00028000,3)] (by decide) (aC p895 aN) (by decide +kernel)
lemma p904 : Imp 0xac002b000 5 := pOne [(0xa8002a000,4)] (by decide) (aC p903 aN) (by decide +kernel)
lemma p905 : Imp 0x30000c000 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p906 : Imp 0x38000e000 4 := pOne [(0x30000c000,3)] (by decide) (aC p905 aN) (by decide +kernel)
lemma p907 : Imp 0x3c000f000 5 := pOne [(0x38000e000,4)] (by decide) (aC p906 aN) (by decide +kernel)
lemma p908 : Imp 0x21000840 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p909 : Imp 0x230008c0 4 := pOne [(0x21000840,3)] (by decide) (aC p908 aN) (by decide +kernel)
lemma p910 : Imp 0x230238c0 5 := pOne [(0x230008c0,4)] (by decide) (aC p909 aN) (by decide +kernel)
lemma p911 : Imp 0xaeb000000 5 := pOne [(0xaaa000000,4)] (by decide) (aC p858 aN) (by decide +kernel)
lemma p912 : Imp 0x30000c0 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p913 : Imp 0xc30000c0 4 := pOne [(0x30000c0,3)] (by decide) (aC p912 aN) (by decide +kernel)
lemma p914 : Imp 0xc30030c0 5 := pOne [(0xc30000c0,4)] (by decide) (aC p913 aN) (by decide +kernel)
lemma p915 : Imp 0xaaa02a000 5 := pOne [(0xaaa000000,4)] (by decide) (aC p858 aN) (by decide +kernel)
lemma p916 : Imp 0x8e3000000 4 := pOne [(0x861000000,3)] (by decide) (aC p900 aN) (by decide +kernel)
lemma p917 : Imp 0x8e3023000 5 := pOne [(0x8e3000000,4)] (by decide) (aC p916 aN) (by decide +kernel)
lemma p918 : Imp 0x21021840 4 := pOne [(0x21000840,3)] (by decide) (aC p908 aN) (by decide +kernel)
lemma p919 : Imp 0x30030c0 4 := pOne [(0x30000c0,3)] (by decide) (aC p912 aN) (by decide +kernel)
lemma p920 : Imp 0x34000d000 4 := pOne [(0x30000c000,3)] (by decide) (aC p905 aN) (by decide +kernel)
lemma p921 : Imp 0xa40029000 4 := pOne [(0xa00028000,3)] (by decide) (aC p895 aN) (by decide +kernel)
lemma p922 : Imp 0xa69000000 4 := pOne [(0xa28000000,3)] (by decide) (aC p848 aN) (by decide +kernel)
lemma p923 : Imp 0x861000840 4 := pOne [(0x861000000,3)] (by decide) (aC p900 aN) (by decide +kernel)
lemma p924 : Imp 0xa28028000 4 := pOne [(0xa28000000,3)] (by decide) (aC p848 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p925 : Imp 0xbef02fbc0 12 := pOne [(0xaeb02bac0,10),(0x3cf00f3c0,10),(0xb6d02db40,9),(0xbef02f000,9),(0xaeb000ac0,8),(0xa69029a40,8),(0x8e30238c0,8),(0xaeb02b000,8),(0xb6d02d000,8),(0xa69029000,7),(0x8e30008c0,7),(0xbae02eb80,8),(0x2f02fbc0,8),(0xf00f3c0,7),(0x3cf0003c0,7),(0xbae02e000,7),(0x34d00d340,7),(0x38e00e380,7),(0x2d02db40,7),(0xa69000a40,6),(0xb2c02c000,6),(0xbc002fbc0,7),(0xbc002f000,6),(0x2b02bac0,6),(0xb8002eb80,6),(0xac002bac0,6),(0x2cb00b2c0,6),(0x1c70071c0,6),(0x3c000f3c0,6),(0x3cf00f000,6),(0xaaa02aa80,6),(0x29029a40,5),(0x38000e380,5),(0xb8002e000,5),(0xb4002d000,5),(0xa8002aa80,5),(0x861021840,5),(0xac002b000,5),(0x3c000f000,5),(0x230238c0,5),(0xaeb000000,5),(0x1c70001c0,5),(0xc30030c0,5),(0xb00b2c0,5),(0xaaa000a80,5),(0xaaa02a000,5),(0x34d00d000,5),(0x8e3023000,5),(0x230008c0,4),(0x21021840,4),(0xaaa000000,4),(0x30030c0,4),(0x34000d000,4),(0x38000e000,4),(0xa40029000,4),(0xa8002a000,4),(0xb0002c000,4),(0x8e3000000,4),(0xa69000000,4),(0xc30000c0,4),(0x861000840,4),(0x861021000,4),(0xa28028000,4),(0xa00028000,3),(0x30000c000,3),(0x861000000,3),(0xa28000000,3),(0x21000840,3),(0x30000c0,3)] (by decide) (aC p529 (aC p762 (aC p789 (aC p201 (aC p519 (aC p327 (aC p528 (aC p215 (aC p200 (aC p199 (aC p516 (aC p879 (aC p888 (aC p733 (aC p726 (aC p206 (aC p749 (aC p742 (aC p787 (aC p893 (aC p205 (aC p894 (aC p898 (aC p526 (aC p818 (aC p525 (aC p456 (aC p761 (aC p634 (aC p225 (aC p527 (aC p322 (aC p633 (aC p897 (aC p899 (aC p524 (aC p902 (aC p904 (aC p907 (aC p910 (aC p911 (aC p760 (aC p914 (aC p452 (aC p512 (aC p915 (aC p224 (aC p917 (aC p909 (aC p918 (aC p858 (aC p919 (aC p920 (aC p906 (aC p921 (aC p903 (aC p896 (aC p916 (aC p922 (aC p913 (aC p923 (aC p901 (aC p924 (aC p895 (aC p905 (aC p900 (aC p848 (aC p908 (aC p912 aN))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p926 : Imp 0xbefbefbc0 13 := pOne [(0xbef02fbc0,12)] (by decide) (aC p925 aN) (by decide +kernel)
lemma p927 : Imp 0xffffc0fc0 13 := pOne [(0xfbef80f80,12)] (by decide) (aC p869 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p928 : Imp 0x9e79c09c0 10 := pOne [(0x9e79c0000,6),(0x279c09c0,7),(0x9a6980980,7),(0x965940940,6),(0x8e38c08c0,8),(0x1c71c01c0,8)] (by decide) (aC p291 (aC p889 (aC p831 (aC p798 (aC p517 (aC p724 aN)))))) (by decide +kernel)
lemma p929 : Imp 0x9e79e79c0 11 := pOne [(0x9e79c09c0,10)] (by decide) (aC p928 aN) (by decide +kernel)
lemma p930 : Imp 0xdf7dc0dc0 11 := pOne [(0xdb6d80d80,10)] (by decide) (aC p832 aN) (by decide +kernel)
lemma p931 : Imp 0xbefbc0bc0 11 := pOne [(0x9e79c09c0,10)] (by decide) (aC p928 aN) (by decide +kernel)
def q932 : List (ℕ × ℕ) := [(0xf7df7df40,14),(0x7df7df7c0,14),(0xfc0ffffc0,14),(0xfbefbef80,14),(0xefbefbec0,14),(0xfff03ffc0,13),(0xffffff000,13),(0x3fffffc0,13),(0xbefbefbc0,13),(0xffffc0fc0,13),(0x7c07df7c0,12),(0xf7df7d000,12),(0xbc0befbc0,12),(0xec0efbec0,12),(0xbef02fbc0,12),(0xf40f7df40,12),(0x3cf3cf3c0,12),(0xf80fbef80,12),(0xfbef80f80,12),(0xefbec0ec0,12),(0x7df7c07c0,12),(0x2fbefbc0,12),(0x7df01f7c0,12),(0xf7d03df40,12),(0xefb03bec0,12),(0x75d75d740,12),(0xf3cf3cf00,12),(0xe79e79e40,12),(0x6db6db6c0,12),(0x3c03cf3c0,11),(0x6c06db6c0,11),(0x6db01b6c0,11),(0xf7df40f40,11),(0xcf3cf3cc0,11),(0x79e79e780,11),(0x9e79e79c0,11),(0xdb6db6d80,11),(0xdf7dc0dc0,11),(0xaebaebac0,11),(0xb6db6db40,11),(0x3df7df40,11),(0xd75d75d40,11),(0x7df7df000,11),(0x1f7df7c0,11),(0xbefbef000,11),(0xfbe03ef80,11),(0xebaebae80,11),(0xbefbc0bc0,11),(0xfbefbe000,11),(0x5d75d75c0,11),(0x5d75c05c0,10),(0x6db6c06c0,10),(0x9e79c09c0,10),(0x3cf3c03c0,10),(0x75d01d740,10),(0x3cf00f3c0,10),(0x74075d740,10),(0x79e01e780,10),(0xf3cf3c0,10),(0x2db6db40,10),(0xaeb02bac0,10),(0xe79039e40,10),(0xdb6d80d80,10),(0xe80ebae80,10),(0xf00f3cf00,10),(0x75d75d000,10),(0xb6db6d000,10),(0xebae80e80,10),(0xe79e40e40,10),(0xe40e79e40,10),(0xd75d40d40,10),(0xcf3cc0cc0,10),(0xf3cf3c000,10),(0xac0aebac0,10),(0xb40b6db40,9),(0x5c05d75c0,9),(0xb80baeb80,9),(0xbc0bef000,9),(0x2ebaeb80,9),(0x78079e780,9)]
set_option maxHeartbeats 0 in
lemma c932_0 : chk q932 0xfffffffc0 15 0x4003fffff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_1 : chk q932 0xfffffffc0 15 0x800000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_2 : chk q932 0xfffffffc0 15 0x3f000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_3 : chk q932 0xfffffffc0 15 0x1c0000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_4 : chk q932 0xfffffffc0 15 0x200000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_5 : chk q932 0xfffffffc0 15 0x400000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_6 : chk q932 0xfffffffc0 15 0x800000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_7 : chk q932 0xfffffffc0 15 0x1000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_8 : chk q932 0xfffffffc0 15 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_9 : chk q932 0xfffffffc0 15 0x10003c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_10 : chk q932 0xfffffffc0 15 0x1e00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_11 : chk q932 0xfffffffc0 15 0x1fe000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_12 : chk q932 0xfffffffc0 15 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_13 : chk q932 0xfffffffc0 15 0x7c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_14 : chk q932 0xfffffffc0 15 0x1ff800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_15 : chk q932 0xfffffffc0 15 0x3fff0000200000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_16 : chk q932 0xfffffffc0 15 0x1c000003ff000003ffc000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c932_17 : chk q932 0xfffffffc0 15 0x300000003c0000003f0000003e000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p932 : Imp 0xfffffffc0 16 := pChk q932 [(0x4003fffff000000000,FF,1),(0x800000000000000000,FF,1),(0x3f000000000000000000,FF,1),(0x1c0000000000000000000,FF,1),(0x200000000000000000000,FF,1),(0x400000000000000000000,FF,1),(0x800000000000000000000,FF,1),(0x1000000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x10003c000000000000000000000,FF,1),(0x1e00000000000000000000000000,FF,1),(0x1fe000000000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x7c0003c00000000000000000000000000000,FF,1),(0x1ff800000000000000000000000000000000000,FF,1),(0x3fff0000200000000000000000000000000000000000000,FF,1),(0x1c000003ff000003ffc000000000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f0000003e000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p809 (aC p756 (aC p826 (aC p884 (aC p556 (aC p885 (aC p886 (aC p892 (aC p926 (aC p927 (aC p663 (aC p795 (aC p824 (aC p501 (aC p925 (aC p110 (aC p755 (aC p823 (aC p869 (aC p521 (aC p731 (aC p891 (aC p732 (aC p790 (aC p523 (aC p753 (aC p785 (aC p339 (aC p522 (aC p639 (aC p500 (aC p457 (aC p807 (aC p531 (aC p744 (aC p929 (aC p870 (aC p930 (aC p530 (aC p801 (aC p806 (aC p800 (aC p687 (aC p738 (aC p299 (aC p871 (aC p532 (aC p931 (aC p872 (aC p754 (aC p725 (aC p480 (aC p928 (aC p730 (aC p750 (aC p762 (aC p109 (aC p743 (aC p737 (aC p805 (aC p529 (aC p330 (aC p832 (aC p544 (aC p101 (aC p686 (aC p298 (aC p514 (aC p320 (aC p63 (aC p799 (aC p518 (aC p776 (aC p539 (aC p102 (aC p671 (aC p822 (aC p193 (aC p877 (aC p669 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c932_0 (aC c932_1 (aC c932_2 (aC c932_3 (aC c932_4 (aC c932_5 (aC c932_6 (aC c932_7 (aC c932_8 (aC c932_9 (aC c932_10 (aC c932_11 (aC c932_12 (aC c932_13 (aC c932_14 (aC c932_15 (aC c932_16 (aC c932_17 aN))))))))))))))))))
lemma p933 : Imp 0xc80cb2cb2 9 := pOne [(0xc80cb2032,8)] (by decide) (aC p380 aN) (by decide +kernel)
def q934 : List (ℕ × ℕ) := [(0xe40e79e79,12),(0xec0efb03b,12),(0xec0ec0efb,12),(0xec0efbec0,12),(0xe80ebaeba,12),(0x6c06db6db,12),(0xec003befb,12),(0xac0aebaeb,12),(0xe80eba03a,11),(0x6c06db6c0,11),(0x6c06db01b,11),(0xcc0cf3cf3,11),(0xefbefb,11),(0x6c001b6db,10),(0xac002baeb,10),(0xe40e79039,10),(0xac0aeb02b,10),(0xaebaeb,10),(0xe80e80eba,10),(0xe40e40e79,10),(0xcc0cc0cf3,10),(0x6c06c06db,10),(0xe40039e79,10),(0xe8003aeba,10),(0xe80ebae80,10),(0xe40e79e40,10),(0xac0aebac0,10),(0xec003b03b,9),(0x4c04d34d3,9),(0x2c02cb2cb,9),(0xec0000efb,9),(0xec0ec003b,9),(0x68069a69a,9),(0xec003bec0,9),(0xac0ac0aeb,9),(0xe79e79,9),(0xec0efb000,9),(0x6db6db,9),(0x640659659,9),(0xefbec0,9),(0xa40a69a69,9),(0xc40c71c71,9),(0xc80cb2cb2,9),(0x3befb,9),(0xefb03b,9),(0xcc0cf3033,9),(0xcc0033cf3,9),(0xe00e38e38,9),(0xe8003a03a,8),(0xe80e8003a,8),(0x6c001b6c0,8),(0xe8003ae80,8),(0x4c00134d3,8),(0x640019659,8),(0x68001a69a,8),(0xe79039,8),(0x2baeb,8),(0xaeb02b,8),(0x6db01b,8),(0xeba03a,8),(0x6db6c0,8),(0xaebac0,8),(0x39e79,8),(0x2cb2cb,8),(0xa69a69,8),(0xe40039039,8),(0x6c00006db,8),(0xac0000aeb,8),(0xcc0000cf3,8),(0xe40000e79,8),(0xe80000eba,8),(0x6c001b01b,8),(0xac002b02b,8),(0xa80aaa02a,8),(0x6c06db000,8),(0xac0aeb000,8),(0xe40e79000,8),(0xe80eba000,8),(0x2c02cb00b,8),(0x4c04d3013,8)]
set_option maxHeartbeats 0 in
lemma c934_0 : chk q934 0xec0efbefb 14 0x7000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_1 : chk q934 0xec0efbefb 14 0x8000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_2 : chk q934 0xec0efbefb 14 0x10000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_3 : chk q934 0xec0efbefb 14 0x20000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_4 : chk q934 0xec0efbefb 14 0x7c0000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_5 : chk q934 0xec0efbefb 14 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_6 : chk q934 0xec0efbefb 14 0x1000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_7 : chk q934 0xec0efbefb 14 0x2000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_8 : chk q934 0xec0efbefb 14 0x4003fc000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_9 : chk q934 0xec0efbefb 14 0x800000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_10 : chk q934 0xec0efbefb 14 0x1ff000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_11 : chk q934 0xec0efbefb 14 0x200000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_12 : chk q934 0xec0efbefb 14 0x1c00000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_13 : chk q934 0xec0efbefb 14 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_14 : chk q934 0xec0efbefb 14 0x10003c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_15 : chk q934 0xec0efbefb 14 0x1fe00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_16 : chk q934 0xec0efbefb 14 0x1e0000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_17 : chk q934 0xec0efbefb 14 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_18 : chk q934 0xec0efbefb 14 0x7c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_19 : chk q934 0xec0efbefb 14 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_20 : chk q934 0xec0efbefb 14 0x1c00003fff00003ff000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_21 : chk q934 0xec0efbefb 14 0x1ff000003fe0000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c934_22 : chk q934 0xec0efbefb 14 0x300000003c0000003f0000003fc00000200000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p934 : Imp 0xec0efbefb 15 := pChk q934 [(0x7000000000,FF,1),(0x8000000000,FF,1),(0x10000000000,FF,1),(0x20000000000,FF,1),(0x7c0000000000,FF,1),(0x800000000000,FF,1),(0x1000000000000,FF,1),(0x2000000000000,FF,1),(0x4003fc000000000000,FF,1),(0x800000000000000000,FF,1),(0x1ff000000000000000000,FF,1),(0x200000000000000000000,FF,1),(0x1c00000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x10003c000000000000000000000,FF,1),(0x1fe00000000000000000000000000,FF,1),(0x1e0000000000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x7c0003c00000000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0x1c00003fff00003ff000000000000000000000000000000000000,FF,1),(0x1ff000003fe0000000000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f0000003fc00000200000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p88 (aC p384 (aC p574 (aC p501 (aC p592 (aC p597 (aC p586 (aC p596 (aC p383 (aC p500 (aC p407 (aC p593 (aC p591 (aC p464 (aC p585 (aC p36 (aC p183 (aC p590 (aC p566 (aC p75 (aC p571 (aC p487 (aC p82 (aC p580 (aC p544 (aC p63 (aC p539 (aC p437 (aC p670 (aC p595 (aC p559 (aC p432 (aC p672 (aC p546 (aC p573 (aC p83 (aC p422 (aC p673 (aC p87 (aC p552 (aC p86 (aC p85 (aC p933 (aC p575 (aC p425 (aC p426 (aC p581 (aC p84 (aC p378 (aC p377 (aC p451 (aC p540 (aC p462 (aC p81 (aC p460 (aC p32 (aC p582 (aC p180 (aC p405 (aC p379 (aC p496 (aC p535 (aC p77 (aC p589 (aC p150 (aC p30 (aC p442 (aC p572 (aC p567 (aC p65 (aC p558 (aC p404 (aC p178 (aC p181 (aC p403 (aC p174 (aC p26 (aC p375 (aC p171 (aC p406 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c934_0 (aC c934_1 (aC c934_2 (aC c934_3 (aC c934_4 (aC c934_5 (aC c934_6 (aC c934_7 (aC c934_8 (aC c934_9 (aC c934_10 (aC c934_11 (aC c934_12 (aC c934_13 (aC c934_14 (aC c934_15 (aC c934_16 (aC c934_17 (aC c934_18 (aC c934_19 (aC c934_20 (aC c934_21 (aC c934_22 aN)))))))))))))))))))))))
lemma p935 : Imp 0xfbefbefbe 15 := pOne [(0xfbefbef80,14)] (by decide) (aC p884 aN) (by decide +kernel)
lemma p936 : Imp 0xfff03ffff 15 := pOne [(0xefb03befb,14)] (by decide) (aC p473 aN) (by decide +kernel)
lemma p937 : Imp 0xd80d80036 8 := pOne [(0xc80c80032,7)] (by decide) (aC p376 aN) (by decide +kernel)
lemma p938 : Imp 0xd80d80db6 9 := pOne [(0xd80d80036,8)] (by decide) (aC p937 aN) (by decide +kernel)
lemma p939 : Imp 0xf80f8003e 9 := pOne [(0xe80e8003a,8)] (by decide) (aC p377 aN) (by decide +kernel)
lemma p940 : Imp 0xb80b80bae 8 := pOne [(0xb00b00b2c,7)] (by decide) (aC p157 aN) (by decide +kernel)
lemma p941 : Imp 0xf80fbe 7 := pOne [(0xf00f3c,6)] (by decide) (aC p156 aN) (by decide +kernel)
lemma p942 : Imp 0xb80bae 6 := pOne [(0xb00b2c,5)] (by decide) (aC p155 aN) (by decide +kernel)
lemma p943 : Imp 0x900024 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p944 : Imp 0xd00034 4 := pOne [(0x900024,3)] (by decide) (aC p943 aN) (by decide +kernel)
lemma p945 : Imp 0xf0003c 5 := pOne [(0xd00034,4)] (by decide) (aC p944 aN) (by decide +kernel)
lemma p946 : Imp 0xf8003e 6 := pOne [(0xf0003c,5)] (by decide) (aC p945 aN) (by decide +kernel)
lemma p947 : Imp 0x880000022 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p948 : Imp 0xc80000032 4 := pOne [(0x880000022,3)] (by decide) (aC p947 aN) (by decide +kernel)
lemma p949 : Imp 0xe8000003a 5 := pOne [(0xc80000032,4)] (by decide) (aC p948 aN) (by decide +kernel)
lemma p950 : Imp 0x880022 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p951 : Imp 0xc80032 4 := pOne [(0x880022,3)] (by decide) (aC p950 aN) (by decide +kernel)
lemma p952 : Imp 0xe8003a 5 := pOne [(0xc80032,4)] (by decide) (aC p951 aN) (by decide +kernel)
lemma p953 : Imp 0xd80036 5 := pOne [(0xd00034,4)] (by decide) (aC p944 aN) (by decide +kernel)
lemma p954 : Imp 0x480480492 5 := pOne [(0x480480480,4)] (by decide) (aC p865 aN) (by decide +kernel)
lemma p955 : Imp 0x600600618 5 := pOne [(0x600600600,4)] (by decide) (aC p866 aN) (by decide +kernel)
lemma p956 : Imp 0xb0002c 4 := pOne [(0x900024,3)] (by decide) (aC p943 aN) (by decide +kernel)
lemma p957 : Imp 0xb8002e 5 := pOne [(0xb0002c,4)] (by decide) (aC p956 aN) (by decide +kernel)
lemma p958 : Imp 0x480000012 3 := pOne [] (by decide) aN (by decide +kernel)
lemma p959 : Imp 0x68000001a 4 := pOne [(0x480000012,3)] (by decide) (aC p958 aN) (by decide +kernel)
lemma p960 : Imp 0x68068001a 5 := pOne [(0x68000001a,4)] (by decide) (aC p959 aN) (by decide +kernel)
lemma p961 : Imp 0xa8000002a 4 := pOne [(0x880000022,3)] (by decide) (aC p947 aN) (by decide +kernel)
lemma p962 : Imp 0xa80a8002a 5 := pOne [(0xa8000002a,4)] (by decide) (aC p961 aN) (by decide +kernel)
lemma p963 : Imp 0x980026 4 := pOne [(0x900024,3)] (by decide) (aC p943 aN) (by decide +kernel)
lemma p964 : Imp 0xa8002a 4 := pOne [(0x880022,3)] (by decide) (aC p950 aN) (by decide +kernel)
lemma p965 : Imp 0x480000492 4 := pOne [(0x480000480,3)] (by decide) (aC p860 aN) (by decide +kernel)
lemma p966 : Imp 0x600000618 4 := pOne [(0x600000600,3)] (by decide) (aC p841 aN) (by decide +kernel)
lemma p967 : Imp 0x480480012 4 := pOne [(0x480000012,3)] (by decide) (aC p958 aN) (by decide +kernel)
lemma p968 : Imp 0x880880022 4 := pOne [(0x880000022,3)] (by decide) (aC p947 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p969 : Imp 0xf80f80fbe 12 := pOne [(0xe80e80eba,10),(0xf00f00f3c,10),(0xd80d80db6,9),(0xf80f8003e,9),(0xe80000eba,8),(0xc80c80cb2,8),(0x68068069a,8),(0xd80d80036,8),(0xe80e8003a,8),(0x68000069a,7),(0xc80c80032,7),(0xb80b80bae,8),(0xf80f80f80,8),(0xf00000f3c,7),(0xb80b8002e,7),(0xd80d80d80,7),(0xf00f00f00,7),(0xd00d00d34,7),(0xb00b00b2c,7),(0xc80000cb2,6),(0x980980026,6),(0xf80fbe,7),(0xe80eba,6),(0xf00f3c,6),(0xb80bae,6),(0xf8003e,6),(0xe00e00e38,6),(0xa80a80aaa,6),(0x70070071c,6),(0xf00f0003c,6),(0xe80e80e80,6),(0x70000071c,5),(0xa80aaa,5),(0xb00b2c,5),(0xf0003c,5),(0xe8000003a,5),(0xe8003a,5),(0xd80036,5),(0xe00e00e00,5),(0x680680680,5),(0xc80c80c80,5),(0xa80000aaa,5),(0x480480492,5),(0x600600618,5),(0xb8002e,5),(0x68068001a,5),(0xd00d00034,5),(0xa80a8002a,5),(0x680000680,4),(0x980026,4),(0xd00034,4),(0xc80032,4),(0xa8002a,4),(0xb0002c,4),(0x68000001a,4),(0xa8000002a,4),(0xc80000032,4),(0x480000492,4),(0x600000618,4),(0x480480012,4),(0x880880022,4),(0x480480480,4),(0x600600600,4),(0x480000012,3),(0x880000022,3),(0x480000480,3),(0x600000600,3),(0x900024,3),(0x880022,3)] (by decide) (aC p566 (aC p158 (aC p938 (aC p939 (aC p558 (aC p563 (aC p483 (aC p937 (aC p377 (aC p441 (aC p376 (aC p940 (aC p811 (aC p133 (aC p186 (aC p814 (aC p94 (aC p144 (aC p157 (aC p578 (aC p185 (aC p941 (aC p562 (aC p156 (aC p942 (aC p946 (aC p69 (aC p565 (aC p115 (aC p3 (aC p507 (aC p114 (aC p561 (aC p155 (aC p945 (aC p949 (aC p952 (aC p953 (aC p68 (aC p843 (aC p510 (aC p564 (aC p954 (aC p955 (aC p957 (aC p960 (aC p2 (aC p962 (aC p842 (aC p963 (aC p944 (aC p951 (aC p964 (aC p956 (aC p959 (aC p961 (aC p948 (aC p965 (aC p966 (aC p967 (aC p968 (aC p865 (aC p866 (aC p958 (aC p947 (aC p860 (aC p841 (aC p943 (aC p950 aN))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p970 : Imp 0xf80fbe03e 12 := pOne [(0xf00f3c03c,11)] (by decide) (aC p14 aN) (by decide +kernel)
lemma p971 : Imp 0xf8003efbe 11 := pOne [(0xf0003cf3c,10)] (by decide) (aC p138 aN) (by decide +kernel)
lemma p972 : Imp 0xf8003e03e 9 := pOne [(0xf0003c03c,8)] (by decide) (aC p5 aN) (by decide +kernel)
lemma p973 : Imp 0xd80db6036 9 := pOne [(0xd80d80036,8)] (by decide) (aC p937 aN) (by decide +kernel)
lemma p974 : Imp 0xfbe03e 9 := pOne [(0xf3c03c,8)] (by decide) (aC p7 aN) (by decide +kernel)
lemma p975 : Imp 0xd00d34d34 8 := pOne [(0xd00d00d34,7)] (by decide) (aC p144 aN) (by decide +kernel)
def q976 : List (ℕ × ℕ) := [(0xe80ebaeba,12),(0xf00f3cf3c,12),(0xf80f80fbe,12),(0xf80fbe03e,12),(0xf80fbef80,12),(0xf00f3c03c,11),(0xe80eba03a,11),(0xf8003efbe,11),(0xf00f3cf00,10),(0xe80ebae80,10),(0xb80bae02e,10),(0xe80e80eba,10),(0xf00f00f3c,10),(0xf0003cf3c,10),(0xe8003aeba,10),(0xf8003e03e,9),(0x68069a69a,9),(0x78079e01e,9),(0xf8003ef80,9),(0xf80fbe000,9),(0x78001e79e,9),(0xe00e38e38,9),(0xd80d80db6,9),(0xf80f8003e,9),(0x70071c71c,9),(0xd80db6036,9),(0xc80cb2cb2,9),(0xb80baeb80,9),(0x78079e780,9),(0xfbe03e,9),(0xe80000eba,8),(0x68068069a,8),(0xe80e8003a,8),(0xd80d80036,8),(0xeba03a,8),(0xf3c03c,8),(0xf0003c03c,8),(0xbae02e,8),(0x70001c71c,8),(0x68001a69a,8),(0x78001e01e,8),(0xe8003ae80,8),(0x78001e780,8),(0xb8002e02e,8),(0xe8003a03a,8),(0xe00e38038,8),(0x68069a680,8),(0x38038e00e,8),(0xf00f3c000,8),(0xe80eba000,8),(0x68069a01a,8),(0x70071c01c,8),(0xb80bae000,8),(0xe00e38e00,8),(0xa80aaa02a,8),(0xb00b2c02c,8),(0xc80c80cb2,8),(0xc80cb2032,8),(0x68001a01a,7),(0x68001a680,7),(0x38000e00e,7),(0xb0002c02c,7),(0xa8002a02a,7),(0x70001c01c,7),(0xe00e38000,7),(0x68000069a,7),(0xb00b2c000,7),(0xc80c80032,7),(0xb2c02c,7),(0xaaa02a,7),(0xd80db6d80,8),(0xd00d34d34,8),(0xb80b80bae,8),(0xf80f80f80,8),(0xf00000f3c,7),(0x70071c700,7),(0xf00f00f00,7),(0x9809a6026,7),(0xf0003cf00,7),(0xc80032cb2,7)]
set_option maxHeartbeats 0 in
lemma c976_0 : chk q976 0xf80fbefbe 13 0x1fff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c976_1 : chk q976 0xf80fbefbe 13 0x3e000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c976_2 : chk q976 0xf80fbefbe 13 0x7fff0003ffffc003c0000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c976_3 : chk q976 0xf80fbefbe 13 0x3ff000003ffc00003fff00003fffc0003800000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c976_4 : chk q976 0xf80fbefbe 13 0x300000003c0000003f0000003fc00000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p976 : Imp 0xf80fbefbe 14 := pChk q976 [(0x1fff000000000,FF,1),(0x3e000000000000,FF,1),(0x7fff0003ffffc003c0000000000000,FF,1),(0x3ff000003ffc00003fff00003fffc0003800000000000000000000000000000,FF,1),(0x300000003c0000003f0000003fc00000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p592 (aC p111 (aC p969 (aC p970 (aC p823 (aC p14 (aC p383 (aC p971 (aC p101 (aC p544 (aC p190 (aC p566 (aC p158 (aC p138 (aC p580 (aC p972 (aC p672 (aC p674 (aC p812 (aC p810 (aC p657 (aC p84 (aC p938 (aC p939 (aC p128 (aC p973 (aC p933 (aC p822 (aC p669 (aC p974 (aC p558 (aC p483 (aC p377 (aC p937 (aC p379 (aC p7 (aC p5 (aC p188 (aC p122 (aC p460 (aC p654 (aC p540 (aC p652 (aC p187 (aC p378 (aC p8 (aC p497 (aC p169 (aC p1 (aC p375 (aC p382 (aC p13 (aC p184 (aC p58 (aC p181 (aC p11 (aC p563 (aC p380 (aC p381 (aC p450 (aC p166 (aC p4 (aC p177 (aC p12 (aC p0 (aC p441 (aC p10 (aC p376 (aC p6 (aC p179 (aC p815 (aC p975 (aC p940 (aC p811 (aC p133 (aC p100 (aC p94 (aC p189 (aC p89 (aC p579 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c976_0 (aC c976_1 (aC c976_2 (aC c976_3 (aC c976_4 aN)))))
lemma p977 : Imp 0xbc0befbef 14 := pOne [(0xbc0bef02f,13)] (by decide) (aC p197 aN) (by decide +kernel)
lemma p978 : Imp 0xf7df7d03d 14 := pOne [(0xf40f7d03d,13)] (by decide) (aC p53 aN) (by decide +kernel)
lemma p979 : Imp 0xfbef8003e 12 := pOne [(0xebae8003a,11)] (by decide) (aC p391 aN) (by decide +kernel)
lemma p980 : Imp 0xf3cf3c03c 12 := pOne [(0xf00f3c03c,11)] (by decide) (aC p14 aN) (by decide +kernel)
lemma p981 : Imp 0xfbe03e03e 11 := pOne [(0xbae02e02e,10)] (by decide) (aC p213 aN) (by decide +kernel)
lemma p982 : Imp 0x3efbe03e 11 := pOne [(0x2ebae02e,10)] (by decide) (aC p243 aN) (by decide +kernel)
lemma p983 : Imp 0xdb6000036 6 := pOne [(0x9a6000026,5)] (by decide) (aC p210 aN) (by decide +kernel)
lemma p984 : Imp 0x36d80036 8 := pOne [(0x26980026,7)] (by decide) (aC p240 aN) (by decide +kernel)
lemma p985 : Imp 0xd34d00034 6 := pOne [(0xd34d00000,5)] (by decide) (aC p774 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p986 : Imp 0xdb6d80036 10 := pOne [(0xdb6d80000,6),(0xdb6000036,6),(0xd80d80036,8),(0x36d80036,8),(0xd34d00034,6),(0xcb2c80032,8),(0x9a6980026,8),(0x596580016,6)] (by decide) (aC p827 (aC p983 (aC p937 (aC p984 (aC p985 (aC p388 (aC p266 (aC p712 aN)))))))) (by decide +kernel)
lemma p987 : Imp 0xdb6db6036 11 := pOne [(0xdb6d80036,10)] (by decide) (aC p986 aN) (by decide +kernel)
lemma p988 : Imp 0xb2c00002c 5 := pOne [] (by decide) aN (by decide +kernel)
lemma p989 : Imp 0xf3c00003c 6 := pOne [(0xb2c00002c,5)] (by decide) (aC p988 aN) (by decide +kernel)
lemma p990 : Imp 0x3cf0003c 8 := pOne [(0x2cb0002c,7)] (by decide) (aC p235 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p991 : Imp 0xf3cf0003c 10 := pOne [(0xf3cf00000,8),(0xf3c00003c,6),(0xf00f0003c,6),(0x3cf0003c,8),(0xe38e00038,8),(0xd34d00034,6),(0xb2cb0002c,8),(0x71c70001c,6)] (by decide) (aC p771 (aC p989 (aC p3 (aC p990 (aC p343 (aC p985 (aC p264 (aC p704 aN)))))))) (by decide +kernel)
lemma p992 : Imp 0xf3c03c03c 9 := pOne [(0xf0003c03c,8)] (by decide) (aC p5 aN) (by decide +kernel)
lemma p993 : Imp 0x36db6036 9 := pOne [(0x36d80036,8)] (by decide) (aC p984 aN) (by decide +kernel)
lemma p994 : Imp 0x3cf3c03c 9 := pOne [(0x3cf3c000,8)] (by decide) (aC p773 aN) (by decide +kernel)
lemma p995 : Imp 0x3ef8003e 9 := pOne [(0x3cf0003c,8)] (by decide) (aC p990 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p996 : Imp 0xfbefbe03e 14 := pOne [(0xebaeba03a,12),(0xfbef8003e,12),(0xbaebae02e,12),(0xf3cf3c03c,12),(0xf80fbe03e,12),(0xebae8003a,11),(0xf00f3c03c,11),(0xe80eba03a,11),(0xfbe03e03e,11),(0x3efbe03e,11),(0xfbefbe000,11),(0x79e79e01e,11),(0xdb6db6036,11),(0xb80bae02e,10),(0xf3cf3c000,10),(0xbae02e02e,10),(0xbaeb8002e,10),(0x2ebae02e,10),(0x79e01e01e,10),(0xf3cf0003c,10),(0xdb6d80036,10),(0x3efbe000,9),(0xf3c03c03c,9),(0xeba03a03a,9),(0x36db6036,9),(0x78079e01e,9),(0x3aeba03a,9),(0x3cf3c03c,9),(0xf80fbe000,9),(0xf8003e03e,9),(0xf80f8003e,9),(0xd80db6036,9),(0xe38e38038,9),(0xcb2cb2032,9),(0xfbef80000,9),(0xb2cb2c02c,9),(0x3ef8003e,9),(0xaaaaaa02a,9),(0x9a69a6026,9),(0xebaeba000,9),(0x71c71c01c,9),(0xfbe03e,9),(0x69a69a01a,9),(0x38e38e00e,9),(0xbaebae000,9),(0xe80eba000,8),(0xd80d80036,8),(0xe80e8003a,8),(0xb80bae000,8),(0xe8003a03a,8),(0xf00f3c000,8),(0x38038e00e,8),(0x68069a01a,8),(0xbae02e,8),(0xf0003c03c,8),(0xb8002e02e,8),(0x78001e01e,8),(0xeba03a,8),(0xf3c03c,8),(0x2eb8002e,8),(0x36d80036,8),(0x3ae8003a,8),(0x3cf0003c,8),(0x2ebae000,8),(0x2cb2c02c,8),(0x2aaaa02a,8),(0x269a6026,8),(0xc80cb2032,8),(0x3cf3c000,8),(0xcb2c80032,8),(0x71c01c01c,8),(0x69a01a01a,8),(0x38e00e00e,8),(0xaaa02a02a,8),(0xb2c02c02c,8),(0xebae80000,8),(0xf3cf00000,8),(0x69a68001a,8),(0x9a6980026,8),(0xaaaa8002a,8)] (by decide) (aC p392 (aC p979 (aC p275 (aC p980 (aC p970 (aC p391 (aC p14 (aC p383 (aC p981 (aC p982 (aC p872 (aC p700 (aC p987 (aC p190 (aC p776 (aC p213 (aC p269 (aC p243 (aC p696 (aC p991 (aC p986 (aC p873 (aC p992 (aC p428 (aC p993 (aC p674 (aC p423 (aC p994 (aC p810 (aC p972 (aC p939 (aC p973 (aC p365 (aC p427 (aC p833 (aC p271 (aC p995 (aC p272 (aC p273 (aC p434 (aC p707 (aC p974 (aC p433 (aC p274 (aC p261 (aC p375 (aC p937 (aC p377 (aC p184 (aC p378 (aC p1 (aC p169 (aC p382 (aC p188 (aC p5 (aC p187 (aC p654 (aC p379 (aC p7 (aC p236 (aC p984 (aC p387 (aC p990 (aC p233 (aC p237 (aC p239 (aC p241 (aC p380 (aC p773 (aC p388 (aC p693 (aC p418 (aC p212 (aC p209 (aC p207 (aC p385 (aC p771 (aC p390 (aC p266 (aC p265 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p997 : Imp 0xfc0fff03f 14 := pOne [(0xf40f7d03d,13)] (by decide) (aC p53 aN) (by decide +kernel)
lemma p998 : Imp 0xb6db6db6d 13 := pOne [(0xb6db6d02d,12)] (by decide) (aC p198 aN) (by decide +kernel)
lemma p999 : Imp 0xfbef80fbe 13 := pOne [(0xfbef80f80,12)] (by decide) (aC p869 aN) (by decide +kernel)
lemma p1000 : Imp 0xd75d40035 8 := pOne [(0xd75d40000,7)] (by decide) (aC p793 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p1001 : Imp 0xf7df4003d 12 := pOne [(0xf7df40000,9),(0xf40f4003d,8),(0xf3cf0003c,10),(0xe79e40039,10),(0xd75d40035,8),(0xb6db4002d,10),(0x75d74001d,10)] (by decide) (aC p791 (aC p50 (aC p991 (aC p347 (aC p1000 (aC p305 (aC p706 aN))))))) (by decide +kernel)
lemma p1002 : Imp 0xf7df40f7d 13 := pOne [(0xf7df4003d,12)] (by decide) (aC p1001 aN) (by decide +kernel)
lemma p1003 : Imp 0xf3cf3cf3c 13 := pOne [(0xf3cf3cf00,12)] (by decide) (aC p785 aN) (by decide +kernel)
lemma p1004 : Imp 0x2fbefbef 13 := pOne [(0x2fbefbc0,12)] (by decide) (aC p891 aN) (by decide +kernel)
lemma p1005 : Imp 0xffffc003f 13 := pOne [(0xfbef8003e,12)] (by decide) (aC p979 aN) (by decide +kernel)
lemma p1006 : Imp 0xf7d03df7d 13 := pOne [(0xf7d03df40,12)] (by decide) (aC p790 aN) (by decide +kernel)
lemma p1007 : Imp 0xfc003ffff 13 := pOne [(0xf4003df7d,12)] (by decide) (aC p140 aN) (by decide +kernel)
lemma p1008 : Imp 0xdb6000db6 8 := pOne [(0xdb6000d80,7)] (by decide) (aC p828 aN) (by decide +kernel)
lemma p1009 : Imp 0xd34d00d34 8 := pOne [(0xd34d00d00,7)] (by decide) (aC p783 aN) (by decide +kernel)
lemma p1010 : Imp 0x596580596 7 := pOne [(0x596580580,6)] (by decide) (aC p722 aN) (by decide +kernel)
lemma p1011 : Imp 0x492480492 6 := pOne [(0x492480480,5)] (by decide) (aC p862 aN) (by decide +kernel)
lemma p1012 : Imp 0x596000596 6 := pOne [(0x596000580,5)] (by decide) (aC p721 aN) (by decide +kernel)
lemma p1013 : Imp 0xcb2000032 5 := pOne [(0xc80000032,4)] (by decide) (aC p948 aN) (by decide +kernel)
lemma p1014 : Imp 0x32c80032 5 := pOne [(0xc80032,4)] (by decide) (aC p951 aN) (by decide +kernel)
lemma p1015 : Imp 0x34d00034 5 := pOne [(0x34d00000,4)] (by decide) (aC p846 aN) (by decide +kernel)
lemma p1016 : Imp 0x8a2000022 4 := pOne [(0x880000022,3)] (by decide) (aC p947 aN) (by decide +kernel)
lemma p1017 : Imp 0x8a2880022 5 := pOne [(0x8a2000022,4)] (by decide) (aC p1016 aN) (by decide +kernel)
lemma p1018 : Imp 0x492000012 4 := pOne [(0x480000012,3)] (by decide) (aC p958 aN) (by decide +kernel)
lemma p1019 : Imp 0x492480012 5 := pOne [(0x492000012,4)] (by decide) (aC p1018 aN) (by decide +kernel)
lemma p1020 : Imp 0x492000492 5 := pOne [(0x492000480,4)] (by decide) (aC p861 aN) (by decide +kernel)
lemma p1021 : Imp 0x22880022 4 := pOne [(0x880022,3)] (by decide) (aC p950 aN) (by decide +kernel)
lemma p1022 : Imp 0x24900024 4 := pOne [(0x24900000,3)] (by decide) (aC p845 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p1023 : Imp 0xdb6d80db6 12 := pOne [(0xdb6d80d80,10),(0xdb6d80036,10),(0xcb2c80cb2,9),(0xd80d80db6,9),(0xc80c80cb2,8),(0x36d80036,8),(0xd80d80036,8),(0x9a6980026,8),(0xcb2c80032,8),(0x26980026,7),(0xc80c80032,7),(0xdb6000db6,8),(0xd34d00d34,8),(0x9a6980980,7),(0xd34d00d00,7),(0xd80d80d80,7),(0xcb2000cb2,7),(0xd00d00d34,7),(0xdb6000d80,7),(0xc80000cb2,6),(0x980980026,6),(0x596580596,7),(0xdb6000036,6),(0x596580580,6),(0x492480492,6),(0x36d80d80,6),(0xd34d00034,6),(0x596000596,6),(0xcb2c80c80,6),(0x596580016,6),(0xdb6d80000,6),(0xcb2000032,5),(0xd80036,5),(0x36d80000,5),(0x492480480,5),(0x32c80032,5),(0x34d00034,5),(0x26980980,5),(0x8a2880022,5),(0x492480012,5),(0xd00d00034,5),(0xc80c80c80,5),(0xd34d00000,5),(0x9a6000026,5),(0x480480492,5),(0x492000492,5),(0x596000580,5),(0x596000016,5),(0xd00034,4),(0xc80032,4),(0x26980000,4),(0x34d00000,4),(0x22880022,4),(0x24900024,4),(0x8a2000022,4),(0x492000012,4),(0x980026,4),(0xc80000032,4),(0x492000480,4),(0x480000492,4),(0x480480012,4),(0x880880022,4),(0x480480480,4),(0x900024,3),(0x880022,3),(0x24900000,3),(0x480000012,3),(0x880000022,3),(0x480000480,3)] (by decide) (aC p832 (aC p986 (aC p603 (aC p938 (aC p563 (aC p984 (aC p937 (aC p266 (aC p388 (aC p240 (aC p376 (aC p1008 (aC p1009 (aC p831 (aC p783 (aC p814 (aC p618 (aC p144 (aC p828 (aC p578 (aC p185 (aC p1010 (aC p983 (aC p722 (aC p1011 (aC p830 (aC p985 (aC p1012 (aC p511 (aC p712 (aC p827 (aC p1013 (aC p953 (aC p847 (aC p862 (aC p1014 (aC p1015 (aC p829 (aC p1017 (aC p1019 (aC p2 (aC p510 (aC p774 (aC p210 (aC p954 (aC p1020 (aC p721 (aC p694 (aC p944 (aC p951 (aC p864 (aC p846 (aC p1021 (aC p1022 (aC p1016 (aC p1018 (aC p963 (aC p948 (aC p861 (aC p965 (aC p967 (aC p968 (aC p865 (aC p943 (aC p950 (aC p845 (aC p958 (aC p947 (aC p860 aN))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma p1024 : Imp 0xdb6db6db6 13 := pOne [(0xdb6d80db6,12)] (by decide) (aC p1023 aN) (by decide +kernel)
lemma p1025 : Imp 0xdf7dc0000 8 := pOne [(0xd75d40000,7)] (by decide) (aC p793 aN) (by decide +kernel)
lemma p1026 : Imp 0xdc0dc0037 9 := pOne [(0xd80d80036,8)] (by decide) (aC p937 aN) (by decide +kernel)
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
lemma p1027 : Imp 0xdf7dc0037 12 := pOne [(0xdf7dc0000,8),(0xdc0dc0037,9),(0xdb6d80036,10),(0xd75d40035,8),(0xcf3cc0033,10),(0x9e79c0027,10),(0x5d75c0017,10)] (by decide) (aC p1025 (aC p1026 (aC p986 (aC p1000 (aC p414 (aC p294 (aC p713 aN))))))) (by decide +kernel)
lemma p1028 : Imp 0xdf7df7037 13 := pOne [(0xdf7dc0037,12)] (by decide) (aC p1027 aN) (by decide +kernel)
lemma p1029 : Imp 0xbef02fbef 13 := pOne [(0xbef02fbc0,12)] (by decide) (aC p925 aN) (by decide +kernel)
lemma p1030 : Imp 0xdf7dc0df7 13 := pOne [(0xdf7dc0037,12)] (by decide) (aC p1027 aN) (by decide +kernel)
lemma p1031 : Imp 0xfc0fc0fff 13 := pOne [(0xf80f80fbe,12)] (by decide) (aC p969 aN) (by decide +kernel)
lemma p1032 : Imp 0xfff03f03f 13 := pOne [(0xbef02f02f,12)] (by decide) (aC p231 aN) (by decide +kernel)
lemma p1033 : Imp 0x3ffff03f 13 := pOne [(0x2fbef02f,12)] (by decide) (aC p259 aN) (by decide +kernel)
def q1034 : List (ℕ × ℕ) := [(0xf7df7df7d,16),(0xffffff03f,16),(0xefbefbefb,16),(0xffffc0fff,16),(0xbefbefbef,16),(0x7df7df7df,16),(0xfc0ffffff,16),(0xfffffffc0,16),(0xbefbef02f,15),(0xefbec0efb,15),(0xec0efbefb,15),(0xf40f7df7d,15),(0xfbefbefbe,15),(0xfff03ffff,15),(0xefb03befb,14),(0x7df01f7df,14),(0xf80fbefbe,14),(0x7df7c07df,14),(0xbc0befbef,14),(0x7c07df7df,14),(0x7df7df01f,14),(0xfc0ffffc0,14),(0xefbefb03b,14),(0xf7df7d03d,14),(0xfbefbe03e,14),(0xfc0fff03f,14),(0x7df7df7c0,14),(0xfbefbef80,14),(0xe79e79e79,14),(0xf7df7df40,14),(0x6db6db6db,14),(0xefbefbec0,14),(0x6db01b6db,13),(0xbc0bef02f,13),(0x6db6c06db,13),(0xf40f7d03d,13),(0xffffff000,13),(0x3cf3cf3cf,13),(0x75d75d75d,13),(0xaebaebaeb,13),(0xb6db6db6d,13),(0x3fffffc0,13),(0xfbef80fbe,13),(0xf7df40f7d,13),(0xf3cf3cf3c,13),(0x2fbefbef,13),(0xcf3cf3cf3,13),(0xffffc003f,13),(0xf7d03df7d,13),(0xfc003ffff,13),(0xdb6db6db6,13),(0xdf7df7037,13),(0xbef02fbef,13),(0xdf7dc0df7,13),(0xfc0fc0fff,13),(0xbefbefbc0,13),(0xfff03ffc0,13),(0xebaebaeba,13),(0xffffc0fc0,13),(0xfff03f03f,13),(0x3ffff03f,13),(0xfbef8003e,12),(0x74075d75d,12),(0xe80ebaeba,12),(0xe40e79e79,12),(0x2fbef02f,12),(0x7df7c07c0,12),(0xb40b6db6d,12),(0xac0aebaeb,12),(0xfbef80f80,12),(0xec003befb,12),(0x7c001f7df,12),(0x7df01f7c0,12),(0xbef02fbc0,12),(0xefb03bec0,12),(0xf7d03df40,12),(0xbef02f02f,12),(0xaeb02baeb,12)]
set_option maxHeartbeats 0 in
lemma c1034_0 : chk q1034 0xfffffffff 17 0x7ff000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_1 : chk q1034 0xfffffffff 17 0x800000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_2 : chk q1034 0xfffffffff 17 0x1000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_3 : chk q1034 0xfffffffff 17 0x2000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_4 : chk q1034 0xfffffffff 17 0x4000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_5 : chk q1034 0xfffffffff 17 0x8000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_6 : chk q1034 0xfffffffff 17 0x3fc003f0000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_7 : chk q1034 0xfffffffff 17 0x1c0000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_8 : chk q1034 0xfffffffff 17 0x200000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_9 : chk q1034 0xfffffffff 17 0x400000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_10 : chk q1034 0xfffffffff 17 0x800000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_11 : chk q1034 0xfffffffff 17 0x1000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_12 : chk q1034 0xfffffffff 17 0x2000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_13 : chk q1034 0xfffffffff 17 0x1c000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_14 : chk q1034 0xfffffffff 17 0x20000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_15 : chk q1034 0xfffffffff 17 0x1fff00000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_16 : chk q1034 0xfffffffff 17 0x200000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_17 : chk q1034 0xfffffffff 17 0x1c0003c00000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_18 : chk q1034 0xfffffffff 17 0x200000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_19 : chk q1034 0xfffffffff 17 0x400000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_20 : chk q1034 0xfffffffff 17 0x800000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_21 : chk q1034 0xfffffffff 17 0x1f000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_22 : chk q1034 0xfffffffff 17 0x20000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_23 : chk q1034 0xfffffffff 17 0x300003c0000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_24 : chk q1034 0xfffffffff 17 0x40000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_25 : chk q1034 0xfffffffff 17 0x80000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_26 : chk q1034 0xfffffffff 17 0x1f00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_27 : chk q1034 0xfffffffff 17 0x2000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_28 : chk q1034 0xfffffffff 17 0x7c00003c000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_29 : chk q1034 0xfffffffff 17 0x780000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_30 : chk q1034 0xfffffffff 17 0x3000003800000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_31 : chk q1034 0xfffffffff 17 0xfc000003fc000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxHeartbeats 0 in
lemma c1034_32 : chk q1034 0xfffffffff 17 0x300000003c0000003f00000030000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
lemma p1034 : Imp 0xfffffffff 18 := pChk q1034 [(0x7ff000000000,FF,1),(0x800000000000,FF,1),(0x1000000000000,FF,1),(0x2000000000000,FF,1),(0x4000000000000,FF,1),(0x8000000000000,FF,1),(0x3fc003f0000000000000,FF,1),(0x1c0000000000000000000,FF,1),(0x200000000000000000000,FF,1),(0x400000000000000000000,FF,1),(0x800000000000000000000,FF,1),(0x1000000000000000000000,FF,1),(0x2000000000000000000000,FF,1),(0x1c000000000000000000000,FF,1),(0x20000000000000000000000,FF,1),(0x1fff00000000000000000000000000,FF,1),(0x200000000000000000000000000000,FF,1),(0x1c0003c00000000000000000000000000000,FF,1),(0x200000000000000000000000000000000000,FF,1),(0x400000000000000000000000000000000000,FF,1),(0x800000000000000000000000000000000000,FF,1),(0x1f000000000000000000000000000000000000,FF,1),(0x20000000000000000000000000000000000000,FF,1),(0x300003c0000000000000000000000000000000000000,FF,1),(0x40000000000000000000000000000000000000000000,FF,1),(0x80000000000000000000000000000000000000000000,FF,1),(0x1f00000000000000000000000000000000000000000000,FF,1),(0x2000000000000000000000000000000000000000000000,FF,1),(0x7c00003c000000000000000000000000000000000000000000000,FF,1),(0x780000000000000000000000000000000000000000000000000000,FF,1),(0x3000003800000000000000000000000000000000000000000000000000000,FF,1),(0xfc000003fc000000000000000000000000000000000000000000000000000000000000,FF,1),(0x300000003c0000003f00000030000000000000000000000000000000000000000000000000000000000000000000000,FF,1)] (by decide) (aC p162 (aC p307 (aC p623 (aC p629 (aC p630 (aC p769 (aC p770 (aC p932 (aC p306 (aC p628 (aC p934 (aC p161 (aC p935 (aC p936 (aC p473 (aC p677 (aC p976 (aC p678 (aC p977 (aC p676 (aC p715 (aC p826 (aC p438 (aC p978 (aC p996 (aC p997 (aC p756 (aC p884 (aC p374 (aC p809 (aC p494 (aC p556 (aC p472 (aC p197 (aC p493 (aC p53 (aC p886 (aC p758 (aC p757 (aC p600 (aC p998 (aC p892 (aC p999 (aC p1002 (aC p1003 (aC p1004 (aC p606 (aC p1005 (aC p1006 (aC p1007 (aC p1024 (aC p1028 (aC p1029 (aC p1030 (aC p1031 (aC p926 (aC p885 (aC p599 (aC p927 (aC p1032 (aC p1033 (aC p979 (aC p131 (aC p592 (aC p88 (aC p259 (aC p731 (aC p141 (aC p596 (aC p869 (aC p586 (aC p662 (aC p732 (aC p925 (aC p523 (aC p790 (aC p231 (aC p614 aN)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (aC c1034_0 (aC c1034_1 (aC c1034_2 (aC c1034_3 (aC c1034_4 (aC c1034_5 (aC c1034_6 (aC c1034_7 (aC c1034_8 (aC c1034_9 (aC c1034_10 (aC c1034_11 (aC c1034_12 (aC c1034_13 (aC c1034_14 (aC c1034_15 (aC c1034_16 (aC c1034_17 (aC c1034_18 (aC c1034_19 (aC c1034_20 (aC c1034_21 (aC c1034_22 (aC c1034_23 (aC c1034_24 (aC c1034_25 (aC c1034_26 (aC c1034_27 (aC c1034_28 (aC c1034_29 (aC c1034_30 (aC c1034_31 (aC c1034_32 aN)))))))))))))))))))))))))))))))))
lemma p_full : Imp 0xfffffffff 18 := p1034

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => T.testBit (6 * u.val + v.val)) C) :=
  no_rep 17 p_full

open PEqualNP.CircuitLowerBounds in
def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [9, 16]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [21, 14]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [6, 25]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.or, [27, 26]⟩,
    ⟨GateOp.or, [28, 23]⟩], 29⟩

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124412__k18

theorem PEqualNP.Outside.V_meta_124412__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C →
  18 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124412__k18.upper,
    fun C h1 _ h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_124412__k18.no_smaller ⟨C, h1, h, h3⟩)⟩
