import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_22978
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ### words that stay in use

  `Live k m T`: the goal word can be made from the words of `T` with at most `k` more gates, exactly `m` of them NOT gates, every
  gate new and every word of `T` read. -/

def good (d a b f : Bool) : Bool := bif d then Bool.xor a b else (Bool.xor b f && Bool.xor a b)

def op (o a b : Bool) : Bool := bif o then a && b else a || b

theorem good_op : ∀ d o ax ay bx b_y f : Bool, good d ax ay f = false → good d bx b_y f = false →
    good d (op o ax bx) (op o ay b_y) f = false := by decide

theorem good_val : ∀ d o ax ay bx b_y f : Bool, good d ax ay f = true → good d bx b_y f = false →
    good d (op o ax bx) (op o ay b_y) f = true → bx = o ∧ op o ax bx = ax := by decide

theorem good_not : ∀ a b f : Bool, good true (!a) (!b) f = good true a b f := by decide

theorem op_comm : ∀ o a b : Bool, op o a b = op o b a := by decide

def wop (o : Bool) (a b : ℕ) : ℕ := bif o then a &&& b else a ||| b

theorem wop_bit (o : Bool) (a b x : ℕ) : (wop o a b).testBit x = op o (a.testBit x) (b.testBit x) := by
  cases o <;> simp [wop, op]

theorem wop_comm (o : Bool) (a b : ℕ) : wop o a b = wop o b a := by
  cases o
  · exact Nat.or_comm _ _
  · exact Nat.and_comm _ _

theorem wop_lt {N a b : ℕ} (o : Bool) (ha : a < 2 ^ N) (hb : b < 2 ^ N) : wop o a b < 2 ^ N := by
  cases o
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ hb

/-- The word `w` tells the points `x` and `y` apart: in any way (`d`), or as the goal does. -/
def Good (G : ℕ) (d : Bool) (w x y : ℕ) : Prop := good d (w.testBit x) (w.testBit y) (G.testBit x) = true

def Sep (N G : ℕ) (d : Bool) (T : Finset ℕ) : Prop :=
  ∀ x < N, ∀ y < N, G.testBit y = !G.testBit x → ∃ w ∈ T, Good G d w x y

/-- At `x` only the word `a` tells some pair apart. -/
def Crit (N G : ℕ) (d : Bool) (T : Finset ℕ) (a x : ℕ) : Prop :=
  x < N ∧ ∃ y < N, G.testBit y = !G.testBit x ∧ Good G d a x y ∧ ∀ c ∈ T, c ≠ a → ¬ Good G d c x y

def Conf (N G : ℕ) (d : Bool) (T : Finset ℕ) (a b : ℕ) : Prop :=
  ∃ x x', Crit N G d T a x ∧ Crit N G d T b x ∧ Crit N G d T a x' ∧ Crit N G d T b x' ∧
    (a.testBit x ≠ a.testBit x' ∨ b.testBit x ≠ b.testBit x')

/-- Classes `< C` of words without conflict. -/
def Col (N G : ℕ) (d : Bool) (T : Finset ℕ) (C : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ w ∈ T, c w < C) ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → c a = c b → ¬ Conf N G d T a b

def Live (N G : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, m, T => m = 0 ∧ T = {G}
  | k + 1, m, T => (m = 0 ∧ T = {G}) ∨
    (∃ o, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ wop o a b ∉ T ∧ 0 < wop o a b ∧ wop o a b ≠ 2 ^ N - 1 ∧
      (Live N G k m (insert (wop o a b) T) ∨ Live N G k m (insert (wop o a b) (T.erase b)) ∨
        Live N G k m (insert (wop o a b) ((T.erase a).erase b)))) ∨
    (∃ m', m = m' + 1 ∧ ∃ a ∈ T, 2 ^ N - 1 ^^^ a ∉ T ∧ 0 < 2 ^ N - 1 ^^^ a ∧
      (Live N G k m' (insert (2 ^ N - 1 ^^^ a) T) ∨ Live N G k m' (insert (2 ^ N - 1 ^^^ a) (T.erase a))))

theorem Live.leaf {N G : ℕ} : ∀ k, Live N G k 0 {G}
  | 0 => ⟨rfl, rfl⟩
  | _ + 1 => Or.inl ⟨rfl, rfl⟩

theorem Live.succ {N G : ℕ} : ∀ {k m : ℕ} {T : Finset ℕ}, Live N G k m T → Live N G (k + 1) m T
  | 0, _, _, h => Or.inl h
  | k + 1, _, _, h => by
    rcases h with h | ⟨o, a, ha, b, hb, hab, hg, h0, h1, h⟩ | ⟨m', hm, a, ha, hg, hz, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨o, a, ha, b, hb, hab, hg, h0, h1, h.imp Live.succ (Or.imp Live.succ Live.succ)⟩)
    · exact Or.inr (Or.inr ⟨m', hm, a, ha, hg, hz, h.imp Live.succ Live.succ⟩)

theorem Live.le {N G k l m : ℕ} {T : Finset ℕ} (h : Live N G k m T) (hl : k ≤ l) : Live N G l m T := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem not_bit {N a x : ℕ} (hx : x < N) : (2 ^ N - 1 ^^^ a).testBit x = !a.testBit x := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]; simp [hx]

theorem sep_op {N G : ℕ} {d o : Bool} {T T' : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T)
    (hT : ∀ w ∈ T', w = wop o a b ∨ w ∈ T) (h : Sep N G d T') : Sep N G d T := by
  intro x hx y hy hxy
  obtain ⟨w, hw, hg⟩ := h x hx y hy hxy
  rcases hT w hw with e | e
  · by_contra hn
    push_neg at hn
    have h1 : good d (a.testBit x) (a.testBit y) (G.testBit x) = false := Bool.eq_false_iff.2 (hn a ha)
    have h2 : good d (b.testBit x) (b.testBit y) (G.testBit x) = false := Bool.eq_false_iff.2 (hn b hb)
    unfold Good at hg
    rw [e, wop_bit, wop_bit, good_op d o _ _ _ _ _ h1 h2] at hg
    exact Bool.false_ne_true hg
  · exact ⟨w, e, hg⟩

theorem Live.sep {N G : ℕ} : ∀ (k m : ℕ) (T : Finset ℕ), Live N G k m T → ∀ d, (d = false → m = 0) → Sep N G d T := by
  have leaf : ∀ d, Sep N G d {G} := by
    intro d x _ y _ hxy
    refine ⟨G, Finset.mem_singleton_self _, ?_⟩
    unfold Good
    rw [hxy]
    cases d <;> cases G.testBit x <;> rfl
  intro k
  induction k with
  | zero => rintro m T ⟨_, rfl⟩ d _; exact leaf d
  | succ k ih =>
    intro m T h d hd
    rcases h with ⟨_, rfl⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, h1, h⟩ | ⟨m', hm, a, ha, hg, hz, h⟩
    · exact leaf d
    · rcases h with h | h | h
      · exact sep_op ha hb (fun w hw => Finset.mem_insert.1 hw) (ih m _ h d hd)
      · exact sep_op ha hb (fun w hw => (Finset.mem_insert.1 hw).imp id Finset.mem_of_mem_erase) (ih m _ h d hd)
      · exact sep_op ha hb (fun w hw => (Finset.mem_insert.1 hw).imp id fun h =>
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) (ih m _ h d hd)
    · have hdt : d = true := by
        cases d
        · have := hd rfl; omega
        · rfl
      subst hdt
      have key : ∀ T', (∀ w ∈ T', w = 2 ^ N - 1 ^^^ a ∨ w ∈ T) → Sep N G true T' → Sep N G true T := by
        intro T' hT hs x hx y hy hxy
        obtain ⟨w, hw, hgd⟩ := hs x hx y hy hxy
        rcases hT w hw with e | e
        · refine ⟨a, ha, ?_⟩
          unfold Good at hgd ⊢
          rw [e, not_bit hx, not_bit hy, good_not] at hgd
          exact hgd
        · exact ⟨w, e, hgd⟩
      rcases h with h | h
      · exact key _ (fun w hw => Finset.mem_insert.1 hw) (ih m' _ h true (by simp))
      · exact key _ (fun w hw => (Finset.mem_insert.1 hw).imp id Finset.mem_of_mem_erase) (ih m' _ h true (by simp))

/-- The word `u` of `T` hands its critical points to the word `u'` of `T'`. -/
def Tr (N G : ℕ) (d : Bool) (T T' : Finset ℕ) (u u' : ℕ) : Prop :=
  ∃ e : Bool, ∀ x, Crit N G d T u x → Crit N G d T' u' x ∧ u'.testBit x = Bool.xor e (u.testBit x)

theorem Tr.conf {N G : ℕ} {d : Bool} {T T' : Finset ℕ} {u u' v v' : ℕ} (hu : Tr N G d T T' u u')
    (hv : Tr N G d T T' v v') (h : Conf N G d T u v) : Conf N G d T' u' v' := by
  obtain ⟨e, hu⟩ := hu
  obtain ⟨f, hv⟩ := hv
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ := h
  refine ⟨x, x', (hu x h1).1, (hv x h2).1, (hu x' h3).1, (hv x' h4).1, ?_⟩
  rw [(hu x h1).2, (hv x h2).2, (hu x' h3).2, (hv x' h4).2]
  rcases h5 with h | h
  · left; intro q; exact h (by revert q; cases e <;> simp)
  · right; intro q; exact h (by revert q; cases f <;> simp)

theorem tr_same {N G : ℕ} {d o : Bool} {T T' : Finset ℕ} {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T)
    (hT : ∀ w ∈ T', w = wop o a b ∨ w ∈ T) (hca : c ≠ a) (hcb : c ≠ b) : Tr N G d T T' c c := by
  refine ⟨false, fun x hx => ⟨?_, by simp⟩⟩
  obtain ⟨xN, y, yN, hxy, hg, hn⟩ := hx
  refine ⟨xN, y, yN, hxy, hg, fun w hw hwc => ?_⟩
  rcases hT w hw with e | e
  · have h1 : good d (a.testBit x) (a.testBit y) (G.testBit x) = false := Bool.eq_false_iff.2 (hn a ha (Ne.symm hca))
    have h2 : good d (b.testBit x) (b.testBit y) (G.testBit x) = false := Bool.eq_false_iff.2 (hn b hb (Ne.symm hcb))
    unfold Good
    rw [e, wop_bit, wop_bit, good_op d o _ _ _ _ _ h1 h2]
    exact Bool.false_ne_true
  · exact hn w e hwc

theorem crit_op {N G : ℕ} {d o : Bool} {T T' : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hab : a ≠ b)
    (hT : ∀ w ∈ T', w = wop o a b ∨ w ∈ T) (hb : b ∉ T') (hs : Sep N G d T') {x : ℕ} (hx : Crit N G d T b x) :
    Crit N G d T' (wop o a b) x ∧ (wop o a b).testBit x = b.testBit x ∧ a.testBit x = o := by
  obtain ⟨xN, y, yN, hxy, hg, hn⟩ := hx
  obtain ⟨w, hw, hwg⟩ := hs x xN y yN hxy
  have hwe : w = wop o a b := by
    rcases hT w hw with e | e
    · exact e
    · by_cases hwb : w = b
      · exact absurd (hwb ▸ hw) hb
      · exact absurd hwg (hn w e hwb)
  subst hwe
  have h1 : good d (a.testBit x) (a.testBit y) (G.testBit x) = false := Bool.eq_false_iff.2 (hn a ha hab)
  have h2 := hwg
  unfold Good at h2
  rw [wop_bit, wop_bit, op_comm, op_comm o (a.testBit y)] at h2
  obtain ⟨h3, h4⟩ := good_val d o _ _ _ _ _ hg h1 h2
  refine ⟨⟨xN, y, yN, hxy, hwg, fun w hw hne => ?_⟩, ?_, h3⟩
  · rcases hT w hw with e | e
    · exact absurd e hne
    · exact hn w e fun q => hb (q ▸ hw)
  · rw [wop_bit, op_comm]; exact h4

theorem tr_op {N G : ℕ} {d o : Bool} {T T' : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hab : a ≠ b)
    (hT : ∀ w ∈ T', w = wop o a b ∨ w ∈ T) (hb : b ∉ T') (hs : Sep N G d T') : Tr N G d T T' b (wop o a b) :=
  ⟨false, fun _ hx => ⟨(crit_op ha hab hT hb hs hx).1, by rw [(crit_op ha hab hT hb hs hx).2.1]; simp⟩⟩

theorem conf_comm {N G : ℕ} {d : Bool} {T : Finset ℕ} {a b : ℕ} (h : Conf N G d T a b) : Conf N G d T b a := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ := h
  exact ⟨x, x', h2, h1, h4, h3, h5.symm⟩

/-- Classes of `T` from classes of `T'`: a word moves along `φ`, or has a class of its own above the bound. -/
theorem col_lift {N G : ℕ} {d : Bool} {T T' : Finset ℕ} {c : ℕ → ℕ} {B : ℕ} (φ : ℕ → ℕ) (s : ℕ → ℕ)
    (hφ : ∀ w ∈ T, s w = 0 → φ w ∈ T' ∧ Tr N G d T T' w (φ w))
    (hB : ∀ w ∈ T', c w < B) (hc : ∀ a ∈ T', ∀ b ∈ T', a ≠ b → c a = c b → ¬ Conf N G d T' a b)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s a = s b → 0 < s a → False)
    (hφφ : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s a = 0 → s b = 0 → φ a = φ b → ¬ Conf N G d T a b) :
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (if s a = 0 then c (φ a) else B + (s a - 1)) = (if s b = 0 then c (φ b) else B + (s b - 1)) →
      ¬ Conf N G d T a b := by
  intro a ha b hb hab he
  by_cases h1 : s a = 0 <;> by_cases h2 : s b = 0
  · rw [ite_eq_left h1, ite_eq_left h2] at he
    obtain ⟨p1, q1⟩ := hφ a ha h1
    obtain ⟨p2, q2⟩ := hφ b hb h2
    by_cases hp : φ a = φ b
    · exact hφφ a ha b hb hab h1 h2 hp
    · exact fun h => hc _ p1 _ p2 hp he (q1.conf q2 h)
  · rw [ite_eq_left h1, ite_eq_right h2] at he
    have := hB _ (hφ a ha h1).1
    omega
  · rw [ite_eq_right h1, ite_eq_left h2] at he
    have := hB _ (hφ b hb h2).1
    omega
  · rw [ite_eq_right h1, ite_eq_right h2] at he
    exact (hs a ha b hb hab (by omega) (by omega)).elim

theorem Live.col {N G : ℕ} : ∀ (k m : ℕ) (T : Finset ℕ), Live N G k m T → ∀ d, (d = false → m = 0) →
    T.card + m ≤ k + 1 ∧ Col N G d T (k + 2 - T.card - m) := by
  have leaf : ∀ k d, ({G} : Finset ℕ).card + 0 ≤ k + 1 ∧ Col N G d {G} (k + 2 - ({G} : Finset ℕ).card - 0) := by
    intro k d
    rw [Finset.card_singleton]
    refine ⟨by omega, fun _ => 0, fun _ _ => by show 0 < _; omega, fun a ha b hb hab => ?_⟩
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  intro k
  induction k with
  | zero => rintro m T ⟨rfl, rfl⟩ d _; exact leaf 0 d
  | succ k ih =>
    intro m T h d hd
    rcases h with ⟨rfl, rfl⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, h1, h⟩ | ⟨m', hm, a, ha, hg, hz, h⟩
    · exact leaf _ d
    · have hga : wop o a b ≠ a := fun e => hg (by rw [e]; exact ha)
      have hgb : wop o a b ≠ b := fun e => hg (by rw [e]; exact hb)
      rcases h with h | h | h
      · obtain ⟨hcd, c, hB, hc⟩ := ih m _ h d hd
        rw [Finset.card_insert_of_notMem hg] at hcd hB
        have hT : ∀ w ∈ insert (wop o a b) T, w = wop o a b ∨ w ∈ T := fun w hw => Finset.mem_insert.1 hw
        refine ⟨by omega, _, ?_, col_lift (T' := insert (wop o a b) T) (c := c) id
          (fun w => if w = a then 1 else if w = b then 2 else 0) ?_ hB hc ?_ ?_⟩
        · intro w hw
          have hw' := hB w (Finset.mem_insert_of_mem hw)
          simp only [id]
          split_ifs <;> omega
        · intro w hw h0
          by_cases e1 : w = a
          · simp [e1] at h0
          · by_cases e2 : w = b
            · rw [ite_eq_right e1, ite_eq_left e2] at h0
              omega
            · exact ⟨Finset.mem_insert_of_mem hw, tr_same ha hb hT e1 e2⟩
        · intro x _ y _ hxy he hp
          split_ifs at he hp with p q r s t u v <;> first | omega | (subst_vars; exact hxy rfl)
        · intro x _ y _ hxy _ _ he
          exact absurd he hxy
      · obtain ⟨hcd, c, hB, hc⟩ := ih m _ h d hd
        have hg' : wop o a b ∉ T.erase b := fun q => hg (Finset.mem_of_mem_erase q)
        have hcard := Finset.card_erase_add_one hb
        rw [Finset.card_insert_of_notMem hg'] at hcd hB
        have hT : ∀ w ∈ insert (wop o a b) (T.erase b), w = wop o a b ∨ w ∈ T :=
          fun w hw => (Finset.mem_insert.1 hw).imp id Finset.mem_of_mem_erase
        have hbT : b ∉ insert (wop o a b) (T.erase b) := fun q => by
          rcases Finset.mem_insert.1 q with e | e
          · exact hgb e.symm
          · exact Finset.ne_of_mem_erase e rfl
        have hs := Live.sep k m _ h d hd
        refine ⟨by omega, _, ?_, col_lift (T' := insert (wop o a b) (T.erase b)) (c := c)
          (fun w => if w = b then wop o a b else w) (fun w => if w = a then 1 else 0) ?_ hB hc ?_ ?_⟩
        · intro w hw
          have hwg := hB (wop o a b) (Finset.mem_insert_self _ _)
          by_cases e1 : w = a
          · simp [e1]; omega
          · by_cases e2 : w = b
            · simp [e2, Ne.symm hab]; omega
            · have hw' := hB w (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e2, hw⟩))
              simp [e1, e2]; omega
        · intro w hw h0
          by_cases e1 : w = a
          · simp [e1] at h0
          · by_cases e2 : w = b
            · simp only [e2, ite_true]
              exact ⟨Finset.mem_insert_self _ _, tr_op ha hab hT hbT hs⟩
            · simp only [e2, ite_false]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e2, hw⟩), tr_same ha hb hT e1 e2⟩
        · intro x _ y _ hxy he hp
          split_ifs at he hp <;> first | omega | (subst_vars; exact hxy rfl)
        · intro x hx y hy hxy _ _ he
          split_ifs at he with p q q
          · exact absurd (p.trans q.symm) hxy
          · exact absurd (he ▸ hy) hg
          · exact absurd (he ▸ hx) hg
          · exact absurd he hxy
      · obtain ⟨hcd, c, hB, hc⟩ := ih m _ h d hd
        have hg' : wop o a b ∉ (T.erase a).erase b := fun q =>
          hg (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase q))
        have hba : b ∈ T.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hcard := Finset.card_erase_add_one ha
        have hcard2 := Finset.card_erase_add_one hba
        rw [Finset.card_insert_of_notMem hg'] at hcd hB
        have hT : ∀ w ∈ insert (wop o a b) ((T.erase a).erase b), w = wop o a b ∨ w ∈ T :=
          fun w hw => (Finset.mem_insert.1 hw).imp id fun h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
        have hbT : b ∉ insert (wop o a b) ((T.erase a).erase b) := fun q => by
          rcases Finset.mem_insert.1 q with e | e
          · exact hgb e.symm
          · exact Finset.ne_of_mem_erase e rfl
        have haT : a ∉ insert (wop o b a) ((T.erase a).erase b) := fun q => by
          rcases Finset.mem_insert.1 q with e | e
          · exact hga (by rw [wop_comm]; exact e.symm)
          · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase e) rfl
        have hT2 : ∀ w ∈ insert (wop o b a) ((T.erase a).erase b), w = wop o b a ∨ w ∈ T := by
          rw [wop_comm]; exact hT
        have hs := Live.sep k m _ h d hd
        have hs2 : Sep N G d (insert (wop o b a) ((T.erase a).erase b)) := by rw [wop_comm]; exact hs
        have nc : ¬ Conf N G d T a b := by
          rintro ⟨x, x', c1, c2, c3, c4, h5⟩
          have v1 := (crit_op ha hab hT hbT hs c2).2.2
          have v2 := (crit_op ha hab hT hbT hs c4).2.2
          have v3 := (crit_op hb (Ne.symm hab) hT2 haT hs2 c1).2.2
          have v4 := (crit_op hb (Ne.symm hab) hT2 haT hs2 c3).2.2
          rcases h5 with h | h
          · exact h (v1.trans v2.symm)
          · exact h (v3.trans v4.symm)
        refine ⟨by omega, _, ?_, col_lift (T' := insert (wop o a b) ((T.erase a).erase b)) (c := c)
          (fun w => if w = a ∨ w = b then wop o a b else w) (fun _ => 0) ?_ hB hc ?_ ?_⟩
        · intro w hw
          have hwg := hB (wop o a b) (Finset.mem_insert_self _ _)
          by_cases e : w = a ∨ w = b
          · simp only [ite_eq_left e, ite_true]; omega
          · rw [not_or] at e
            have hw' := hB w (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e.2, Finset.mem_erase.2 ⟨e.1, hw⟩⟩))
            simp only [ite_eq_right (not_or.2 e), ite_true]; omega
        · intro w hw _
          by_cases e : w = a ∨ w = b
          · simp only [ite_eq_left e]
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            rcases e with e | e
            · have := tr_op (N := N) hb (Ne.symm hab) hT2 haT hs2
              rw [wop_comm] at this
              rw [e]; exact this
            · rw [e]; exact tr_op ha hab hT hbT hs
          · simp only [ite_eq_right e]
            rw [not_or] at e
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e.2, Finset.mem_erase.2 ⟨e.1, hw⟩⟩),
              tr_same ha hb hT e.1 e.2⟩
        · intro x _ y _ _ _ hp
          exact absurd hp (by simp)
        · intro x hx y hy hxy _ _ he
          split_ifs at he with p q q
          · rcases p with p | p <;> rcases q with q | q
            · exact absurd (p.trans q.symm) hxy
            · rw [p, q]; exact nc
            · rw [p, q]; exact fun h => nc (conf_comm h)
            · exact absurd (p.trans q.symm) hxy
          · exact absurd (he ▸ hy) hg
          · exact absurd (he ▸ hx) hg
          · exact absurd he hxy
    · have hdt : d = true := by
        cases d
        · have := hd rfl; omega
        · rfl
      subst hdt
      have hga : 2 ^ N - 1 ^^^ a ≠ a := fun e => hg (by rw [e]; exact ha)
      have same : ∀ T', (∀ w ∈ T', w = 2 ^ N - 1 ^^^ a ∨ w ∈ T) → ∀ c, c ≠ a → Tr N G true T T' c c := by
        intro T' hT c hca
        refine ⟨false, fun x hx => ⟨?_, by simp⟩⟩
        obtain ⟨xN, y, yN, hxy, hgd, hn⟩ := hx
        refine ⟨xN, y, yN, hxy, hgd, fun w hw hwc => ?_⟩
        rcases hT w hw with e | e
        · have := hn a ha (Ne.symm hca)
          unfold Good at this ⊢
          rw [e, not_bit xN, not_bit yN, good_not]
          exact this
        · exact hn w e hwc
      rcases h with h | h
      · obtain ⟨hcd, c, hB, hc⟩ := ih m' _ h true (by simp)
        rw [Finset.card_insert_of_notMem hg] at hcd hB
        have hT : ∀ w ∈ insert (2 ^ N - 1 ^^^ a) T, w = 2 ^ N - 1 ^^^ a ∨ w ∈ T := fun w hw => Finset.mem_insert.1 hw
        refine ⟨by omega, _, ?_, col_lift (T' := insert (2 ^ N - 1 ^^^ a) T) (c := c) id
          (fun w => if w = a then 1 else 0) ?_ hB hc ?_ ?_⟩
        · intro w hw
          have hw' := hB w (Finset.mem_insert_of_mem hw)
          simp only [id]
          split_ifs <;> omega
        · intro w hw h0
          by_cases e1 : w = a
          · simp [e1] at h0
          · exact ⟨Finset.mem_insert_of_mem hw, same _ hT w e1⟩
        · intro x _ y _ hxy he hp
          split_ifs at he hp <;> first | omega | (subst_vars; exact hxy rfl)
        · intro x _ y _ hxy _ _ he
          exact absurd he hxy
      · obtain ⟨hcd, c, hB, hc⟩ := ih m' _ h true (by simp)
        have hg' : 2 ^ N - 1 ^^^ a ∉ T.erase a := fun q => hg (Finset.mem_of_mem_erase q)
        have hcard := Finset.card_erase_add_one ha
        rw [Finset.card_insert_of_notMem hg'] at hcd hB
        have hT : ∀ w ∈ insert (2 ^ N - 1 ^^^ a) (T.erase a), w = 2 ^ N - 1 ^^^ a ∨ w ∈ T :=
          fun w hw => (Finset.mem_insert.1 hw).imp id Finset.mem_of_mem_erase
        refine ⟨by omega, _, ?_, col_lift (T' := insert (2 ^ N - 1 ^^^ a) (T.erase a)) (c := c)
          (fun w => if w = a then 2 ^ N - 1 ^^^ a else w) (fun _ => 0) ?_ hB hc ?_ ?_⟩
        · intro w hw
          have hwg := hB (2 ^ N - 1 ^^^ a) (Finset.mem_insert_self _ _)
          by_cases e : w = a
          · simp only [ite_eq_left e, ite_true]; omega
          · have hw' := hB w (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hw⟩))
            simp only [ite_eq_right e, ite_true]; omega
        · intro w hw _
          by_cases e : w = a
          · simp only [ite_eq_left e]
            refine ⟨Finset.mem_insert_self _ _, true, fun x hx => ?_⟩
            rw [e] at hx ⊢
            obtain ⟨xN, y, yN, hxy, hgd, hn⟩ := hx
            refine ⟨⟨xN, y, yN, hxy, ?_, fun w hw hne => ?_⟩, by rw [not_bit xN]; simp⟩
            · unfold Good at hgd ⊢
              rw [not_bit xN, not_bit yN, good_not]
              exact hgd
            · rcases Finset.mem_insert.1 hw with q | q
              · exact absurd q hne
              · exact hn w (Finset.mem_of_mem_erase q) (Finset.ne_of_mem_erase q)
          · simp only [ite_eq_right e]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hw⟩), same _ hT w e⟩
        · intro x _ y _ _ _ hp
          exact absurd hp (by simp)
        · intro x hx y hy hxy _ _ he
          split_ifs at he with p q q
          · exact absurd (p.trans q.symm) hxy
          · exact absurd (he ▸ hy) hg
          · exact absurd (he ▸ hx) hg
          · exact absurd he hxy

theorem Live.ne {N G : ℕ} : ∀ {k m : ℕ} {T : Finset ℕ}, Live N G k m T → T.Nonempty
  | 0, _, _, h => by obtain ⟨_, rfl⟩ := h; exact Finset.singleton_nonempty _
  | _ + 1, _, _, h => by
    rcases h with ⟨_, rfl⟩ | ⟨_, a, ha, _⟩ | ⟨_, _, a, ha, _⟩
    · exact Finset.singleton_nonempty _
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩

/-- What a live set has to satisfy. -/
theorem Live.fit {N G k m : ℕ} {T : Finset ℕ} (h : Live N G k m T) :
    T.card ≤ k + 1 ∧ ((m = 0 ∧ Sep N G false T ∧ Col N G false T (k + 2 - T.card)) ∨
      (0 < m ∧ T.card ≤ k ∧ Sep N G true T ∧ Col N G true T (k + 1 - T.card))) := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨h1, h2⟩ := Live.col k 0 T h false (fun _ => rfl)
    exact ⟨by omega, Or.inl ⟨rfl, Live.sep k 0 T h false fun _ => rfl, h2⟩⟩
  · obtain ⟨h1, c, h2, h3⟩ := Live.col k m T h true (by simp)
    refine ⟨by omega, Or.inr ⟨by omega, by omega, Live.sep k m T h true (by simp), c, fun w hw => ?_, h3⟩⟩
    have := h2 w hw
    omega

/-! ### circuits as runs on words -/

def gw (O : ℕ) (W : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | GateOp.and => g.inputs.foldr (fun i s => W.getD i 0 &&& s) O
  | GateOp.not => O ^^^ (g.inputs.map fun i => W.getD i 0).headD 0
  | _ => g.inputs.foldr (fun i s => W.getD i 0 ||| s) 0

def run (O : ℕ) (gs : List Gate) (W : List ℕ) : List ℕ :=
  gs.foldl (fun W g => W ++ [gw O W g]) W

theorem gd (W : List ℕ) (i t : ℕ) :
    (W.map fun w => w.testBit t).getD i false = (W.getD i 0).testBit t := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp

theorem gw_bit {N t : ℕ} (ht : t < N) (W : List ℕ) (g : Gate) (h : g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    g.op.eval (g.inputs.map fun i => (W.map fun w => w.testBit t).getD i false)
      = (gw (2 ^ N - 1) W g).testBit t := by
  obtain ⟨op, is⟩ := g
  rcases h with h | h | h
  · simp only at h
    subst h
    simp only [GateOp.eval, gw]
    induction is with
    | nil => simp [Nat.testBit_two_pow_sub_one, ht]
    | cons i is ih =>
      simp only [List.map_cons, List.all_cons, List.foldr_cons, Nat.testBit_and, id]
      rw [ih, gd]
  · simp only at h
    subst h
    simp only [GateOp.eval, gw]
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.any_cons, List.foldr_cons, Nat.testBit_or, id]
      rw [ih, gd]
  · simp only at h
    subst h
    simp only [GateOp.eval, gw]
    cases is with
    | nil => simp [Nat.testBit_two_pow_sub_one, ht]
    | cons i is =>
      simp only [List.map_cons, List.headD_cons, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, decide_true,
        Bool.true_xor]
      rw [gd]

theorem run_bit {N t : ℕ} (ht : t < N) : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) →
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map fun w => w.testBit t)
      = (run (2 ^ N - 1) gs W).map fun w => w.testBit t
  | [], W, _ => rfl
  | g :: gs, W, h => by
    have e := gw_bit ht W g (h g (by simp))
    have ih := run_bit ht gs (W ++ [gw (2 ^ N - 1) W g]) (fun g hg => h g (by simp [hg]))
    simp only [List.foldl_cons, run] at ih ⊢
    rw [e, ← ih]
    simp

theorem getD_lt {N : ℕ} (W : List ℕ) (h : ∀ w ∈ W, w < 2 ^ N) (i : ℕ) : W.getD i 0 < 2 ^ N := by
  rw [List.getD_eq_getElem?_getD]
  cases e : W[i]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? e)

theorem getD_mem (W : List ℕ) (i : ℕ) (h : W.getD i 0 ≠ 0) : W.getD i 0 ∈ W := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases e : W[i]? with
  | none => simp [e] at h
  | some v => exact List.mem_of_getElem? e

theorem gw_lt {N : ℕ} (W : List ℕ) (h : ∀ w ∈ W, w < 2 ^ N) (g : Gate) : gw (2 ^ N - 1) W g < 2 ^ N := by
  have hp : 0 < 2 ^ N := Nat.two_pow_pos N
  have ha : ∀ is : List ℕ, is.foldr (fun i s => W.getD i 0 &&& s) (2 ^ N - 1) < 2 ^ N := by
    intro is
    induction is with
    | nil => simp only [List.foldr_nil]; omega
    | cons i is ih => exact Nat.and_lt_two_pow _ ih
  have ho : ∀ is : List ℕ, is.foldr (fun i s => W.getD i 0 ||| s) 0 < 2 ^ N := by
    intro is
    induction is with
    | nil => simpa using hp
    | cons i is ih => exact Nat.or_lt_two_pow (getD_lt W h i) ih
  have hn : ∀ is : List ℕ, 2 ^ N - 1 ^^^ (is.map fun i => W.getD i 0).headD 0 < 2 ^ N := by
    intro is
    apply Nat.xor_lt_two_pow (by omega)
    cases is with
    | nil => simpa using hp
    | cons i is => exact getD_lt W h i
  unfold gw
  split
  · exact ha _
  · exact hn _
  · exact ho _

theorem andO {N a : ℕ} (h : a < 2 ^ N) : a &&& (2 ^ N - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem orO {N a : ℕ} (h : a < 2 ^ N) : a ||| (2 ^ N - 1) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < N
  · simp [hj]
  · have : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

theorem notO {N a : ℕ} (h : a < 2 ^ N) (j : ℕ) : (2 ^ N - 1 ^^^ a).testBit j = (decide (j < N) && !a.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < N
  · simp [hj]
  · have : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

/-- A new word that is not constant comes from two different words that are not constant. -/
theorem gw_new {N : ℕ} (W : List ℕ) (hW : ∀ w ∈ W, w < 2 ^ N) (g : Gate)
    (h : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2)
    (hx : gw (2 ^ N - 1) W g ∉ W) (h0 : 0 < gw (2 ^ N - 1) W g) (h1 : gw (2 ^ N - 1) W g ≠ 2 ^ N - 1) :
    (∃ a b, a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ 0 < a ∧ 0 < b ∧ a ≠ 2 ^ N - 1 ∧ b ≠ 2 ^ N - 1 ∧
      (gw (2 ^ N - 1) W g = a &&& b ∨ gw (2 ^ N - 1) W g = a ||| b)) ∨
    (g.op = .not ∧ ∃ a, a ∈ W ∧ 0 < a ∧ a ≠ 2 ^ N - 1 ∧ gw (2 ^ N - 1) W g = 2 ^ N - 1 ^^^ a) := by
  by_cases hop : g.op = .not
  · right
    obtain ⟨op, is⟩ := g
    simp only at hop
    subst hop
    cases is with
    | nil => simp [gw] at h1
    | cons i is =>
      have e : gw (2 ^ N - 1) W ⟨GateOp.not, i :: is⟩ = 2 ^ N - 1 ^^^ W.getD i 0 := rfl
      rw [e] at h0 h1
      have a0 : W.getD i 0 ≠ 0 := by
        intro q
        rw [q, Nat.xor_zero] at h1
        exact h1 rfl
      have a1 : W.getD i 0 ≠ 2 ^ N - 1 := by
        intro q
        rw [q, Nat.xor_self] at h0
        omega
      exact ⟨rfl, _, getD_mem W i a0, by omega, a1, e⟩
  left
  replace h : g.op = .and ∨ g.op = .or := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hop
  obtain ⟨op, is⟩ := g
  simp only at h hl
  match is, hl with
  | [], _ =>
    rcases h with h | h <;> subst h
    · simp [gw] at h1
    · simp [gw] at h0
  | [i], _ =>
    have e : gw (2 ^ N - 1) W ⟨op, [i]⟩ = W.getD i 0 := by
      rcases h with h | h <;> subst h
      · simp only [gw, List.foldr_cons, List.foldr_nil]
        exact andO (getD_lt W hW i)
      · simp only [gw, List.foldr_cons, List.foldr_nil]
        exact Nat.or_zero _
    rw [e] at hx h0
    exact absurd (getD_mem W i (by omega)) hx
  | [i, j], _ =>
    have la := getD_lt W hW i
    have lb := getD_lt W hW j
    have e : gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = W.getD i 0 &&& W.getD j 0 ∨
        gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = W.getD i 0 ||| W.getD j 0 := by
      rcases h with h | h <;> subst h
      · left
        simp only [gw, List.foldr_cons, List.foldr_nil]
        rw [andO lb]
      · right
        simp only [gw, List.foldr_cons, List.foldr_nil]
        rw [Nat.or_zero]
    have ma := getD_mem W i
    have mb := getD_mem W j
    generalize W.getD i 0 = a at *
    generalize W.getD j 0 = b at *
    generalize gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = x at *
    have a0 : a ≠ 0 := by
      rintro rfl
      rcases e with e | e
      · rw [Nat.zero_and] at e; omega
      · rw [Nat.zero_or] at e; subst e; exact hx (mb (by omega))
    have b0 : b ≠ 0 := by
      rintro rfl
      rcases e with e | e
      · rw [Nat.and_zero] at e; omega
      · rw [Nat.or_zero] at e; subst e; exact hx (ma (by omega))
    have a1 : a ≠ 2 ^ N - 1 := by
      intro q
      rcases e with e | e
      · rw [q, Nat.and_comm, andO lb] at e; subst e; exact hx (mb b0)
      · rw [q, Nat.or_comm, orO lb] at e; exact h1 e
    have b1 : b ≠ 2 ^ N - 1 := by
      intro q
      rcases e with e | e
      · rw [q, andO la] at e; subst e; exact hx (ma a0)
      · rw [q, orO la] at e; exact h1 e
    have ab : a ≠ b := by
      intro q
      subst q
      rcases e with e | e
      · rw [Nat.and_self] at e; subst e; exact hx (ma a0)
      · rw [Nat.or_self] at e; subst e; exact hx (ma a0)
    exact ⟨a, b, ma a0, mb b0, ab, by omega, by omega, a1, b1, e⟩

/-- The live words of a circuit. -/
theorem live_of_run {N out G : ℕ} : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) → (∀ w ∈ W, w < 2 ^ N) →
    G = (run (2 ^ N - 1) gs W).getD out 0 → 0 < G → G ≠ 2 ^ N - 1 →
    ∃ (m : ℕ) (T : Finset ℕ), (∀ w ∈ T, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1) ∧ Live N G gs.length m T ∧
      ((∀ g ∈ gs, g.op ≠ .not) → m = 0)
  | [], W, _, _, hG, h0, h1 => by
    refine ⟨0, {G}, ?_, Live.leaf _, fun _ => rfl⟩
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    refine ⟨?_, h0, h1⟩
    have : w = W.getD out 0 := hG
    rw [this]
    exact getD_mem W out (by omega)
  | g :: gs, W, hg, hW, hG, h0, h1 => by
    obtain ⟨gop, glen⟩ := hg g (by simp)
    have hW' : ∀ w ∈ W ++ [gw (2 ^ N - 1) W g], w < 2 ^ N := by
      intro w hw
      rcases List.mem_append.1 hw with h | h
      · exact hW w h
      · rw [List.mem_singleton.1 h]; exact gw_lt W hW g
    obtain ⟨m, T, hT, hL, hm⟩ := live_of_run (out := out) gs (W ++ [gw (2 ^ N - 1) W g])
      (fun g h => hg g (by simp [h])) hW' hG h0 h1
    have hnew := gw_new W hW g gop glen
    generalize gw (2 ^ N - 1) W g = x at *
    by_cases hx : x ∈ W ∨ x ∉ T
    · refine ⟨m, T, ?_, hL.succ, fun h => hm fun g hg => h g (by simp [hg])⟩
      intro w hw
      obtain ⟨q, p, r⟩ := hT w hw
      refine ⟨?_, p, r⟩
      rcases List.mem_append.1 q with h | h
      · exact h
      · have e := List.mem_singleton.1 h
        subst e
        rcases hx with hx | hx
        · exact hx
        · exact absurd hw hx
    · rw [not_or, not_not] at hx
      obtain ⟨xW, xT⟩ := hx
      obtain ⟨_, x0, x1⟩ := hT x xT
      have hnew := hnew xW x0 x1
      have hp : insert x (T.erase x) = T := Finset.insert_erase xT
      have hR : ∀ w ∈ T.erase x, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1 := by
        intro w hw
        obtain ⟨q, p, r⟩ := hT w (Finset.mem_of_mem_erase hw)
        refine ⟨?_, p, r⟩
        rcases List.mem_append.1 q with h | h
        · exact h
        · exact absurd (List.mem_singleton.1 h) (Finset.ne_of_mem_erase hw)
      generalize T.erase x = R at *
      subst hp
      rcases hnew with ⟨a, b, aW, bW, ab, a0, b0, a1, b1, hop⟩ | ⟨hnot, a, aW, a0, a1, hop⟩
      · obtain ⟨o, hop⟩ : ∃ o, x = wop o a b := by
          rcases hop with h | h
          · exact ⟨true, h⟩
          · exact ⟨false, h⟩
        have hm' : (∀ g' ∈ g :: gs, g'.op ≠ .not) → m = 0 := fun h => hm fun g' hg' => h g' (by simp [hg'])
        have hTT : ∀ w ∈ insert a (insert b R), w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1 := by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact ⟨aW, a0, a1⟩
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact ⟨bW, b0, b1⟩
          · exact hR w hw
        have xn : x ∉ insert a (insert b R) := fun h => xW (hTT x h).1
        have ma : a ∈ insert a (insert b R) := by simp
        have mb : b ∈ insert a (insert b R) := by simp
        refine ⟨m, insert a (insert b R), hTT, Or.inr (Or.inl ?_), hm'⟩
        by_cases ha : a ∈ R
        · by_cases hb : b ∈ R
          · refine ⟨o, a, ma, b, mb, ab, hop ▸ xn, hop ▸ x0, hop ▸ x1, Or.inl ?_⟩
            rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha, ← hop]
            exact hL
          · refine ⟨o, a, ma, b, mb, ab, hop ▸ xn, hop ▸ x0, hop ▸ x1, Or.inr (Or.inl ?_)⟩
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha), Finset.erase_insert hb, ← hop]
            exact hL
        · rw [wop_comm] at hop
          by_cases hb : b ∈ R
          · refine ⟨o, b, mb, a, ma, Ne.symm ab, hop ▸ xn, hop ▸ x0, hop ▸ x1, Or.inr (Or.inl ?_)⟩
            rw [Finset.insert_eq_of_mem hb, Finset.erase_insert ha, ← hop]
            exact hL
          · refine ⟨o, b, mb, a, ma, Ne.symm ab, hop ▸ xn, hop ▸ x0, hop ▸ x1, Or.inr (Or.inr ?_)⟩
            rw [Finset.insert_comm, Finset.erase_insert (by simp [ha, hb, Ne.symm ab]), Finset.erase_insert ha, ← hop]
            exact hL
      · refine ⟨m + 1, insert a R, ?_, Or.inr (Or.inr ⟨m, rfl, a, by simp, ?_, hop ▸ x0, ?_⟩), fun h => absurd hnot (h g (by simp))⟩
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact ⟨aW, a0, a1⟩
          · exact hR w hw
        · rw [← hop]
          intro h
          rcases Finset.mem_insert.1 h with rfl | h
          · exact xW aW
          · exact xW (hR x h).1
        · rw [← hop]
          by_cases ha : a ∈ R
          · left; rw [Finset.insert_eq_of_mem ha]; exact hL
          · right; rw [Finset.erase_insert ha]; exact hL

/-! ### permuted points -/

/-- The word map `P` permutes the points and keeps the goal. -/
def IsPerm (N G : ℕ) (P : ℕ → ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, (∀ j < N, σ j < N) ∧ (∀ i < N, ∃ j < N, σ j = i) ∧
    (∀ w j, (P w).testBit j = (decide (j < N) && w.testBit (σ j))) ∧ ∀ j < N, G.testBit (σ j) = G.testBit j

theorem bit_ge {N w j : ℕ} (h : w < 2 ^ N) (hj : ¬ j < N) : w.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem IsPerm.inj {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) {a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (e : P a = P b) : a = b := by
  obtain ⟨σ, _, hs, hP, _⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · obtain ⟨j, hj, rfl⟩ := hs i hi
    have := congrArg (fun w => w.testBit j) e
    simpa [hP, hj] using this
  · rw [bit_ge ha hi, bit_ge hb hi]

theorem IsPerm.lt {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) (w : ℕ) : P w < 2 ^ N := by
  obtain ⟨σ, _, _, hP, _⟩ := h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [hP]
  simp [show ¬ i < N by omega]

theorem IsPerm.wop {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) (o : Bool) (a b : ℕ) :
    P (wop o a b) = wop o (P a) (P b) := by
  obtain ⟨σ, _, _, hP, _⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hP, wop_bit, wop_bit, hP, hP]
  cases decide (i < N) <;> cases o <;> simp [op]

theorem IsPerm.not {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) (a : ℕ) :
    P (2 ^ N - 1 ^^^ a) = 2 ^ N - 1 ^^^ P a := by
  obtain ⟨σ, hs, _, hP, _⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · rw [hP, not_bit (hs i hi), not_bit hi, hP]; simp [hi]
  · have e1 : (P (2 ^ N - 1 ^^^ a)).testBit i = false := by rw [hP]; simp [hi]
    have e2 : (P a).testBit i = false := by rw [hP]; simp [hi]
    rw [e1, Nat.testBit_xor, e2, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem IsPerm.zero {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) : P 0 = 0 := by
  obtain ⟨σ, _, _, hP, _⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hP]; simp

theorem IsPerm.goal {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) (hG : G < 2 ^ N) : P G = G := by
  obtain ⟨σ, _, _, hP, hg⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hP]
  by_cases hi : i < N
  · simp [hi, hg i hi]
  · rw [bit_ge hG hi]; simp [hi]

theorem IsPerm.full {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) : P (2 ^ N - 1) = 2 ^ N - 1 := by
  have := h.not 0
  rwa [h.zero, Nat.xor_zero] at this

theorem IsPerm.erase {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) {T : Finset ℕ} (hT : ∀ w ∈ T, w < 2 ^ N) {a : ℕ}
    (ha : a < 2 ^ N) : (T.erase a).image P = (T.image P).erase (P a) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    exact ⟨fun e => h1 (h.inj (hT v h2) ha e), v, h2, rfl⟩
  · rintro ⟨h1, v, h2, rfl⟩
    exact ⟨v, ⟨fun e => h1 (by rw [e]), h2⟩, rfl⟩

theorem IsPerm.notMem {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) {T : Finset ℕ} (hT : ∀ w ∈ T, w < 2 ^ N) {a : ℕ}
    (ha : a < 2 ^ N) (hn : a ∉ T) : P a ∉ T.image P := by
  rw [Finset.mem_image]
  rintro ⟨v, hv, e⟩
  exact hn (h.inj (hT v hv) ha e ▸ hv)

theorem xor_lt {N a : ℕ} (ha : a < 2 ^ N) : 2 ^ N - 1 ^^^ a < 2 ^ N := by
  have := Nat.two_pow_pos N
  exact Nat.xor_lt_two_pow (by omega) ha

theorem Live.perm {N G : ℕ} {P : ℕ → ℕ} (h : IsPerm N G P) (hG : G < 2 ^ N) : ∀ (k m : ℕ) (T : Finset ℕ),
    (∀ w ∈ T, w < 2 ^ N) → Live N G k m T → Live N G k m (T.image P) := by
  intro k
  induction k with
  | zero =>
    rintro m T _ ⟨rfl, rfl⟩
    rw [Finset.image_singleton, h.goal hG]
    exact Live.leaf 0
  | succ k ih =>
    intro m T hT hL
    rcases hL with ⟨rfl, rfl⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, h1, hL⟩ | ⟨m', hm, a, ha, hg, h0, hL⟩
    · rw [Finset.image_singleton, h.goal hG]
      exact Live.leaf _
    · have la := hT a ha
      have lb := hT b hb
      have lg := wop_lt o la lb
      refine Or.inr (Or.inl ⟨o, P a, Finset.mem_image_of_mem P ha, P b, Finset.mem_image_of_mem P hb,
        fun e => hab (h.inj la lb e), ?_, ?_, ?_, ?_⟩)
      · rw [← h.wop]; exact h.notMem hT lg hg
      · rw [← h.wop, Nat.pos_iff_ne_zero]
        intro e
        rw [← h.zero] at e
        have := h.inj lg (Nat.two_pow_pos N) e
        omega
      · rw [← h.wop]
        intro e
        rw [← h.full] at e
        exact h1 (h.inj lg (by have := Nat.two_pow_pos N; omega) e)
      · rw [← h.wop]
        have hE : ∀ w ∈ T.erase a, w < 2 ^ N := fun w hw => hT w (Finset.mem_of_mem_erase hw)
        rcases hL with hL | hL | hL
        · left
          have := ih m _ (fun w hw => by
            rcases Finset.mem_insert.1 hw with e | e
            · rw [e]; exact lg
            · exact hT w e) hL
          rwa [Finset.image_insert] at this
        · right; left
          have := ih m _ (fun w hw => by
            rcases Finset.mem_insert.1 hw with e | e
            · rw [e]; exact lg
            · exact hT w (Finset.mem_of_mem_erase e)) hL
          rwa [Finset.image_insert, h.erase hT lb] at this
        · right; right
          have := ih m _ (fun w hw => by
            rcases Finset.mem_insert.1 hw with e | e
            · rw [e]; exact lg
            · exact hE w (Finset.mem_of_mem_erase e)) hL
          rwa [Finset.image_insert, h.erase hE lb, h.erase hT la] at this
    · have la := hT a ha
      have lg := xor_lt la
      refine Or.inr (Or.inr ⟨m', hm, P a, Finset.mem_image_of_mem P ha, ?_, ?_, ?_⟩)
      · rw [← h.not]; exact h.notMem hT lg hg
      · rw [← h.not, Nat.pos_iff_ne_zero]
        intro e
        rw [← h.zero] at e
        have := h.inj lg (Nat.two_pow_pos N) e
        omega
      · rw [← h.not]
        rcases hL with hL | hL
        · left
          have := ih m' _ (fun w hw => by
            rcases Finset.mem_insert.1 hw with e | e
            · rw [e]; exact lg
            · exact hT w e) hL
          rwa [Finset.image_insert] at this
        · right
          have := ih m' _ (fun w hw => by
            rcases Finset.mem_insert.1 hw with e | e
            · rw [e]; exact lg
            · exact hT w (Finset.mem_of_mem_erase e)) hL
          rwa [Finset.image_insert, h.erase hT la] at this

/-! ### the numbers of this row -/

def NT : Bool := false
def GG : ℕ := 0x1298
def B2 : ℕ := 714
def FF : ℕ := 0x3e001f000f8007c003e001f000f8007dfffe001f000fbfffc003effff000f8007dfffeffff000f8007c003e001f000f8007c003e001f000f8007c003effff000f8007dfffe001f7fff8007c003effff7fff8007c003e001f
def FP : ℕ := 0x1fffe000000003fffc0000ffff000000001fffeffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def E0 : ℕ := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def MM : ℕ := 0x1fffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff
def HD : ℕ := 0x100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000
def HM : ℕ := 0x20001000080004000200010000800040002000100008000400020001000080004000200010000800040002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def FD : ℕ := 0x1f000f8007c003e001f000f8007c003effff000f8007dfffe001f7fff8007c003effff7fff8007c003e001f
def FM : ℕ := 0x3e001f000f8007c003e001f000f8007dfffe001f000fbfffc003effff000f8007dfffeffff000f8007c003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def OU : ℕ := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def IXN : ℕ := 0x28502826708eb88d0c7cc896c254281c25a82734c8d4ca236220fa28c5082281bdc7131734920d951cb288136924a385268b07043e8a3450f284609a604938ec1357472e6d91444045901bd4748506a45ea41a704c8a30900e61da25d27273571831e520860524e809a917ce1252126731a759464088149ca307b9ac5a928398a418820a5294a5294a5294a5294a4e739ce739ce739ce739ce5294a5294a5294a5294a518c6318c6318c6318c6318421084210842108421083def7bdef7bdef7bdef7bdce739ce739ce739ce739cd6b5ad6b5ad6b5ad6b5ad6318c6318c6318c6318c62d6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a529494a5294a5294a5294a5294210842108421084210841ce739ce739ce739ce739cc6318c6318c6318c6318c5294a5294a5294a5294a52108421084210842108420c6318c6318c6318c6318c4210842108421084210841084210842108421084210000000000000000000005294a5294a5294a5294a52739ce739ce739ce739ce7294a5294a5294a5294a528c6318c6318c6318c6318c210842108421084210841ef7bdef7bdef7bdef7bdee739ce739ce739ce739ce6b5ad6b5ad6b5ad6b5ad6b18c6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a4a5294a5294a5294a5294a108421084210842108420e739ce739ce739ce739ce6318c6318c6318c6318c6294a5294a5294a5294a5290842108421084210842106318c6318c6318c6318c6210842108421084210842084210842108421084210800000000000000000000294a5294a5294a5189390739ce739ce739ce6c49c8394a5294a5294a52624e41c6318c6318c6318b12720e108421084210841893906f7bdef7bdef7bdec49c83739ce739ce739ce624e41b5ad6b5ad6b5ad6b12720d949ca307b9ab520c51040b5ad6b5ad6b5ad6c49c835294a5294a5294a624e41a6939460f7356a418a20810842108421084218939067a4e5183dcd5a90628820318c6318c6318c6624e4194a5294a5294a52b12720c949ca307b9ab520c510403a4e5183dcd5a90628820108421084210842624e41842108421084210b12720c0000000000000018939074a5294a5294a528c49c839ce739ce739ce73624e41ca5294a5294a529312720e318c6318c6318c5893907084210842108420c49c837bdef7bdef7bdef624e41b9ce739ce739ce7312720dad6b5ad6b5ad6b5893906ca4e5183dcd5a906288205ad6b5ad6b5ad6b624e41a94a5294a5294a5312720d349ca307b9ab520c51040842108421084210c49c833d2728c1ee6ad4831441018c6318c6318c63312720ca5294a5294a52958939064a4e5183dcd5a906288201d2728c1ee6ad48314410084210842108421312720c210842108421085893906000000000000000c49c83
/-- The point whose value is bit `i` of a long number. -/
def ix (i : ℕ) : ℕ := Nat.mod (Nat.mod (Nat.shiftRight IXN (Nat.mul 5 i)) 32) 21
def CC : List ℕ := [0x80000400000400002000001000008000002000010000002000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000200000000000040000000100000000000020001000000003ffc00000000000000000000000000000000000000100000000000020000000080000000000010000800000001ffe0, 0x2000002000080000004000400000004000800000080000800002000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000040000000000008000000020000000000004000200007ff800000000000000000000000000000000000000000020000000000004000000010000000000002000100003ffc00000, 0x40001000000080040000000080200000001000400000040000400000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000800000000000100000000400000000000080004fff000000000000000000000000000000000000000000000004000000000000800000002000000000000400027ff8000000000, 0x400000100080000002002000000800010000020000020000080000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe00000000000000002000100008000400020001000080004000000010000800000002000000008000400010000000080004000200010000800040002000100008000400020000000080004000000010000000040002000080000000400020001, 0x200020000004004000001000100000040000800000100001000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc000000000000000000004000200010000800040002000100008000000020001000000004000000010000a00000000000100008000400020001000080004000200010000800040000000100008000000020000000080005000000000000800040002, 0x100000800001000008000008000040000020000100000040000200000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000001000000000000200000000800007ff800010000800000000000000000000000000000000000000000000000000800000000000100000000400003ffc0000800040000000000000, 0x1000000800200000001008000000001040000000040100000040000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000020000000000004000000010fff000000002000100000000000000000000000000000000000000000000000000100000000000020000000087ff800000001000080000000000000, 0x20000100000100000800000200001000004000020001000008000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000008000400020001000080004000200010000000040002000000009000000020001000000000000200010000800040002000100008000400020001000080000000200010000000048000000100008000000000001000080004, 0x20000004010000000082000000002080000000100400000100000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000400000000000083ffc00020000000000004000200000000000000000000000000000000000000000000000000200000000000041ffe00010000000000002000100000000000000, 0x100008000008000200004000000800800000040020000020000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff8000000000000000000000000000000000000000010000800040002000100008000400020000000080004400000010000000040002000000000000400020001000080004000200010000800040002000100000000400022000000080000000200010000000000002000100008, 0x40000040004000000100100000000201000000008008000004000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000800000fff000100000000400000000000080004000000000000000000000000000000000000000000000000004000007ff80008000000020000000000004000200000000000000, 0x100008000000201000000000240000000008200000008000800000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000101ffe00000002000000008000000000001000080000000000000000000000000000000000000000000000000080fff000000010000000040000000000008000400000000000000, 0x100000080004000004000010002000000800400000400010000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000020001000080004000200010000800042000000100008000000020000000080004000000000000800040002000100008000400020001000080004000210000000800040000000100000000400020000000000004000200010, 0x800100000010080000000410000000020400000020002000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800200000000000040000000100000000000020001000000000000000000000000000000000000000000003ffc00100000000000020000000080000000000010000800000000000000, 0x80002000000200200000000408000000010080000008000400000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff000000040000000000008000000020000000000004000200000000000000000000000000000000000000007ff8000000200000000000040000000100000000000020001000000000000000, 0x80000010040000000410000000402000000200080000080000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe00000000000800000000000100000000400000000000080004000000000000000000000000000000000000fff00000000000400000000000080000000200000000000040002000000000000000, 0x40000200002000010002000010001000008000200001000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc00000000000000100000000000020000000080000000000010000800000000000000000000000000000001ffe000000000000000800000000000100000000400000000000080004000000000000000, 0x800000200200000008040000004004000001000100000200000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800000000000000000020000000000004000000010000000000002000100000000000000000000000000003ffc0000000000000000001000000000000200000000800000000000100008000000000000000, 0x200040000008020000008008000004001000001000040000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff000000000000000000000004000000000000800000002000000000000400020000000000000000000000007ff800000000000000000000002000000000000400000001000000000000200010000000000000000, 0x400040000010010000008002000002000200000400008000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe00000000000000000000000000080000000000010000000040000000000008000400000000000000000000fff0000000000000000000000000004000000000000800000002000000000000400020000000000000000, 0x20000100000800004000020000100000800004000020000100000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc00000000000000000000000000000010000000000002000000008000000000001000080000000000000001ffe00000000000000000000000000000008000000000001000000004000000000000800040000000000000000]
def SH : List ℕ := [1428, 1449, 1470, 1491, 1512, 1533, 1554, 1575, 1596, 1617]
def BX : List ℕ := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]

/-! ### the checker

  A word `w` is kept as one long number `sp w`: for every point the value at the point and at the points where the goal is the
  other value, and the values at the points moved by the automorphisms of the graph. -/

noncomputable def fc {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

theorem fc_eq {α : Type} (n : ℕ) (k : ℕ → α) : fc n k = k n := by cases n <;> rfl

abbrev It := ℕ × ℕ

noncomputable def spf (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun c _ ih w => fc (Nat.div w 2) fun v =>
    bif Nat.beq (Nat.mod w 2) 1 then Nat.lor c (ih v) else ih v) l

/-- The pairs (point, point of the other kind) that a word tells apart: in any way, and as the goal does. -/
def Sx (u : ℕ) : ℕ :=
  Nat.land (Nat.land (Nat.xor u (Nat.shiftRight u B2)) FF) (Nat.lor (Nat.xor u FP) E0)

noncomputable def cov (l : List It) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor p.2 ih) l

noncomputable def len (l : List It) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

noncomputable def rv (l : List It) : List It → List It :=
  List.rec (motive := fun _ => List It → List It) (fun s => s) (fun p _ ih s => ih (p :: s)) l

/-- The pairs told apart twice. -/
noncomputable def tw (l : List It) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ o2 => o2) (fun p _ ih o1 o2 =>
    fc (Nat.lor o2 (Nat.land o1 p.2)) fun x => fc (Nat.lor o1 p.2) fun y => ih y x) l

/-- For every word its critical points and its values. -/
noncomputable def its (o2 hm : ℕ) (l : List It) : (List It → Bool) → Bool :=
  List.rec (motive := fun _ => (List It → Bool) → Bool) (fun k => k []) (fun p _ ih k =>
    fc (Nat.land (Nat.add (Nat.xor p.2 (Nat.land p.2 o2)) MM) hm) fun r => fc (Nat.shiftRight p.1 B2) fun v =>
      ih fun t => k ((r, v) :: t)) l

noncomputable def nc (D v : ℕ) : Bool :=
  fc (Nat.land D v) fun E => bif Nat.beq E 0 then false else bif Nat.beq E D then false else true

noncomputable def cf (p q : It) : Bool :=
  fc (Nat.land p.1 q.1) fun D => bif nc D p.2 then true else nc D q.2

noncomputable def fits (p : It) (c : List It) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun q _ ih => bif cf p q then false else ih) c

noncomputable def col (e2 e3 : Bool) (l : List It) : List It → List It → List It → Bool :=
  List.rec (motive := fun _ => List It → List It → List It → Bool) (fun _ _ _ => true) (fun p _ ih c1 c2 c3 =>
    bif (bif fits p c1 then ih (p :: c1) c2 c3 else false) then true else
    bif (bif e2 then (bif fits p c2 then ih c1 (p :: c2) c3 else false) else false) then true else
    bif e3 then (bif fits p c3 then ih c1 c2 (p :: c3) else false) else false) l

noncomputable def colr (C o2 hm : ℕ) (l : List It) : Bool :=
  bif Nat.ble 4 C then true else its o2 hm l fun t => col (Nat.ble 2 C) (Nat.ble 3 C) t [] [] []

noncomputable def viab (s cv : ℕ) (l : List It) : Bool :=
  fc (tw l 0 0) fun o2 => bif (bif Nat.beq (Nat.land cv FM) FM then colr (Nat.succ s) o2 HM l else false) then true else
    bif NT then (bif Nat.ble 1 s then colr s o2 HD l else false) else false

noncomputable def tmem (t : BinaryTree ℕ) : ℕ → Bool :=
  BinaryTree.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun c _ _ l r x => bif Nat.beq x c then true else bif Nat.ble x c then l x else r x) t

noncomputable def tall (p : ℕ → Bool) (t : BinaryTree ℕ) : Bool :=
  BinaryTree.rec (motive := fun _ => Bool) true (fun c _ _ l r => bif p c then (bif l then r else false) else false) t

noncomputable def ins (g : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [g] (fun x l ih => bif Nat.ble g x then g :: x :: l else x :: ih) l

noncomputable def enc (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add (Nat.mul ih 2097152) w) l

/-- The words moved by an automorphism, in order. -/
noncomputable def srt (sh : ℕ) (l : List It) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc) (fun p _ ih acc =>
    fc (Nat.mod (Nat.shiftRight p.1 sh) 2097152) fun x => ih (ins x acc)) l

noncomputable def look (t : BinaryTree ℕ) (l : List It) (SH : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun sh _ ih =>
    bif fc (enc (srt sh l [])) fun x => tmem t x then true else ih) SH

def nd (s : ℕ) : ℕ := bif (bif NT then Nat.ble 1 s else false) then FD else FM

/-- A new state fails a condition or is in the next table. -/
noncomputable def edge (t : BinaryTree ℕ) (s n cv : ℕ) (l : List It) : Bool :=
  bif Nat.beq (Nat.land cv n) n then (bif viab s cv l then look t l SH else true) else true

noncomputable def has (g : ℕ) (l : List It) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ ih => bif Nat.beq g p.1 then true else ih) l

noncomputable def one (t : BinaryTree ℕ) (l : List It) (e2 e4 : Bool) (s1 s2 s4 n1 n2 n4 : ℕ) (a b : It) (R : List It)
    (c0 g : ℕ) : Bool :=
  bif (bif Nat.beq g 0 then true else bif Nat.beq g OU then true else has g l) then true else
  fc (Sx g) fun s => fc (Nat.lor c0 s) fun c =>
    bif edge t s1 n1 c ((g, s) :: R) then
      (bif e2 then
        (bif edge t s2 n2 (Nat.lor c a.2) ((g, s) :: a :: R) then
          (bif edge t s2 n2 (Nat.lor c b.2) ((g, s) :: b :: R) then
            (bif e4 then edge t s4 n4 (Nat.lor (Nat.lor c a.2) b.2) ((g, s) :: a :: b :: R) else true)
          else false) else false)
      else true)
    else false

noncomputable def cell (t : BinaryTree ℕ) (l : List It) (e2 e4 : Bool) (s1 s2 s4 n1 n2 n4 : ℕ) (a b : It) (R : List It) :
    Bool :=
  fc (cov R) fun c0 => bif fc (Nat.land a.1 b.1) fun g => one t l e2 e4 s1 s2 s4 n1 n2 n4 a b R c0 g then
    fc (Nat.lor a.1 b.1) fun g => one t l e2 e4 s1 s2 s4 n1 n2 n4 a b R c0 g else false

noncomputable def ngt (t : BinaryTree ℕ) (l : List It) (e4 : Bool) (s2 s4 n2 n4 : ℕ) (a : It) (R : List It) : Bool :=
  fc (Nat.xor OU a.1) fun g => bif has g l then true else fc (Sx g) fun s => fc (Nat.lor (cov R) s) fun c =>
    bif edge t s2 n2 c ((g, s) :: R) then
      (bif e4 then edge t s4 n4 (Nat.lor c a.2) ((g, s) :: a :: R) else true) else false

noncomputable def inn (f : It → It → List It → Bool) (a : It) (x : List It) : List It → Bool :=
  List.rec (motive := fun _ => List It → Bool) (fun _ => true) (fun b r ih left =>
    bif f a b (rv left r) then ih (b :: left) else false) x

noncomputable def prs (f : It → It → List It → Bool) (x : List It) : List It → Bool :=
  List.rec (motive := fun _ => List It → Bool) (fun _ => true) (fun a r ih left =>
    bif inn f a r left then ih (a :: left) else false) x

noncomputable def sgl (f : It → List It → Bool) (x : List It) : List It → Bool :=
  List.rec (motive := fun _ => List It → Bool) (fun _ => true) (fun a r ih left =>
    bif f a (rv left r) then ih (a :: left) else false) x

/-- All next states of a state with `k + 1` gates left are in the table `t`. -/
noncomputable def chk (t : BinaryTree ℕ) (k : ℕ) (l : List It) : Bool :=
  fc (len l) fun n => bif Nat.ble n 1 then false else bif Nat.ble n (k + 2) then
    (fc (Nat.sub (k + 2) n) fun s1 => fc (Nat.sub (k + 1) n) fun s2 => fc (Nat.sub k n) fun s4 =>
      bif prs (cell t l (Nat.ble n (k + 1)) (Nat.ble n k) s1 s2 s4 (nd s1) (nd s2) (nd s4)) l [] then
        (bif (bif NT then Nat.ble n (k + 1) else false) then
          sgl (ngt t l (Nat.ble n k) s2 s4 (nd s2) (nd s4)) l [] else true) else false) else true

noncomputable def unp (f : ℕ) : ℕ → (List It → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → (List It → Bool) → Bool) (fun _ k => k [])
    (fun _ ih x k => bif Nat.beq x 0 then k [] else
      fc (spf CC (Nat.mod x 2097152)) fun u => fc (Sx u) fun s => fc (Nat.div x 2097152) fun y =>
        ih y fun l => k ((u, s) :: l)) f

noncomputable def lay (t' : BinaryTree ℕ) (k : ℕ) (t : BinaryTree ℕ) : Bool :=
  tall (fun x => unp (k + 2) x (chk t' k)) t

noncomputable def ini (t : BinaryTree ℕ) (K : ℕ) (B : List ℕ) : List It → Bool :=
  List.rec (motive := fun _ => List It → Bool)
    (fun l => fc (Nat.sub (K + 1) (len l)) fun s => edge t s (nd s) (cov l) l)
    (fun w _ ih l => fc (spf CC w) fun u => fc (Sx u) fun s => bif ih ((u, s) :: l) then ih l else false) B

/-! ### the checker is sound -/

def spx : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, w => spx n w ||| (bif w.testBit (ix n) then 2 ^ n else 0)

theorem spx_bit (w i : ℕ) : ∀ n, (spx n w).testBit i = (decide (i < n) && w.testBit (ix i))
  | 0 => by simp [spx]
  | n + 1 => by
    rw [spx, Nat.testBit_or, spx_bit w i n]
    by_cases h : i = n
    · subst h
      cases h1 : w.testBit (ix i) <;> simp [Nat.testBit_two_pow_self]
    · have e : (bif w.testBit (ix n) then 2 ^ n else 0).testBit i = false := by
        cases w.testBit (ix n)
        · simp
        · rw [cond_true, Nat.testBit_two_pow_of_ne (Ne.symm h)]
      rw [e, Bool.or_false]
      have : decide (i < n) = decide (i < n + 1) := by
        congr 1
        apply propext
        omega
      rw [this]

def sp (w : ℕ) : ℕ := spx 1638 w

/-- The set of the values of `f` below `n`. -/
noncomputable def orf (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.lor ih (Nat.pow 2 (f i))) n

theorem orf_bit (f : ℕ → ℕ) (b : ℕ) : ∀ n, (orf f n).testBit b = true ↔ ∃ i < n, f i = b
  | 0 => by
    have : orf f 0 = 0 := rfl
    simp [this]
  | n + 1 => by
    have e : orf f (n + 1) = orf f n ||| 2 ^ f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, orf_bit f b n, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hn : i = n
      · exact Or.inr (hn ▸ h)
      · exact Or.inl ⟨i, by omega, h⟩

noncomputable def CCN : ℕ := orf (fun i => Nat.add (Nat.mul 1638 (ix i)) i) 1638

theorem hCC : CC = (List.range 21).map fun j => Nat.mod (Nat.shiftRight CCN (Nat.mul 1638 j)) (Nat.pow 2 1638) := by
  decide +kernel
theorem hIX2 : orf ix 1638 = 2 ^ 21 - 1 := by decide +kernel
theorem hOU : OU = 2 ^ 1638 - 1 := by decide +kernel

theorem ix_lt (i : ℕ) : ix i < 21 := Nat.mod_lt _ (by norm_num)

theorem sp_bit (w i : ℕ) : (sp w).testBit i = (decide (i < 1638) && w.testBit (ix i)) := spx_bit w i _

theorem CC_bit {j : ℕ} (hj : j < 21) (i : ℕ) : (CC.getD j 0).testBit i = true ↔ i < 1638 ∧ ix i = j := by
  rw [hCC, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map, List.getElem_range]
  have e : (Nat.mod (Nat.shiftRight CCN (Nat.mul 1638 j)) (Nat.pow 2 1638)).testBit i =
      (decide (i < 1638) && CCN.testBit (1638 * j + i)) := by
    show ((CCN >>> (1638 * j)) % 2 ^ 1638).testBit i = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [e, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hi => ?_
  rw [CCN, orf_bit]
  constructor
  · rintro ⟨q, hq, h⟩
    have h' : 1638 * ix q + q = 1638 * j + i := h
    have : ix q = j := by omega
    rw [this] at h'
    have : q = i := by omega
    rwa [← this]
  · intro h
    exact ⟨i, hi, by show 1638 * ix i + i = _; rw [h]⟩

theorem spf_bit : ∀ (l : List ℕ) (w i : ℕ),
    (spf l w).testBit i = true ↔ ∃ j < l.length, w.testBit j = true ∧ (l.getD j 0).testBit i = true
  | [], w, i => by
    have : spf [] w = 0 := rfl
    simp [this]
  | c :: l, w, i => by
    have e : spf (c :: l) w = bif Nat.beq (w % 2) 1 then c ||| spf l (w / 2) else spf l (w / 2) := by
      show fc (Nat.div w 2) (fun v => bif Nat.beq (Nat.mod w 2) 1 then Nat.lor c (spf l v) else spf l v) = _
      rw [fc_eq]
      rfl
    have ih := spf_bit l (w / 2) i
    have h0 : w.testBit 0 = Nat.beq (w % 2) 1 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> rfl
    have tail : (∃ j < (c :: l).length, w.testBit j = true ∧ ((c :: l).getD j 0).testBit i = true) ↔
        (w.testBit 0 = true ∧ c.testBit i = true) ∨
          ∃ j < l.length, (w / 2).testBit j = true ∧ (l.getD j 0).testBit i = true := by
      constructor
      · rintro ⟨j, hj, h1, h2⟩
        cases j with
        | zero => exact Or.inl ⟨h1, by simpa using h2⟩
        | succ j =>
          right
          refine ⟨j, by simpa using hj, ?_, by simpa using h2⟩
          rw [Nat.testBit_succ] at h1
          exact h1
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact ⟨0, by simp, h1, by simpa using h2⟩
        · exact ⟨j + 1, by simpa using hj, by rw [Nat.testBit_succ]; exact h1, by simpa using h2⟩
    rw [tail, e, h0, ← ih]
    cases Nat.beq (w % 2) 1 <;> simp

theorem spf_eq {w : ℕ} (hw : w < 2 ^ 21) : spf CC w = sp w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hl : CC.length = 21 := by rw [hCC]; simp
  rw [Bool.eq_iff_iff, spf_bit, sp_bit, hl, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    obtain ⟨h3, h4⟩ := (CC_bit hj i).1 h2
    exact ⟨h3, h4 ▸ h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ix i, ix_lt i, h2, (CC_bit (ix_lt i) i).2 ⟨h1, rfl⟩⟩

theorem sp_lt (w : ℕ) : sp w < 2 ^ 1638 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [sp_bit]
  simp [show ¬ i < 1638 by omega]

theorem sp_inj {a b : ℕ} (ha : a < 2 ^ 21) (hb : b < 2 ^ 21) (e : sp a = sp b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 21
  · have h : (orf ix 1638).testBit j = true := by
      rw [hIX2, Nat.testBit_two_pow_sub_one]
      simpa using hj
    obtain ⟨i, hi, q⟩ := (orf_bit _ _ _).1 h
    have := congrArg (fun w => w.testBit i) e
    simp only [sp_bit, q] at this
    simpa [hi] using this
  · rw [bit_ge ha hj, bit_ge hb hj]

theorem sp_op (o : Bool) (a b : ℕ) : sp (wop o a b) = wop o (sp a) (sp b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sp_bit, wop_bit, wop_bit, sp_bit, sp_bit]
  cases decide (i < 1638) <;> cases o <;> simp [op]

theorem sp_not (a : ℕ) : sp (2 ^ 21 - 1 ^^^ a) = Nat.xor OU (sp a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (Nat.xor OU (sp a)).testBit i = Bool.xor (OU.testBit i) ((sp a).testBit i) := Nat.testBit_xor ..
  rw [e, sp_bit, sp_bit, not_bit (ix_lt i), hOU, Nat.testBit_two_pow_sub_one]
  cases decide (i < 1638) <;> simp

theorem sp_zero : sp 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sp_bit]; simp

theorem sp_full : sp (2 ^ 21 - 1) = OU := by
  have := sp_not 0
  rw [Nat.xor_zero, sp_zero] at this
  rw [this]
  exact Nat.xor_zero OU

/-- The point of a row of bit `i`. -/
def pt (i : ℕ) : ℕ := (i / 17) % 21

def hFchk (i : ℕ) : Bool :=
  Nat.beq (ix (i + 714)) (pt i) && (!FF.testBit i ||
    ((GG.testBit (ix i) == !GG.testBit (pt i)) && (E0.testBit i == Nat.blt i 357) &&
      (Nat.blt i 357 || (FP.testBit i == GG.testBit (pt i)))))

theorem hF0 : (List.range 714).all hFchk := by decide +kernel
theorem hF1 : FF < 2 ^ 714 := by decide +kernel
theorem hFD : FD &&& FF = FD ∧ FD < 2 ^ 357 := by decide +kernel
theorem hFM : FM &&& FF = FM ∧ FM % 2 ^ 357 = 0 := by decide +kernel
theorem hB2 : B2 = 714 := by decide +kernel
theorem hGG : GG < 2 ^ 21 ∧ 0 < GG ∧ GG ≠ 2 ^ 21 - 1 := by decide +kernel

theorem pt_lt (i : ℕ) : pt i < 21 := Nat.mod_lt _ (by norm_num)

theorem FF_lt {i : ℕ} (h : FF.testBit i = true) : i < 714 := by
  by_contra hn
  rw [bit_ge hF1 hn] at h
  exact Bool.false_ne_true h

theorem hV {i : ℕ} (hi : i < 714) : ix (i + 714) = pt i := by
  have := List.all_eq_true.1 hF0 i (List.mem_range.2 hi)
  unfold hFchk at this
  rw [Bool.and_eq_true] at this
  exact Nat.eq_of_beq_eq_true this.1

theorem hF {i : ℕ} (h : FF.testBit i = true) : GG.testBit (ix i) = (!GG.testBit (pt i)) ∧
    E0.testBit i = decide (i < 357) ∧ (¬ i < 357 → FP.testBit i = GG.testBit (pt i)) := by
  have hi := FF_lt h
  have := List.all_eq_true.1 hF0 i (List.mem_range.2 hi)
  unfold hFchk at this
  rw [h] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨_, ⟨h1, h2⟩, h3⟩ := this
  have hb : Nat.blt i 357 = decide (i < 357) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
  rw [hb] at h2 h3
  refine ⟨h1, h2, fun hn => ?_⟩
  rcases h3 with h3 | h3
  · exact absurd (of_decide_eq_true h3) hn
  · exact h3

theorem Sx_bit (w i : ℕ) : (Sx (sp w)).testBit i =
    (FF.testBit i && good (decide (i < 357)) (w.testBit (pt i)) (w.testBit (ix i)) (GG.testBit (pt i))) := by
  have e : (Sx (sp w)).testBit i = ((Bool.xor ((sp w).testBit i) ((sp w).testBit (i + 714)) && FF.testBit i) &&
      (Bool.xor ((sp w).testBit i) (FP.testBit i) || E0.testBit i)) := by
    show (((sp w ^^^ (sp w >>> B2)) &&& FF) &&& ((sp w ^^^ FP) ||| E0)).testBit i = _
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight, hB2,
      Nat.add_comm]
  rw [e]
  cases h : FF.testBit i with
  | false => simp
  | true =>
    have hi := FF_lt h
    obtain ⟨h1, h2, h3⟩ := hF h
    rw [sp_bit, sp_bit, hV hi, h2]
    have l1 : i < 1638 := by omega
    have l2 : i + 714 < 1638 := by omega
    rw [decide_eq_true l1, decide_eq_true l2]
    by_cases hn : i < 357
    · simp only [hn, decide_true, Bool.true_and, Bool.and_true, Bool.or_true, good, cond_true]
      exact Bool.xor_comm _ _
    · rw [h3 hn]
      simp only [hn, decide_false, Bool.true_and, Bool.and_true, Bool.or_false, good, cond_false]
      cases w.testBit (pt i) <;> cases w.testBit (ix i) <;> cases GG.testBit (pt i) <;> rfl

/-- The item of a word. -/
def it (w : ℕ) : It := (sp w, Sx (sp w))

theorem cov_cons (p : It) (l : List It) : cov (p :: l) = p.2 ||| cov l := rfl

theorem cov_bit (i : ℕ) : ∀ L : List ℕ, (cov (L.map it)).testBit i = L.any fun w => (it w).2.testBit i
  | [] => by show (0 : ℕ).testBit i = false; simp
  | w :: L => by rw [List.map_cons, cov_cons, Nat.testBit_or, cov_bit i L, List.any_cons]

theorem len_eq : ∀ l : List It, len l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_eq l)

theorem rv_eq : ∀ l r : List It, rv l r = l.reverse ++ r
  | [], _ => rfl
  | p :: l, r => by
    show rv l (p :: r) = _
    rw [rv_eq l (p :: r)]; simp

theorem tw_cons (p : It) (l : List It) (o1 o2 : ℕ) : tw (p :: l) o1 o2 = tw l (o1 ||| p.2) (o2 ||| (o1 &&& p.2)) := by
  show fc (Nat.lor o2 (Nat.land o1 p.2)) (fun x => fc (Nat.lor o1 p.2) fun y => tw l y x) = _
  rw [fc_eq, fc_eq]
  rfl

theorem tw_o2 (i : ℕ) : ∀ (l : List It) (o1 o2 : ℕ), o2.testBit i = true → (tw l o1 o2).testBit i = true
  | [], _, _, h => h
  | p :: l, o1, o2, h => by
    rw [tw_cons]
    exact tw_o2 i l _ _ (by rw [Nat.testBit_or, h]; rfl)

theorem tw_o1 (i : ℕ) : ∀ (l : List It) (o1 o2 : ℕ), o1.testBit i = true → ∀ p ∈ l, p.2.testBit i = true →
    (tw l o1 o2).testBit i = true
  | [], _, _, _, _, hp, _ => absurd hp List.not_mem_nil
  | q :: l, o1, o2, h, p, hp, hb => by
    rw [tw_cons]
    rcases List.mem_cons.1 hp with e | e
    · exact tw_o2 i l _ _ (by rw [Nat.testBit_or, Nat.testBit_and, h, ← e, hb]; simp)
    · exact tw_o1 i l _ _ (by rw [Nat.testBit_or, h]; rfl) p e hb

theorem tw_two (i : ℕ) : ∀ (L : List ℕ) (o1 o2 : ℕ), ∀ v ∈ L, ∀ c ∈ L, v ≠ c → (it v).2.testBit i = true →
    (it c).2.testBit i = true → (tw (L.map it) o1 o2).testBit i = true
  | [], _, _, _, hv, _, _, _, _, _ => absurd hv List.not_mem_nil
  | x :: L, o1, o2, v, hv, c, hc, hne, h1, h2 => by
    rw [List.map_cons, tw_cons]
    rcases List.mem_cons.1 hv with e | e
    · rcases List.mem_cons.1 hc with f | f
      · exact absurd (e.trans f.symm) hne
      · refine tw_o1 i _ _ _ ?_ (it c) (List.mem_map_of_mem f) h2
        rw [Nat.testBit_or, ← e, h1]; simp
    · rcases List.mem_cons.1 hc with f | f
      · refine tw_o1 i _ _ _ ?_ (it v) (List.mem_map_of_mem e) h1
        rw [Nat.testBit_or, ← f, h2]; simp
      · exact tw_two i L _ _ v e c f hne h1 h2

/-- Row facts: no carry leaves a row. -/
def hMchk (r : ℕ) : Bool :=
  Nat.blt (2 * (MM % 2 ^ (17 * r))) (2 ^ (17 * r)) && Nat.beq (MM / 2 ^ (17 * r) % 2 ^ 17) (2 ^ (17 - 1) - 1)

theorem hM0 : (List.range 42).all hMchk := by decide +kernel

def hHchk (i : ℕ) : Bool :=
  (!HD.testBit i || (Nat.blt i 357 && Nat.beq (i % 17) (17 - 1))) &&
    (!HM.testBit i || (Nat.ble 357 i && Nat.beq (i % 17) (17 - 1)))

theorem hH0 : (List.range 714).all hHchk := by decide +kernel
theorem hH1 : HD < 2 ^ 714 ∧ HM < 2 ^ 714 := by decide +kernel
theorem hFMM : FF &&& MM = FF := by decide +kernel

theorem row_flag {X r : ℕ} (hr : r < 42) (hX : X &&& MM = X)
    (h : (X + MM).testBit (17 * r + (17 - 1)) = true) : ∃ c < 17, X.testBit (17 * r + c) = true := by
  have hM := List.all_eq_true.1 hM0 r (List.mem_range.2 hr)
  unfold hMchk at hM
  rw [Bool.and_eq_true] at hM
  have h1 := Nat.blt_eq.mp hM.1
  have h2 := Nat.eq_of_beq_eq_true hM.2
  by_contra hn
  push_neg at hn
  have hlow : X % 2 ^ (17 * r) ≤ MM % 2 ^ (17 * r) := by
    have e : X % 2 ^ (17 * r) = (X % 2 ^ (17 * r)) &&& (MM % 2 ^ (17 * r)) := by
      conv_lhs => rw [← hX]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
      cases decide (i < 17 * r) <;> simp
    rw [e]
    exact Nat.and_le_right
  have hdiv : (X + MM) / 2 ^ (17 * r) = X / 2 ^ (17 * r) + MM / 2 ^ (17 * r) := by
    rw [Nat.add_div (Nat.two_pow_pos _)]
    rw [ite_eq_right (by omega)]
    rfl
  have hrow : X / 2 ^ (17 * r) % 2 ^ 17 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases hi : i < 17
    · have := hn i hi
      rw [Nat.add_comm] at this
      simpa [hi] using this
    · simp [hi]
  have hs : (X + MM) / 2 ^ (17 * r) % 2 ^ 17 = 2 ^ (17 - 1) - 1 := by
    rw [hdiv, Nat.add_mod, hrow, h2, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by norm_num)
  have hb : ((X + MM) / 2 ^ (17 * r) % 2 ^ 17).testBit (17 - 1) = true := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rw [Nat.add_comm (17 - 1)]
    rw [h]
    decide
  rw [hs] at hb
  exact absurd hb (by decide)

/-- The critical points and the values of a word. -/
def itw (o2 hm w : ℕ) : It := (((it w).2 ^^^ ((it w).2 &&& o2)) + MM &&& hm, sp w >>> B2)

theorem its_eq (o2 hm : ℕ) : ∀ (L : List ℕ) (k : List It → Bool), its o2 hm (L.map it) k = k (L.map (itw o2 hm))
  | [], _ => rfl
  | w :: L, k => by
    show fc (Nat.land (Nat.add (Nat.xor (it w).2 (Nat.land (it w).2 o2)) MM) hm) (fun r =>
      fc (Nat.shiftRight (it w).1 B2) fun v => its o2 hm (L.map it) fun t => k ((r, v) :: t)) = _
    rw [fc_eq, fc_eq]
    exact its_eq o2 hm L _

/-- What a set bit of the first entry says. -/
theorem itw_crit {L : List ℕ} {d : Bool} {hm w i : ℕ} (hw : w ∈ L) (hmd : hm = bif d then HD else HM)
    (h : (itw (tw (L.map it) 0 0) hm w).1.testBit i = true) :
    Crit 21 GG d L.toFinset w (pt i) ∧ (itw (tw (L.map it) 0 0) hm w).2.testBit i = w.testBit (pt i) := by
  have h' : (((it w).2 ^^^ ((it w).2 &&& tw (L.map it) 0 0)) + MM).testBit i = true ∧ hm.testBit i = true := by
    have : (itw (tw (L.map it) 0 0) hm w).1.testBit i =
        ((((it w).2 ^^^ ((it w).2 &&& tw (L.map it) 0 0)) + MM).testBit i && hm.testBit i) := Nat.testBit_and ..
    rw [this, Bool.and_eq_true] at h
    exact h
  obtain ⟨h1, h2⟩ := h'
  have hi : i < 714 := by
    by_contra hn
    rw [hmd] at h2
    cases d
    · rw [cond_false, bit_ge hH1.2 hn] at h2; exact Bool.false_ne_true h2
    · rw [cond_true, bit_ge hH1.1 hn] at h2; exact Bool.false_ne_true h2
  have hH := List.all_eq_true.1 hH0 i (List.mem_range.2 hi)
  unfold hHchk at hH
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hH
  have hmod : i % 17 = 17 - 1 ∧ (d = decide (i < 357)) := by
    rw [hmd] at h2
    cases d
    · rw [cond_false] at h2
      rcases hH.2 with q | q
      · rw [h2] at q; exact absurd q (by decide)
      · have := Nat.ble_eq.mp q.1
        exact ⟨Nat.eq_of_beq_eq_true q.2, (decide_eq_false (by omega)).symm⟩
    · rw [cond_true] at h2
      rcases hH.1 with q | q
      · rw [h2] at q; exact absurd q (by decide)
      · have := Nat.blt_eq.mp q.1
        exact ⟨Nat.eq_of_beq_eq_true q.2, (decide_eq_true this).symm⟩
  have hsplit : 17 * (i / 17) + (17 - 1) = i := by
    have := Nat.div_add_mod i 17
    omega
  have hr : i / 17 < 42 := by omega
  have hbitX : ∀ j, (((it w).2 ^^^ ((it w).2 &&& tw (L.map it) 0 0))).testBit j =
      ((it w).2.testBit j && !(tw (L.map it) 0 0).testBit j) := by
    intro j
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases (it w).2.testBit j <;> cases (tw (L.map it) 0 0).testBit j <;> rfl
  have hX : ((it w).2 ^^^ ((it w).2 &&& tw (L.map it) 0 0)) &&& MM = (it w).2 ^^^ ((it w).2 &&& tw (L.map it) 0 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, hbitX]
    cases hs : (it w).2.testBit j with
    | false => simp
    | true =>
      have e : (Sx (sp w)).testBit j = true := hs
      rw [Sx_bit, Bool.and_eq_true] at e
      have f := congrArg (fun x => x.testBit j) hFMM
      simp only [Nat.testBit_and, e.1, Bool.true_and] at f
      rw [f]; simp
  rw [← hsplit] at h1
  obtain ⟨c, hc, hb⟩ := row_flag hr hX h1
  rw [hbitX, Bool.and_eq_true] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hpt : pt (17 * (i / 17) + c) = pt i := by
    unfold pt
    rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hside : decide (17 * (i / 17) + c < 357) = d := by
    rw [hmod.2]
    congr 1
    apply propext
    constructor <;> intro q <;> omega
  have hb1' : (Sx (sp w)).testBit (17 * (i / 17) + c) = true := hb1
  rw [Sx_bit, Bool.and_eq_true, hpt, hside] at hb1'
  obtain ⟨hff, hgd⟩ := hb1'
  have hy := (hF hff).1
  rw [hpt] at hy
  refine ⟨⟨pt_lt i, ix (17 * (i / 17) + c), ix_lt _, hy, hgd, fun v hv hne hgv => ?_⟩, ?_⟩
  · have hvS : (it v).2.testBit (17 * (i / 17) + c) = true := by
      show (Sx (sp v)).testBit _ = true
      rw [Sx_bit, Bool.and_eq_true, hpt, hside]
      exact ⟨hff, hgv⟩
    rw [tw_two _ L 0 0 w hw v (List.mem_toFinset.1 hv) (Ne.symm hne) hb1 hvS] at hb2
    exact absurd hb2 (by decide)
  · show (sp w >>> B2).testBit i = _
    rw [Nat.testBit_shiftRight, hB2, Nat.add_comm, sp_bit, hV hi]
    simp [show i + 714 < 1638 by omega]

theorem nc_eq (D v : ℕ) : nc D v = !(Nat.beq (D &&& v) 0 || Nat.beq (D &&& v) D) := by
  unfold nc
  rw [fc_eq]
  show (bif Nat.beq (D &&& v) 0 then false else bif Nat.beq (D &&& v) D then false else true) = _
  cases Nat.beq (D &&& v) 0 <;> cases Nat.beq (D &&& v) D <;> rfl

theorem nc_true {D v : ℕ} (h : nc D v = true) :
    ∃ i j, D.testBit i = true ∧ D.testBit j = true ∧ v.testBit i ≠ v.testBit j := by
  rw [nc_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have h0 := Nat.ne_of_beq_eq_false h.1
  have h1 := Nat.ne_of_beq_eq_false h.2
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  have : ∃ j, D.testBit j = true ∧ v.testBit j = false := by
    by_contra hn
    push_neg at hn
    apply h1
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hd : D.testBit j with
    | false => rfl
    | true =>
      rw [Bool.eq_true_of_not_eq_false (hn j hd)]; rfl
  obtain ⟨j, hj, hv⟩ := this
  exact ⟨i, j, hi.1, hj, by rw [hi.2, hv]; decide⟩

theorem cf_conf {L : List ℕ} {d : Bool} {hm a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hmd : hm = bif d then HD else HM)
    (h : cf (itw (tw (L.map it) 0 0) hm a) (itw (tw (L.map it) 0 0) hm b) = true) : Conf 21 GG d L.toFinset a b := by
  have e : cf (itw (tw (L.map it) 0 0) hm a) (itw (tw (L.map it) 0 0) hm b) =
      (nc ((itw (tw (L.map it) 0 0) hm a).1 &&& (itw (tw (L.map it) 0 0) hm b).1) (itw (tw (L.map it) 0 0) hm a).2 ||
       nc ((itw (tw (L.map it) 0 0) hm a).1 &&& (itw (tw (L.map it) 0 0) hm b).1) (itw (tw (L.map it) 0 0) hm b).2) := by
    unfold cf
    rw [fc_eq]
    show (bif nc _ _ then true else nc _ _) = _
    cases nc _ _ <;> rfl
  rw [e, Bool.or_eq_true] at h
  have both : ∀ i, ((itw (tw (L.map it) 0 0) hm a).1 &&& (itw (tw (L.map it) 0 0) hm b).1).testBit i = true →
      (itw (tw (L.map it) 0 0) hm a).1.testBit i = true ∧ (itw (tw (L.map it) 0 0) hm b).1.testBit i = true := by
    intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi
  rcases h with h | h
  · obtain ⟨i, j, hi, hj, hv⟩ := nc_true h
    obtain ⟨p1, p2⟩ := itw_crit ha hmd (both i hi).1
    obtain ⟨q1, q2⟩ := itw_crit ha hmd (both j hj).1
    exact ⟨pt i, pt j, p1, (itw_crit hb hmd (both i hi).2).1, q1, (itw_crit hb hmd (both j hj).2).1,
      Or.inl (by rw [← p2, ← q2]; exact hv)⟩
  · obtain ⟨i, j, hi, hj, hv⟩ := nc_true h
    obtain ⟨p1, p2⟩ := itw_crit hb hmd (both i hi).2
    obtain ⟨q1, q2⟩ := itw_crit hb hmd (both j hj).2
    exact ⟨pt i, pt j, (itw_crit ha hmd (both i hi).1).1, p1, (itw_crit ha hmd (both j hj).1).1, q1,
      Or.inr (by rw [← p2, ← q2]; exact hv)⟩

theorem fits_of (p : It) : ∀ c : List It, (∀ q ∈ c, cf p q = false) → fits p c = true
  | [], _ => rfl
  | q :: c, h => by
    show (bif cf p q then false else fits p c) = true
    rw [h q (by simp), fits_of p c fun q hq => h q (by simp [hq])]
    rfl

/-- A colouring is found when there is one. -/
theorem col_of (f : ℕ → It) (κ : ℕ → ℕ) (C : ℕ) : ∀ (L C1 C2 C3 : List ℕ),
    (∀ w ∈ L, κ w < C ∧ κ w < 3) → (∀ w ∈ C1, κ w = 0) → (∀ w ∈ C2, κ w = 1) → (∀ w ∈ C3, κ w = 2) → L.Nodup →
    (∀ w ∈ L, w ∉ C1 ∧ w ∉ C2 ∧ w ∉ C3) →
    (∀ a b, (a ∈ L ∨ a ∈ C1 ∨ a ∈ C2 ∨ a ∈ C3) → (b ∈ L ∨ b ∈ C1 ∨ b ∈ C2 ∨ b ∈ C3) → a ≠ b → κ a = κ b →
      cf (f a) (f b) = false) →
    col (Nat.ble 2 C) (Nat.ble 3 C) (L.map f) (C1.map f) (C2.map f) (C3.map f) = true
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | w :: L, C1, C2, C3, hk, h1, h2, h3, hn, hd, hc => by
    have hn' := List.nodup_cons.1 hn
    have hkw := hk w (by simp)
    have hdw := hd w (by simp)
    show (bif (bif fits (f w) (C1.map f) then
        col (Nat.ble 2 C) (Nat.ble 3 C) (L.map f) (f w :: C1.map f) (C2.map f) (C3.map f) else false) then true else
      bif (bif Nat.ble 2 C then (bif fits (f w) (C2.map f) then
        col (Nat.ble 2 C) (Nat.ble 3 C) (L.map f) (C1.map f) (f w :: C2.map f) (C3.map f) else false) else false)
        then true else
      bif Nat.ble 3 C then (bif fits (f w) (C3.map f) then
        col (Nat.ble 2 C) (Nat.ble 3 C) (L.map f) (C1.map f) (C2.map f) (f w :: C3.map f) else false) else false) = true
    have fit : ∀ X : List ℕ, (∀ v ∈ X, κ v = κ w ∧ v ≠ w ∧ (v ∈ C1 ∨ v ∈ C2 ∨ v ∈ C3)) → fits (f w) (X.map f) = true := by
      intro X hX
      refine fits_of _ _ fun q hq => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
      obtain ⟨e1, e2, e3⟩ := hX v hv
      exact hc w v (by simp) (Or.inr e3) (Ne.symm e2) e1.symm
    have k3 : κ w = 0 ∨ κ w = 1 ∨ κ w = 2 := by omega
    rcases k3 with k | k | k
    · have e1 := fit C1 fun v hv => ⟨(h1 v hv).trans k.symm, fun q => hdw.1 (q ▸ hv), Or.inl hv⟩
      have e2 := col_of f κ C L (w :: C1) C2 C3 (fun v hv => hk v (by simp [hv]))
        (by intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exacts [k, h1 v hv]) h2 h3 hn'.2
        (by intro v hv
            have := hd v (by simp [hv])
            refine ⟨fun q => ?_, this.2⟩
            rcases List.mem_cons.1 q with rfl | q
            · exact hn'.1 hv
            · exact this.1 q)
        (by intro a b ha hb
            refine hc a b ?_ ?_
            · simp only [List.mem_cons] at ha ⊢; tauto
            · simp only [List.mem_cons] at hb ⊢; tauto)
      rw [List.map_cons] at e2
      rw [e1, e2]; rfl
    · have e1 := fit C2 fun v hv => ⟨(h2 v hv).trans k.symm, fun q => hdw.2.1 (q ▸ hv), Or.inr (Or.inl hv)⟩
      have e2 := col_of f κ C L C1 (w :: C2) C3 (fun v hv => hk v (by simp [hv])) h1
        (by intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exacts [k, h2 v hv]) h3 hn'.2
        (by intro v hv
            have := hd v (by simp [hv])
            refine ⟨this.1, fun q => ?_, this.2.2⟩
            rcases List.mem_cons.1 q with rfl | q
            · exact hn'.1 hv
            · exact this.2.1 q)
        (by intro a b ha hb
            refine hc a b ?_ ?_
            · simp only [List.mem_cons] at ha ⊢; tauto
            · simp only [List.mem_cons] at hb ⊢; tauto)
      rw [List.map_cons] at e2
      rw [e1, e2, show Nat.ble 2 C = true from Nat.ble_eq.mpr (by omega)]
      simp
    · have e1 := fit C3 fun v hv => ⟨(h3 v hv).trans k.symm, fun q => hdw.2.2 (q ▸ hv), Or.inr (Or.inr hv)⟩
      have e2 := col_of f κ C L C1 C2 (w :: C3) (fun v hv => hk v (by simp [hv])) h1 h2
        (by intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exacts [k, h3 v hv]) hn'.2
        (by intro v hv
            have := hd v (by simp [hv])
            refine ⟨this.1, this.2.1, fun q => ?_⟩
            rcases List.mem_cons.1 q with rfl | q
            · exact hn'.1 hv
            · exact this.2.2 q)
        (by intro a b ha hb
            refine hc a b ?_ ?_
            · simp only [List.mem_cons] at ha ⊢; tauto
            · simp only [List.mem_cons] at hb ⊢; tauto)
      rw [List.map_cons] at e2
      rw [e1, e2, show Nat.ble 3 C = true from Nat.ble_eq.mpr (by omega)]
      simp

theorem colr_of {L : List ℕ} {d : Bool} {hm C : ℕ} (hn : L.Nodup) (hmd : hm = bif d then HD else HM)
    (h : Col 21 GG d L.toFinset C) : colr C (tw (L.map it) 0 0) hm (L.map it) = true := by
  obtain ⟨κ, hk, hc⟩ := h
  show (bif Nat.ble 4 C then true else its _ _ _ _) = true
  rw [its_eq]
  cases h4 : Nat.ble 4 C with
  | true => rfl
  | false =>
    rw [cond_false]
    have hC : ¬ 4 ≤ C := fun q => by rw [Nat.ble_eq.mpr q] at h4; exact absurd h4 (by decide)
    refine col_of (itw (tw (L.map it) 0 0) hm) κ C L [] [] [] (fun w hw => ?_) (by simp) (by simp) (by simp) hn (by simp) ?_
    · have := hk w (List.mem_toFinset.2 hw)
      omega
    · intro a b ha hb hab hκ
      simp only [List.not_mem_nil, or_false] at ha hb
      rw [← Bool.not_eq_true]
      intro q
      exact hc a (List.mem_toFinset.2 ha) b (List.mem_toFinset.2 hb) hab hκ (cf_conf ha hb hmd q)

theorem cov_need {L : List ℕ} {d : Bool} {n cv : ℕ} (hcv : cv = cov (L.map it)) (hnd : n = bif d then FD else FM)
    (h : Sep 21 GG d L.toFinset) : Nat.beq (Nat.land cv n) n = true := by
  have : cv &&& n = n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : n.testBit i with
    | false => simp
    | true =>
      have hff : FF.testBit i = true := by
        rw [hnd] at hi
        cases d
        · have := congrArg (fun x => x.testBit i) hFM.1
          simp only [Nat.testBit_and] at this
          rw [cond_false] at hi
          rw [hi] at this; simpa using this
        · have := congrArg (fun x => x.testBit i) hFD.1
          simp only [Nat.testBit_and] at this
          rw [cond_true] at hi
          rw [hi] at this; simpa using this
      have hside : decide (i < 357) = d := by
        rw [hnd] at hi
        cases d
        · rw [cond_false] at hi
          rw [decide_eq_false_iff_not]
          intro q
          have := congrArg (fun x => x.testBit i) hFM.2
          simp only [Nat.testBit_mod_two_pow, hi, Nat.zero_testBit, q, decide_true, Bool.true_and] at this
          exact absurd this (by decide)
        · rw [cond_true] at hi
          rw [decide_eq_true_eq]
          by_contra q
          rw [bit_ge hFD.2 q] at hi
          exact Bool.false_ne_true hi
      obtain ⟨w, hw, hg⟩ := h (pt i) (pt_lt i) (ix i) (ix_lt i) (hF hff).1
      rw [hcv, cov_bit, Bool.and_true, List.any_eq_true]
      refine ⟨w, List.mem_toFinset.1 hw, ?_⟩
      show (Sx (sp w)).testBit i = true
      rw [Sx_bit, hff, hside]
      exact hg
  show Nat.beq (cv &&& n) n = true
  rw [this, Nat.beq_refl]

theorem viab_of {L : List ℕ} {s cv k m : ℕ} (hn : L.Nodup) (hcv : cv = cov (L.map it)) (hs : s + L.length = k + 1)
    (hm : m ≠ 0 → NT = true) (h : Live 21 GG k m L.toFinset) : viab s cv (L.map it) = true := by
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hn
  obtain ⟨h1, h2⟩ := h.fit
  rw [hcard] at h1 h2
  unfold viab
  rw [fc_eq]
  rcases h2 with ⟨_, hsep, hcol⟩ | ⟨hm0, hk, hsep, hcol⟩
  · have e1 := cov_need (n := FM) hcv (d := false) rfl hsep
    have e2 : colr (Nat.succ s) (tw (L.map it) 0 0) HM (L.map it) = true := by
      refine colr_of hn (d := false) rfl ?_
      rwa [show Nat.succ s = k + 2 - L.length by omega]
    show (bif (bif Nat.beq (Nat.land cv FM) FM then _ else false) then true else _) = true
    rw [e1, e2]; rfl
  · have e1 := hm (by omega)
    have e2 : Nat.ble 1 s = true := Nat.ble_eq.mpr (by omega)
    have e3 : colr s (tw (L.map it) 0 0) HD (L.map it) = true := by
      refine colr_of hn (d := true) rfl ?_
      rwa [show s = k + 1 - L.length by omega]
    show (bif _ then true else bif NT then (bif Nat.ble 1 s then _ else false) else false) = true
    rw [e1, e2, e3]
    simp

/-- Words that are not constant. -/
def Ok (L : List ℕ) : Prop := L.Nodup ∧ ∀ w ∈ L, 0 < w ∧ w < 2 ^ 21

/-- No state of the table has a circuit with `k` gates. -/
def Dead (k : ℕ) (t : BinaryTree ℕ) : Prop :=
  ∀ L, Ok L → tmem t (enc L) = true → ∀ m, (m ≠ 0 → NT = true) → ¬ Live 21 GG k m L.toFinset

theorem ins_perm (g : ℕ) : ∀ l : List ℕ, (ins g l).Perm (g :: l)
  | [] => List.Perm.refl _
  | x :: l => by
    show (bif Nat.ble g x then g :: x :: l else x :: ins g l).Perm _
    cases Nat.ble g x with
    | true => exact List.Perm.refl _
    | false => exact ((ins_perm g l).cons x).trans (List.Perm.swap g x l)

/-- The word moved by the automorphism kept at `sh`. -/
def mv (sh w : ℕ) : ℕ := (sp w >>> sh) % 2097152

theorem srt_perm (sh : ℕ) : ∀ (L acc : List ℕ), (srt sh (L.map it) acc).Perm (L.map (mv sh) ++ acc)
  | [], acc => List.Perm.refl _
  | w :: L, acc => by
    have e : srt sh (it w :: L.map it) acc = srt sh (L.map it) (ins (mv sh w) acc) := by
      show fc (mv sh w) (fun x => srt sh (L.map it) (ins x acc)) = _
      rw [fc_eq]
    rw [List.map_cons, e]
    refine (srt_perm sh L _).trans ?_
    rw [List.map_cons]
    exact ((ins_perm _ _).append_left _).trans List.perm_middle

theorem look_use {t : BinaryTree ℕ} {l : List It} : ∀ S : List ℕ, look t l S = true →
    ∃ sh ∈ S, tmem t (enc (srt sh l [])) = true
  | [], h => absurd h Bool.false_ne_true
  | sh :: S, h => by
    have h' : (bif fc (enc (srt sh l [])) (fun x => tmem t x) then true else look t l S) = true := h
    rw [fc_eq] at h'
    cases e : tmem t (enc (srt sh l [])) with
    | true => exact ⟨sh, by simp, e⟩
    | false =>
      rw [e, cond_false] at h'
      obtain ⟨x, hx, hy⟩ := look_use S h'
      exact ⟨x, by simp [hx], hy⟩

/-- The kept automorphisms are automorphisms. -/
noncomputable def hSHchk (sh : ℕ) : Bool :=
  Nat.ble (sh + 21) 1638 && ((List.range 21).all fun j => GG.testBit (ix (sh + j)) == GG.testBit j) &&
    Nat.beq (orf (fun j => ix (sh + j)) 21) 2097151

theorem hSH : SH.all hSHchk := by decide +kernel

theorem mv_perm {sh : ℕ} (h : sh ∈ SH) : IsPerm 21 GG (mv sh) := by
  have := List.all_eq_true.1 hSH sh h
  unfold hSHchk at this
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  have h1 := Nat.ble_eq.mp h1
  refine ⟨fun j => ix (sh + j), fun j _ => ix_lt _, fun i hi => ?_, fun w j => ?_, fun j hj => ?_⟩
  · have h : (orf (fun j => ix (sh + j)) 21).testBit i = true := by
      rw [Nat.eq_of_beq_eq_true h3, show (2097151 : ℕ) = 2 ^ 21 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
      simpa using hi
    exact (orf_bit _ _ _).1 h
  · unfold mv
    rw [show (2097152 : ℕ) = 2 ^ 21 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, sp_bit]
    by_cases hj : j < 21
    · simp [hj, show sh + j < 1638 by omega]
    · simp [hj]
  · have := List.all_eq_true.1 h2 j (List.mem_range.2 hj)
    simpa using this

theorem edge_use {t : BinaryTree ℕ} {k s cv : ℕ} {L : List ℕ} (hd : Dead k t) (hO : Ok L) (hs : s + L.length = k + 1)
    (hcv : cv = cov (L.map it)) (h : edge t s (nd s) cv (L.map it) = true) (m : ℕ) (hm : m ≠ 0 → NT = true) :
    ¬ Live 21 GG k m L.toFinset := by
  intro hL
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hO.1
  have e1 : Nat.beq (Nat.land cv (nd s)) (nd s) = true := by
    cases hq : (bif NT then Nat.ble 1 s else false) with
    | true => exact cov_need hcv (d := true) (by unfold nd; rw [hq]) (Live.sep k m _ hL true (by simp))
    | false =>
      refine cov_need hcv (d := false) (by unfold nd; rw [hq]) (Live.sep k m _ hL false fun _ => ?_)
      by_contra hm0
      rw [hm hm0, cond_true] at hq
      rcases hL.fit.2 with ⟨e, _⟩ | ⟨_, e, _⟩
      · exact hm0 e
      · rw [hcard] at e
        rw [Nat.ble_eq.mpr (show 1 ≤ s by omega)] at hq
        exact absurd hq (by decide)
  have e2 := viab_of hO.1 hcv hs hm hL
  have h' : (bif Nat.beq (Nat.land cv (nd s)) (nd s) then
    (bif viab s cv (L.map it) then look t (L.map it) SH else true) else true) = true := h
  rw [e1, e2, cond_true, cond_true] at h'
  obtain ⟨sh, hsh, hmem⟩ := look_use SH h'
  have hP := mv_perm hsh
  have hp : (srt sh (L.map it) []).Perm (L.map (mv sh)) := by
    have := srt_perm sh L []
    rwa [List.append_nil] at this
  have hlt : ∀ w ∈ L, w < 2 ^ 21 := fun w hw => (hO.2 w hw).2
  have hO' : Ok (srt sh (L.map it) []) := by
    refine ⟨hp.nodup_iff.2 (List.Nodup.map_on (fun a ha b hb e => hP.inj (hlt a ha) (hlt b hb) e) hO.1), fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hw)
    refine ⟨Nat.pos_of_ne_zero fun q => ?_, hP.lt v⟩
    rw [← hP.zero] at q
    have := hP.inj (hlt v hv) (by norm_num) q
    have := (hO.2 v hv).1
    omega
  refine hd _ hO' hmem m hm ?_
  have e3 : (srt sh (L.map it) []).toFinset = L.toFinset.image (mv sh) := by
    ext w
    rw [List.mem_toFinset, hp.mem_iff, List.mem_map, Finset.mem_image]
    simp only [List.mem_toFinset]
  rw [e3]
  exact Live.perm hP hGG.1 k m _ (fun w hw => hlt w (List.mem_toFinset.1 hw)) hL

theorem has_use (L : List ℕ) (g : ℕ) : has g (L.map it) = true → ∃ w ∈ L, g = sp w := by
  induction L with
  | nil => intro h; exact absurd h Bool.false_ne_true
  | cons w L ih =>
    intro h
    have h' : (bif Nat.beq g (sp w) then true else has g (L.map it)) = true := h
    cases e : Nat.beq g (sp w) with
    | true => exact ⟨w, by simp, Nat.eq_of_beq_eq_true e⟩
    | false =>
      rw [e, cond_false] at h'
      obtain ⟨v, hv, q⟩ := ih h'
      exact ⟨v, by simp [hv], q⟩

theorem bif_and {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem bif_imp {a b : Bool} (h : (bif a then b else true) = true) (ha : a = true) : b = true := by
  rw [ha] at h; exact h

/-- The four states that a gate on `a` and `b` can leave. -/
theorem one_use {t : BinaryTree ℕ} {k a b : ℕ} {L R : List ℕ} {o : Bool} {m : ℕ} (hd : Dead k t) (hO : Ok L)
    (hp : L.Perm (a :: b :: R)) (hlen : L.length ≤ k + 2)
    (h : one t (L.map it) (Nat.ble L.length (k + 1)) (Nat.ble L.length k) (Nat.sub (k + 2) L.length)
      (Nat.sub (k + 1) L.length) (Nat.sub k L.length) (nd (Nat.sub (k + 2) L.length)) (nd (Nat.sub (k + 1) L.length))
      (nd (Nat.sub k L.length)) (it a) (it b) (R.map it) (cov (R.map it)) (wop o (sp a) (sp b)) = true)
    (hm : m ≠ 0 → NT = true) (hg : wop o a b ∉ L) (h0 : 0 < wop o a b) (h1 : wop o a b ≠ 2 ^ 21 - 1) :
    ¬ Live 21 GG k m (insert (wop o a b) L.toFinset) ∧ ¬ Live 21 GG k m (insert (wop o a b) (L.toFinset.erase a)) ∧
      ¬ Live 21 GG k m (insert (wop o a b) (L.toFinset.erase b)) ∧
      ¬ Live 21 GG k m (insert (wop o a b) ((L.toFinset.erase a).erase b)) := by
  have hmem : ∀ w, w ∈ L ↔ w = a ∨ w = b ∨ w ∈ R := fun w => by rw [hp.mem_iff]; simp
  have hnd : (a :: b :: R).Nodup := hp.nodup_iff.1 hO.1
  obtain ⟨na, nbR⟩ := List.nodup_cons.1 hnd
  obtain ⟨nb, nR⟩ := List.nodup_cons.1 nbR
  have hab : a ≠ b := fun e => na (by simp [e])
  have haR : a ∉ R := fun e => na (by simp [e])
  have ha := (hmem a).2 (Or.inl rfl)
  have hb := (hmem b).2 (Or.inr (Or.inl rfl))
  have la := (hO.2 a ha).2
  have lb := (hO.2 b hb).2
  have lg := wop_lt o la lb
  have hll : L.length = R.length + 2 := by rw [hp.length_eq]; simp
  have gne : ∀ w ∈ L, wop o a b ≠ w := fun w hw e => hg (e ▸ hw)
  rw [← sp_op] at h
  generalize wop o a b = g at *
  have hbad : (bif Nat.beq (sp g) 0 then true else bif Nat.beq (sp g) OU then true else has (sp g) (L.map it)) = false := by
    rw [← Bool.not_eq_true]
    intro q
    cases e1 : Nat.beq (sp g) 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true e1
      rw [← sp_zero] at this
      have := sp_inj lg (by norm_num) this
      omega
    | false =>
      rw [e1, cond_false] at q
      cases e2 : Nat.beq (sp g) OU with
      | true =>
        have := Nat.eq_of_beq_eq_true e2
        rw [← sp_full] at this
        exact h1 (sp_inj lg (by norm_num) this)
      | false =>
        rw [e2, cond_false] at q
        obtain ⟨w, hw, e⟩ := has_use L _ q
        exact gne w hw (sp_inj lg (hO.2 w hw).2 e)
  have h' : (bif (bif Nat.beq (sp g) 0 then true else bif Nat.beq (sp g) OU then true else has (sp g) (L.map it)) then
      true else fc (Sx (sp g)) fun s => fc (Nat.lor (cov (R.map it)) s) fun c =>
        bif edge t (Nat.sub (k + 2) L.length) (nd (Nat.sub (k + 2) L.length)) c ((sp g, s) :: R.map it) then
          (bif Nat.ble L.length (k + 1) then
            (bif edge t (Nat.sub (k + 1) L.length) (nd (Nat.sub (k + 1) L.length)) (Nat.lor c (it a).2)
                ((sp g, s) :: it a :: R.map it) then
              (bif edge t (Nat.sub (k + 1) L.length) (nd (Nat.sub (k + 1) L.length)) (Nat.lor c (it b).2)
                  ((sp g, s) :: it b :: R.map it) then
                (bif Nat.ble L.length k then edge t (Nat.sub k L.length) (nd (Nat.sub k L.length))
                  (Nat.lor (Nat.lor c (it a).2) (it b).2) ((sp g, s) :: it a :: it b :: R.map it) else true)
              else false) else false)
          else true)
        else false) = true := h
  rw [hbad, cond_false, fc_eq, fc_eq] at h'
  obtain ⟨f1, h'⟩ := bif_and h'
  have hgR : g ∉ R := fun e => gne g ((hmem g).2 (Or.inr (Or.inr e))) rfl
  have hga := gne a ha
  have hgb := gne b hb
  have hOg : ∀ X : List ℕ, X.Nodup → (∀ w ∈ X, w ∈ L) → Ok (g :: X) := fun X hX hs =>
    ⟨List.nodup_cons.2 ⟨fun e => gne g (hs g e) rfl, hX⟩, fun w hw => by
      rcases List.mem_cons.1 hw with e | e
      · rw [e]; exact ⟨h0, lg⟩
      · exact hO.2 w (hs w e)⟩
  have hcardle : ∀ (T : Finset ℕ), Live 21 GG k m T → T.card ≤ k + 1 := fun T q => q.fit.1
  have cvx : ∀ X : List ℕ, (∀ i, (cov (X.map it)).testBit i = X.any fun w => (it w).2.testBit i) := fun X i => cov_bit i X
  have fs1 : insert g ((L.toFinset.erase a).erase b) = (g :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, hmem, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h2, h3 | h3 | h3⟩)
      · exact Or.inl h
      · exact absurd h3 h2
      · exact absurd h3 h1
      · exact Or.inr h3
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨fun e => nb (e ▸ h), fun e => haR (e ▸ h), Or.inr (Or.inr h)⟩
  have fs2 : insert g (L.toFinset.erase b) = (g :: a :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, hmem, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h3 | h3 | h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h3)
      · exact absurd h3 h1
      · exact Or.inr (Or.inr h3)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨fun e => hab (h.symm.trans e), Or.inl h⟩
      · exact Or.inr ⟨fun e => nb (e ▸ h), Or.inr (Or.inr h)⟩
  have fs3 : insert g (L.toFinset.erase a) = (g :: b :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, hmem, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h3 | h3 | h3⟩)
      · exact Or.inl h
      · exact absurd h3 h1
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨fun e => hab (e.symm.trans h), Or.inr (Or.inl h)⟩
      · exact Or.inr ⟨fun e => haR (e ▸ h), Or.inr (Or.inr h)⟩
  have fs4 : insert g L.toFinset = (g :: a :: b :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, List.mem_toFinset, hmem, List.mem_cons]
  have cardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hO.1
  have hgL : g ∉ L.toFinset := fun e => gne g (List.mem_toFinset.1 e) rfl
  have hgLa : g ∉ L.toFinset.erase a := fun e => hgL (Finset.mem_of_mem_erase e)
  have hgLb : g ∉ L.toFinset.erase b := fun e => hgL (Finset.mem_of_mem_erase e)
  have ca : (L.toFinset.erase a).card + 1 = L.length := by rw [Finset.card_erase_add_one (List.mem_toFinset.2 ha), cardL]
  have cb : (L.toFinset.erase b).card + 1 = L.length := by rw [Finset.card_erase_add_one (List.mem_toFinset.2 hb), cardL]
  have sub1 : Nat.sub (k + 2) L.length = k + 2 - L.length := rfl
  have sub2 : Nat.sub (k + 1) L.length = k + 1 - L.length := rfl
  have sub4 : Nat.sub k L.length = k - L.length := rfl
  have E1 : ¬ Live 21 GG k m (g :: R).toFinset := by
    refine edge_use hd (hOg R nR fun w hw => (hmem w).2 (Or.inr (Or.inr hw))) (s := Nat.sub (k + 2) L.length) ?_ ?_ f1 m hm
    · rw [sub1, List.length_cons]; omega
    · exact Nat.or_comm _ _
  have big2 : ¬ L.length ≤ k + 1 → ∀ T : Finset ℕ, T.card = L.length → ¬ Live 21 GG k m T := fun hn T hT q => by
    have := hcardle T q
    omega
  by_cases e2 : L.length ≤ k + 1
  · rw [Nat.ble_eq.mpr e2, cond_true] at h'
    obtain ⟨f2, h'⟩ := bif_and h'
    obtain ⟨f3, f4⟩ := bif_and h'
    have E2 : ¬ Live 21 GG k m (g :: a :: R).toFinset := by
      refine edge_use hd (hOg (a :: R) (List.nodup_cons.2 ⟨haR, nR⟩) fun w hw => (hmem w).2 (by
        rcases List.mem_cons.1 hw with q | q
        · exact Or.inl q
        · exact Or.inr (Or.inr q))) (s := Nat.sub (k + 1) L.length) ?_ ?_ f2 m hm
      · rw [sub2, List.length_cons, List.length_cons]; omega
      · show (cov (R.map it) ||| Sx (sp g)) ||| (it a).2 = Sx (sp g) ||| ((it a).2 ||| cov (R.map it))
        rw [Nat.or_comm (cov (R.map it)), Nat.or_assoc, Nat.or_comm (it a).2]
    have E3 : ¬ Live 21 GG k m (g :: b :: R).toFinset := by
      refine edge_use hd (hOg (b :: R) nbR fun w hw => (hmem w).2 (by
        rcases List.mem_cons.1 hw with q | q
        · exact Or.inr (Or.inl q)
        · exact Or.inr (Or.inr q))) (s := Nat.sub (k + 1) L.length) ?_ ?_ f3 m hm
      · rw [sub2, List.length_cons, List.length_cons]; omega
      · show (cov (R.map it) ||| Sx (sp g)) ||| (it b).2 = Sx (sp g) ||| ((it b).2 ||| cov (R.map it))
        rw [Nat.or_comm (cov (R.map it)), Nat.or_assoc, Nat.or_comm (it b).2]
    refine ⟨?_, by rw [fs3]; exact E3, by rw [fs2]; exact E2, by rw [fs1]; exact E1⟩
    by_cases e4 : L.length ≤ k
    · rw [Nat.ble_eq.mpr e4, cond_true] at f4
      rw [fs4]
      refine edge_use hd (hOg (a :: b :: R) hnd fun w hw => (hmem w).2 (by
        rcases List.mem_cons.1 hw with q | q
        · exact Or.inl q
        · exact Or.inr (by rcases List.mem_cons.1 q with q | q; exacts [Or.inl q, Or.inr q])))
        (s := Nat.sub k L.length) ?_ ?_ f4 m hm
      · rw [sub4, List.length_cons, List.length_cons, List.length_cons]; omega
      · show ((cov (R.map it) ||| Sx (sp g)) ||| (it a).2) ||| (it b).2 =
          Sx (sp g) ||| ((it a).2 ||| ((it b).2 ||| cov (R.map it)))
        rw [Nat.or_comm (cov (R.map it)), Nat.or_assoc, Nat.or_assoc, Nat.or_comm (cov (R.map it)), Nat.or_assoc]
    · intro q
      have := hcardle _ q
      rw [Finset.card_insert_of_notMem hgL, cardL] at this
      omega
  · refine ⟨fun q => ?_, big2 e2 _ ?_, big2 e2 _ ?_, by rw [fs1]; exact E1⟩
    · have := hcardle _ q
      rw [Finset.card_insert_of_notMem hgL, cardL] at this
      omega
    · rw [Finset.card_insert_of_notMem hgLa, ca]
    · rw [Finset.card_insert_of_notMem hgLb, cb]

theorem ngt_use {t : BinaryTree ℕ} {k a : ℕ} {L R : List ℕ} {m : ℕ} (hd : Dead k t) (hO : Ok L)
    (hp : L.Perm (a :: R)) (hlen : L.length ≤ k + 1)
    (h : ngt t (L.map it) (Nat.ble L.length k) (Nat.sub (k + 1) L.length) (Nat.sub k L.length)
      (nd (Nat.sub (k + 1) L.length)) (nd (Nat.sub k L.length)) (it a) (R.map it) = true)
    (hm : m ≠ 0 → NT = true) (hg : 2 ^ 21 - 1 ^^^ a ∉ L) (h0 : 0 < 2 ^ 21 - 1 ^^^ a) :
    ¬ Live 21 GG k m (insert (2 ^ 21 - 1 ^^^ a) L.toFinset) ∧
      ¬ Live 21 GG k m (insert (2 ^ 21 - 1 ^^^ a) (L.toFinset.erase a)) := by
  have hmem : ∀ w, w ∈ L ↔ w = a ∨ w ∈ R := fun w => by rw [hp.mem_iff]; simp
  have hnd : (a :: R).Nodup := hp.nodup_iff.1 hO.1
  obtain ⟨na, nR⟩ := List.nodup_cons.1 hnd
  have ha := (hmem a).2 (Or.inl rfl)
  have la := (hO.2 a ha).2
  have lg := xor_lt la
  have hll : L.length = R.length + 1 := by rw [hp.length_eq]; simp
  have gne : ∀ w ∈ L, 2 ^ 21 - 1 ^^^ a ≠ w := fun w hw e => hg (e ▸ hw)
  have h2 : fc (Nat.xor OU (sp a)) (fun g => bif has g (L.map it) then true else fc (Sx g) fun s =>
      fc (Nat.lor (cov (R.map it)) s) fun c =>
        bif edge t (Nat.sub (k + 1) L.length) (nd (Nat.sub (k + 1) L.length)) c ((g, s) :: R.map it) then
          (bif Nat.ble L.length k then edge t (Nat.sub k L.length) (nd (Nat.sub k L.length)) (Nat.lor c (it a).2)
            ((g, s) :: it a :: R.map it) else true) else false) = true := h
  rw [fc_eq, ← sp_not] at h2
  generalize 2 ^ 21 - 1 ^^^ a = g at *
  have hbad : has (sp g) (L.map it) = false := by
    rw [← Bool.not_eq_true]
    intro q
    obtain ⟨w, hw, e⟩ := has_use L _ q
    exact gne w hw (sp_inj lg (hO.2 w hw).2 e)
  rw [hbad, cond_false, fc_eq, fc_eq] at h2
  obtain ⟨f1, f2⟩ := bif_and h2
  have hOg : ∀ X : List ℕ, X.Nodup → (∀ w ∈ X, w ∈ L) → Ok (g :: X) := fun X hX hs =>
    ⟨List.nodup_cons.2 ⟨fun e => gne g (hs g e) rfl, hX⟩, fun w hw => by
      rcases List.mem_cons.1 hw with e | e
      · rw [e]; exact ⟨h0, lg⟩
      · exact hO.2 w (hs w e)⟩
  have fs1 : insert g (L.toFinset.erase a) = (g :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, hmem, List.mem_cons]
    constructor
    · rintro (h | ⟨h1, h3 | h3⟩)
      · exact Or.inl h
      · exact absurd h3 h1
      · exact Or.inr h3
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨fun e => na (e ▸ h), Or.inr h⟩
  have fs2 : insert g L.toFinset = (g :: a :: R).toFinset := by
    ext w
    simp only [Finset.mem_insert, List.mem_toFinset, hmem, List.mem_cons]
  have cardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hO.1
  have hgL : g ∉ L.toFinset := fun e => gne g (List.mem_toFinset.1 e) rfl
  have sub2 : Nat.sub (k + 1) L.length = k + 1 - L.length := rfl
  have sub4 : Nat.sub k L.length = k - L.length := rfl
  constructor
  · by_cases e4 : L.length ≤ k
    · rw [Nat.ble_eq.mpr e4, cond_true] at f2
      rw [fs2]
      refine edge_use hd (hOg (a :: R) hnd fun w hw => (hmem w).2 (List.mem_cons.1 hw))
        (s := Nat.sub k L.length) ?_ ?_ f2 m hm
      · rw [sub4, List.length_cons, List.length_cons]; omega
      · show (cov (R.map it) ||| Sx (sp g)) ||| (it a).2 = Sx (sp g) ||| ((it a).2 ||| cov (R.map it))
        rw [Nat.or_comm (cov (R.map it)), Nat.or_assoc, Nat.or_comm (it a).2]
    · intro q
      have := q.fit.1
      rw [Finset.card_insert_of_notMem hgL, cardL] at this
      omega
  · rw [fs1]
    refine edge_use hd (hOg R nR fun w hw => (hmem w).2 (Or.inr hw)) (s := Nat.sub (k + 1) L.length) ?_ ?_ f1 m hm
    · rw [sub2, List.length_cons]; omega
    · exact Nat.or_comm _ _

theorem inn_use {f : It → It → List It → Bool} {a : ℕ} : ∀ (X Y : List ℕ), inn f (it a) (X.map it) (Y.map it) = true →
    ∀ b ∈ X, ∃ R : List ℕ, f (it a) (it b) (R.map it) = true ∧ (X ++ Y).Perm (b :: R)
  | [], _, _, _, hb => absurd hb List.not_mem_nil
  | x :: X, Y, h, b, hb => by
    have h' : (bif f (it a) (it x) (rv (Y.map it) (X.map it)) then inn f (it a) (X.map it) (it x :: Y.map it) else false)
      = true := h
    obtain ⟨h1, h2⟩ := bif_and h'
    rcases List.mem_cons.1 hb with e | e
    · refine ⟨Y.reverse ++ X, ?_, ?_⟩
      · rw [rv_eq, ← List.map_reverse, ← List.map_append] at h1
        rw [e]; exact h1
      · rw [e, List.cons_append]
        exact List.Perm.cons x (List.perm_append_comm.trans ((List.reverse_perm Y).symm.append_right X))
    · obtain ⟨R, r1, r2⟩ := inn_use X (x :: Y) h2 b e
      refine ⟨R, r1, ?_⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans r2

theorem prs_use {f : It → It → List It → Bool} : ∀ (X Y : List ℕ), prs f (X.map it) (Y.map it) = true → X.Nodup →
    ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ R : List ℕ, (f (it a) (it b) (R.map it) = true ∧ (X ++ Y).Perm (a :: b :: R)) ∨
      (f (it b) (it a) (R.map it) = true ∧ (X ++ Y).Perm (b :: a :: R))
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: X, Y, h, hn, a, ha, b, hb, hab => by
    have h' : (bif inn f (it x) (X.map it) (Y.map it) then prs f (X.map it) (it x :: Y.map it) else false) = true := h
    obtain ⟨h1, h2⟩ := bif_and h'
    rcases List.mem_cons.1 ha with e | e
    · rcases List.mem_cons.1 hb with q | q
      · exact absurd (e.trans q.symm) hab
      · obtain ⟨R, r1, r2⟩ := inn_use X Y h1 b q
        exact ⟨R, Or.inl ⟨e ▸ r1, by rw [List.cons_append, e]; exact r2.cons x⟩⟩
    · rcases List.mem_cons.1 hb with q | q
      · obtain ⟨R, r1, r2⟩ := inn_use X Y h1 a e
        exact ⟨R, Or.inr ⟨q ▸ r1, by rw [List.cons_append, q]; exact r2.cons x⟩⟩
      · obtain ⟨R, r⟩ := prs_use X (x :: Y) h2 (List.nodup_cons.1 hn).2 a e b q hab
        refine ⟨R, ?_⟩
        rw [List.cons_append]
        exact r.imp (fun r => ⟨r.1, List.perm_middle.symm.trans r.2⟩) fun r => ⟨r.1, List.perm_middle.symm.trans r.2⟩

theorem sgl_use {f : It → List It → Bool} : ∀ (X Y : List ℕ), sgl f (X.map it) (Y.map it) = true →
    ∀ a ∈ X, ∃ R : List ℕ, f (it a) (R.map it) = true ∧ (X ++ Y).Perm (a :: R)
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | x :: X, Y, h, a, ha => by
    have h' : (bif f (it x) (rv (Y.map it) (X.map it)) then sgl f (X.map it) (it x :: Y.map it) else false) = true := h
    obtain ⟨h1, h2⟩ := bif_and h'
    rcases List.mem_cons.1 ha with e | e
    · refine ⟨Y.reverse ++ X, ?_, ?_⟩
      · rw [rv_eq, ← List.map_reverse, ← List.map_append] at h1
        rw [e]; exact h1
      · rw [e, List.cons_append]
        exact List.Perm.cons x (List.perm_append_comm.trans ((List.reverse_perm Y).symm.append_right X))
    · obtain ⟨R, r1, r2⟩ := sgl_use X (x :: Y) h2 a e
      refine ⟨R, r1, ?_⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans r2

theorem cell_use {t : BinaryTree ℕ} {k a b m : ℕ} {L R : List ℕ} (o : Bool) (hd : Dead k t) (hO : Ok L)
    (hp : L.Perm (a :: b :: R)) (hlen : L.length ≤ k + 2)
    (h : cell t (L.map it) (Nat.ble L.length (k + 1)) (Nat.ble L.length k) (Nat.sub (k + 2) L.length)
      (Nat.sub (k + 1) L.length) (Nat.sub k L.length) (nd (Nat.sub (k + 2) L.length)) (nd (Nat.sub (k + 1) L.length))
      (nd (Nat.sub k L.length)) (it a) (it b) (R.map it) = true)
    (hm : m ≠ 0 → NT = true) (hg : wop o a b ∉ L) (h0 : 0 < wop o a b) (h1 : wop o a b ≠ 2 ^ 21 - 1) :
    ¬ Live 21 GG k m (insert (wop o a b) L.toFinset) ∧ ¬ Live 21 GG k m (insert (wop o a b) (L.toFinset.erase a)) ∧
      ¬ Live 21 GG k m (insert (wop o a b) (L.toFinset.erase b)) ∧
      ¬ Live 21 GG k m (insert (wop o a b) ((L.toFinset.erase a).erase b)) := by
  have h' : fc (cov (R.map it)) (fun c0 => bif fc (Nat.land (sp a) (sp b)) (fun g =>
      one t (L.map it) (Nat.ble L.length (k + 1)) (Nat.ble L.length k) (Nat.sub (k + 2) L.length)
      (Nat.sub (k + 1) L.length) (Nat.sub k L.length) (nd (Nat.sub (k + 2) L.length)) (nd (Nat.sub (k + 1) L.length))
      (nd (Nat.sub k L.length)) (it a) (it b) (R.map it) c0 g) then fc (Nat.lor (sp a) (sp b)) (fun g =>
      one t (L.map it) (Nat.ble L.length (k + 1)) (Nat.ble L.length k) (Nat.sub (k + 2) L.length)
      (Nat.sub (k + 1) L.length) (Nat.sub k L.length) (nd (Nat.sub (k + 2) L.length)) (nd (Nat.sub (k + 1) L.length))
      (nd (Nat.sub k L.length)) (it a) (it b) (R.map it) c0 g) else false) = true := h
  rw [fc_eq, fc_eq, fc_eq] at h'
  obtain ⟨f1, f2⟩ := bif_and h'
  cases o
  · exact one_use hd hO hp hlen f2 hm hg h0 h1
  · exact one_use hd hO hp hlen f1 hm hg h0 h1

theorem chk_use {t : BinaryTree ℕ} {k m : ℕ} {L : List ℕ} (hd : Dead k t) (hO : Ok L) (h : chk t k (L.map it) = true)
    (hm : m ≠ 0 → NT = true) : ¬ Live 21 GG (k + 1) m L.toFinset := by
  intro hL
  have cardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hO.1
  have hcard := hL.fit.1
  rw [cardL] at hcard
  have h' : fc (len (L.map it)) (fun n => bif Nat.ble n 1 then false else bif Nat.ble n (k + 2) then
    (fc (Nat.sub (k + 2) n) fun s1 => fc (Nat.sub (k + 1) n) fun s2 => fc (Nat.sub k n) fun s4 =>
      bif prs (cell t (L.map it) (Nat.ble n (k + 1)) (Nat.ble n k) s1 s2 s4 (nd s1) (nd s2) (nd s4)) (L.map it) [] then
        (bif (bif NT then Nat.ble n (k + 1) else false) then
          sgl (ngt t (L.map it) (Nat.ble n k) s2 s4 (nd s2) (nd s4)) (L.map it) [] else true) else false) else true)
    = true := h
  rw [fc_eq, len_eq, List.length_map, Nat.ble_eq.mpr hcard, fc_eq, fc_eq, fc_eq] at h'
  cases hb : Nat.ble L.length 1 with
  | true => rw [hb] at h'; exact absurd h' Bool.false_ne_true
  | false =>
    have hb1 : ¬ L.length ≤ 1 := fun q => by rw [Nat.ble_eq.mpr q] at hb; exact absurd hb (by decide)
    rw [hb, cond_false, cond_true] at h'
    obtain ⟨h1, h2⟩ := bif_and h'
    rcases hL with ⟨_, e⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, hf, hL⟩ | ⟨m', hm', a, ha, hg, h0, hL⟩
    · rw [e, Finset.card_singleton] at cardL
      omega
    · rw [List.mem_toFinset] at ha hb hg
      obtain ⟨R, r⟩ := prs_use L [] h1 hO.1 a ha b hb hab
      rw [List.append_nil] at r
      rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · obtain ⟨q1, q2, q3, q4⟩ := cell_use o hd hO r2 hcard r1 hm hg h0 hf
        rcases hL with hL | hL | hL
        · exact q1 hL
        · exact q3 hL
        · exact q4 hL
      · rw [wop_comm] at hg h0 hf hL
        obtain ⟨q1, q2, q3, q4⟩ := cell_use o hd hO r2 hcard r1 hm hg h0 hf
        rcases hL with hL | hL | hL
        · exact q1 hL
        · exact q2 hL
        · rw [Finset.erase_right_comm] at hL; exact q4 hL
    · rw [List.mem_toFinset] at ha hg
      have hNT := hm (by omega)
      have hk : L.length ≤ k + 1 := by
        rcases hL with hL | hL
        · have := hL.fit.1
          rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]), cardL] at this
          omega
        · have := hL.fit.1
          rw [Finset.card_insert_of_notMem (fun q => hg (List.mem_toFinset.1 (Finset.mem_of_mem_erase q)))] at this
          rw [Finset.card_erase_add_one (List.mem_toFinset.2 ha), cardL] at this
          exact this
      rw [hNT, Nat.ble_eq.mpr hk, cond_true, cond_true] at h2
      obtain ⟨R, r1, r2⟩ := sgl_use L [] h2 a ha
      rw [List.append_nil] at r2
      obtain ⟨q1, q2⟩ := ngt_use hd hO r2 hk r1 (m := m') (fun _ => hNT) hg h0
      rcases hL with hL | hL
      · exact q1 hL
      · exact q2 hL

theorem enc_cons (w : ℕ) (l : List ℕ) : enc (w :: l) = enc l * 2097152 + w := rfl

theorem unp_enc : ∀ (f : ℕ) (L : List ℕ) (k : List It → Bool), (∀ w ∈ L, 0 < w ∧ w < 2 ^ 21) → L.length ≤ f →
    unp f (enc L) k = k (L.map it)
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, _ => rfl
  | f + 1, w :: L, k, hL, hf => by
    obtain ⟨hw, hlt⟩ := hL w (by simp)
    have e : unp (f + 1) (enc (w :: L)) k = bif Nat.beq (enc (w :: L)) 0 then k [] else
      fc (spf CC (Nat.mod (enc (w :: L)) 2097152)) fun u => fc (Sx u) fun s => fc (Nat.div (enc (w :: L)) 2097152) fun y =>
        unp f y fun l => k ((u, s) :: l) := rfl
    have e1 : Nat.mod (enc (w :: L)) 2097152 = w := by
      show (enc L * 2097152 + w) % 2097152 = w
      rw [Nat.mul_comm, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hlt
    have e2 : Nat.div (enc (w :: L)) 2097152 = enc L := by
      show (enc L * 2097152 + w) / 2097152 = enc L
      rw [Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (show w < 2097152 from hlt), Nat.add_zero]
    have e3 : Nat.beq (enc (w :: L)) 0 = false := by
      rw [← Bool.not_eq_true]
      intro q
      have := Nat.eq_of_beq_eq_true q
      rw [enc_cons] at this
      omega
    rw [e, e3, cond_false, fc_eq, fc_eq, fc_eq, e1, e2, spf_eq hlt,
      unp_enc f L _ (fun w hw => hL w (by simp [hw])) (by simpa using hf)]
    rfl

theorem tall_mem (p : ℕ → Bool) : ∀ (t : BinaryTree ℕ) (x : ℕ), tall p t = true → tmem t x = true → p x = true
  | .nil, x, _, h => absurd h (by show ¬ (false = true); decide)
  | .node c l r, x, ha, h => by
    have ha' : (bif p c then (bif tall p l then tall p r else false) else false) = true := ha
    obtain ⟨h1, h23⟩ := bif_and ha'
    obtain ⟨h2, h3⟩ := bif_and h23
    have h' : (bif Nat.beq x c then true else bif Nat.ble x c then tmem l x else tmem r x) = true := h
    cases hb : Nat.beq x c with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact h1
    | false =>
      rw [hb, cond_false] at h'
      cases hl : Nat.ble x c with
      | true => rw [hl] at h'; exact tall_mem p l x h2 h'
      | false => rw [hl] at h'; exact tall_mem p r x h3 h'

theorem dead_succ {t' t : BinaryTree ℕ} {k : ℕ} (hd : Dead k t') (h : lay t' k t = true) : Dead (k + 1) t := by
  intro L hO hmem m hm hL
  have h1 := tall_mem _ t _ h hmem
  have hcard := hL.fit.1
  rw [List.toFinset_card_of_nodup hO.1] at hcard
  rw [unp_enc _ L _ hO.2 hcard] at h1
  exact chk_use hd hO h1 hm hL

theorem dead_nil (k : ℕ) : Dead k .nil := fun _ _ h => absurd h Bool.false_ne_true

theorem ini_use {t : BinaryTree ℕ} {K : ℕ} : ∀ (B : List ℕ) (X : List ℕ), (∀ w ∈ B, w < 2 ^ 21) →
    ini t K B (X.map it) = true → ∀ l : List ℕ, l.Sublist B →
      edge t (K + 1 - (l.reverse ++ X).length) (nd (K + 1 - (l.reverse ++ X).length)) (cov ((l.reverse ++ X).map it))
        ((l.reverse ++ X).map it) = true
  | [], X, _, h, l, hl => by
    rw [List.sublist_nil.1 hl]
    have h' : fc (Nat.sub (K + 1) (len (X.map it))) (fun s => edge t s (nd s) (cov (X.map it)) (X.map it)) = true := h
    rw [fc_eq, len_eq, List.length_map] at h'
    exact h'
  | w :: B, X, hB, h, l, hl => by
    have h' : fc (spf CC w) (fun u => fc (Sx u) fun s => bif ini t K B ((u, s) :: X.map it) then ini t K B (X.map it)
      else false) = true := h
    rw [fc_eq, fc_eq, spf_eq (hB w (by simp))] at h'
    obtain ⟨h1, h2⟩ := bif_and h'
    have hB' : ∀ w ∈ B, w < 2 ^ 21 := fun w hw => hB w (by simp [hw])
    rcases List.sublist_cons_iff.1 hl with q | ⟨l', rfl, q⟩
    · exact ini_use B X hB' h2 l q
    · have := ini_use B (w :: X) hB' h1 l' q
      rw [List.reverse_cons, List.append_assoc]
      exact this


/-! ### the states of this row -/

/-- No node. -/
def z : BinaryTree ℕ := .nil
/-- A node. -/
def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node c l r
/-- A leaf. -/
def f (c : ℕ) : BinaryTree ℕ := .node c .nil .nil

def t0 : BinaryTree ℕ := z
theorem dead0 : Dead 0 t0 := dead_nil 0

def t1 : BinaryTree ℕ :=
  z
theorem dead1 : Dead 1 t1 := dead_nil 1

def t2 : BinaryTree ℕ :=
  z
theorem dead2 : Dead 2 t2 := dead_nil 2

def t3 : BinaryTree ℕ :=
  z
theorem dead3 : Dead 3 t3 := dead_nil 3

def t4 : BinaryTree ℕ :=
  z
theorem dead4 : Dead 4 t4 := dead_nil 4

def t5 : BinaryTree ℕ :=
  z
theorem dead5 : Dead 5 t5 := dead_nil 5

def t6 : BinaryTree ℕ :=
  (f 0xd22101c88401e21000f840003f)
theorem lay6 : lay t5 5 t6 = true := by decide +kernel
theorem dead6 : Dead 6 t6 := dead_succ dead5 lay6


theorem hini : ini t6 6 BX [] = true := by decide +kernel
theorem hBX : (∀ w ∈ BX, w < 2 ^ 21) ∧ BX.Nodup := by decide +kernel
theorem hbase : ∀ p : Fin 21, ∃ i j : Fin 6,
    (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = BX.map (fun w => w.testBit p.val) ∧
      (34072 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) = GG.testBit p.val := by
  decide +kernel

theorem main :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34072 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hm g hg
    exact ⟨by (have := h.1; simp at this; tauto), h.2⟩
  have hrl : ∀ gs W, (∀ w ∈ W, w < 2 ^ 21) → ∀ w ∈ run (2 ^ 21 - 1) gs W, w < 2 ^ 21 := by
    intro gs
    induction gs with
    | nil => intro W h; exact h
    | cons g gs ih =>
      intro W h
      refine ih _ ?_
      intro w hw
      rcases List.mem_append.1 hw with q | q
      · exact h w q
      · rw [List.mem_singleton.1 q]; exact gw_lt W h g
  have hG : GG = (run (2 ^ 21 - 1) C.gates BX).getD C.output 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 21
    · obtain ⟨i, j, e1, e2⟩ := hbase ⟨t, ht⟩
      have e := hr i j
      rw [e1, e2] at e
      rw [← e]
      show C.eval _ = _
      unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
      rw [run_bit ht C.gates BX (fun g h => (hg g h).1), gd]
    · rw [bit_ge hGG.1 ht, bit_ge (getD_lt _ (hrl C.gates BX hBX.1) _) ht]
  obtain ⟨m, T, hT, hL, hmz⟩ := live_of_run C.gates BX hg hBX.1 hG hGG.2.1 hGG.2.2
  have hL := hL.le hs
  have hmn : m ≠ 0 → NT = true := by
    intro h
    refine absurd (hmz fun g hg' q => ?_) h
    have := (hm g hg').1
    rw [q] at this
    simp at this
  have hf : (BX.filter fun w => decide (w ∈ T)).reverse.toFinset = T := by
    ext w
    simp only [List.mem_toFinset, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hT w h).1, h⟩⟩
  have hi := ini_use BX [] hBX.1 hini _ (List.filter_sublist (p := fun w => decide (w ∈ T)))
  rw [List.append_nil] at hi
  have hO : Ok (BX.filter fun w => decide (w ∈ T)).reverse := by
    refine ⟨List.nodup_reverse.2 (hBX.2.filter _), fun w hw => ?_⟩
    simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hw
    exact ⟨(hT w hw.2).2.1, hBX.1 w hw.1⟩
  have hle : (BX.filter fun w => decide (w ∈ T)).reverse.length ≤ 6 := by
    rw [List.length_reverse]
    exact List.length_filter_le _ BX
  refine edge_use dead6 hO ?_ rfl hi m hmn ?_
  · omega
  · rw [hf]; exact hL

end PEqualNP.Outside.L_meta_22978

theorem PEqualNP.Outside.L_meta_22978 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34072 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_22978.main
