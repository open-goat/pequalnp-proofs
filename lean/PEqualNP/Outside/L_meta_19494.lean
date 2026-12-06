import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19494
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

def Good (G : ℕ) (d : Bool) (w x y : ℕ) : Prop := good d (w.testBit x) (w.testBit y) (G.testBit x) = true

def Sep (N G : ℕ) (d : Bool) (T : Finset ℕ) : Prop :=
  ∀ x < N, ∀ y < N, G.testBit y = !G.testBit x → ∃ w ∈ T, Good G d w x y

def Crit (N G : ℕ) (d : Bool) (T : Finset ℕ) (a x : ℕ) : Prop :=
  x < N ∧ ∃ y < N, G.testBit y = !G.testBit x ∧ Good G d a x y ∧ ∀ c ∈ T, c ≠ a → ¬ Good G d c x y

def Conf (N G : ℕ) (d : Bool) (T : Finset ℕ) (a b : ℕ) : Prop :=
  ∃ x x', Crit N G d T a x ∧ Crit N G d T b x ∧ Crit N G d T a x' ∧ Crit N G d T b x' ∧
    (a.testBit x ≠ a.testBit x' ∨ b.testBit x ≠ b.testBit x')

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

noncomputable def fc {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def nx (l : List ℕ) (k : ℕ → List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k 0 []) (fun a t _ => k a t) l

noncomputable def nxx (l : List (List ℕ)) (k : List ℕ → List (List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k [] []) (fun a t _ => k a t) l

noncomputable def pg (f : ℕ → ℕ → ℕ) (a : List ℕ) : List ℕ → ℕ → ℕ → (List ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (List ℕ → ℕ → ℕ → Bool) → Bool) (fun _ o t k => k [] o t)
    (fun u _ ih b o t k => nx b fun v b' => fc (f u v) fun g => fc (Nat.lor t (Nat.land o g)) fun t' =>
      fc (Nat.lor o g) fun o' => ih b' o' t' fun l o t => k (g :: l) o t) a

noncomputable def mg (n : ℕ) (g : List ℕ) : List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun _ _ k => k [] [])
    (fun u _ ih x y k => nx x fun a x' => nx y fun b y' => fc (Nat.land u n) fun c => fc (Nat.lor a c) fun p =>
      fc (Nat.lor b c) fun q => ih x' y' fun l r => k (p :: l) (q :: r)) g

noncomputable def ly (f : ℕ → ℕ → ℕ) (M : ℕ) (a : List ℕ) (Q : List (List ℕ)) :
    List (List ℕ) → List ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → List ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → Bool) → Bool)
    (fun _ x z k => k [] x z) (fun b _ ih Y x z k => nxx Y fun y Y' => pg f a b 0 0 fun g o t =>
      fc (Nat.land z o) fun f' => fc (Nat.xor M t) fun n => mg n g x y fun x' y' =>
        ih Y' x' f' fun R x f => k (y' :: R) x f) Q

noncomputable def lx (f : ℕ → ℕ → ℕ) (M : ℕ) (Q P : List (List ℕ)) :
    List (List ℕ) → ℕ → (List (List ℕ) → List (List ℕ) → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → ℕ → (List (List ℕ) → List (List ℕ) → ℕ → Bool) → Bool)
    (fun Y z k => k [] Y z) (fun a _ ih Y z k => ly f M a Q Y [] z fun Y' x f' => ih Y' f' fun X Y z => k (x :: X) Y z) P

noncomputable def row1 (r : ℕ) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih acc k => nx acc fun a acc' => fc (Nat.lor a (Nat.land r x)) fun a' => ih acc' fun t => k (a' :: t)) l

noncomputable def triu (l : List ℕ) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ k => k [])
    (fun r l ih T k => nxx T fun t T' => row1 r l t fun t' => ih T' fun R => k (t' :: R)) l

noncomputable def trif (R : List (List ℕ)) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun T k => k T)
    (fun l _ ih T k => triu l T fun T' => ih T' k) R

noncomputable def zipk (f : ℕ → ℕ → ℕ) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih m k => nx m fun y m' => fc (f x y) fun z => ih m' fun t => k (z :: t)) l

noncomputable def zz (f : ℕ → ℕ → ℕ) (l : List (List ℕ)) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih m k => nxx m fun y m' => zipk f x y fun z => ih m' fun t => k (z :: t)) l

noncomputable def triv (l : List ℕ) : List ℕ → List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ _ k => k [])
    (fun r _ ih m T k => nx m fun _ m' => nxx T fun t T' => row1 r m' t fun t' => ih m' T' fun R => k (t' :: R)) l

noncomputable def mk (V : List (List ℕ)) : List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) →
    (List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) →
    (List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool) → Bool) (fun _ a b c d k => k a b c d)
    (fun v _ ih C a b c d k => nxx C fun r C' => zipk Nat.land r v fun u => zipk (fun x y => Nat.xor x (Nat.land x y)) r v fun w =>
      triv u r a fun a' => triv w r b fun b' => triv r u c fun c' => triv r w d fun d' => ih C' a' b' c' d' k) V

noncomputable def or1 (l : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun a k => k a)
    (fun x _ ih a k => fc (Nat.lor a x) fun a' => ih a' k) l

noncomputable def or2 (l : List (List ℕ)) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun a k => k a) (fun x _ ih a k => or1 x a fun a' => ih a' k) l

noncomputable def dot (d : List ℕ) : List ℕ → ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → (ℕ → Bool) → Bool) (fun _ a k => k a)
    (fun x _ ih s a k => nx s fun y s' => fc (Nat.lor a (Nat.land x y)) fun a' => ih s' a' k) d

noncomputable def row2 (p q : ℕ) (d : List ℕ) : List ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun _ _ _ k => k [] [])
    (fun x _ ih s D S k => nx s fun y s' => nx D fun u D' => nx S fun v S' =>
      fc (Nat.lor u (Nat.lor (Nat.land p y) (Nat.land q x))) fun u' =>
      fc (Nat.lor v (Nat.lor (Nat.land p x) (Nat.land q y))) fun v' => ih s' D' S' fun l r => k (u' :: l) (v' :: r)) d

noncomputable def tri2 (d : List ℕ) : List ℕ → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool)
    (fun _ _ _ k => k [] []) (fun p d ih s D S k => nx s fun q s' => nxx D fun Dr D' => nxx S fun Sr S' =>
      row2 p q d s' Dr Sr fun a b => ih s' D' S' fun l r => k (a :: l) (b :: r)) d

noncomputable def bip (n : ℕ) : List (List ℕ) → List (List ℕ) → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ) → ℕ → (ℕ → Bool) → Bool) (fun _ _ b k => k b)
    (fun _ ih D S b k => nxx D fun d D' => nxx S fun s S' => dot d s b fun b' => tri2 d s D' S' fun D'' S'' => ih D'' S'' b' k) n

noncomputable def fl (n M m1 m2 f : ℕ) (D : List (List ℕ)) (k : ℕ → Bool) : Bool :=
  or2 D 0 fun any => bip n D [] 0 fun bad => fc (Nat.lor (Nat.xor M f) (Nat.lor (Nat.land m1 any) (Nat.land m2 bad))) k

noncomputable def ev (n M m1 m2 : ℕ) (P Q : List (List ℕ)) (k : ℕ → Bool) : Bool :=
  lx Nat.land M Q P [] M fun X Y f => trif X [] fun TX => trif Y [] fun TY => zz Nat.land TX TY fun D => fl n M m1 m2 f D k

noncomputable def ev2 (n M m1 m2 : ℕ) (P Q : List (List ℕ)) (k : ℕ → Bool) : Bool :=
  lx Nat.xor M Q P [] M fun X Y f => mk P X [] [] [] [] fun a b c d => mk Q Y a b c d fun a b c d =>
    zz Nat.land a b fun x => zz Nat.land c d fun y => zz Nat.lor x y fun D => fl n M m1 m2 f D k

theorem fc_eq {α : Type} (n : ℕ) (k : ℕ → α) : fc n k = k n := by cases n <;> rfl

theorem nx_eq (l : List ℕ) (k : ℕ → List ℕ → Bool) : nx l k = k (l.headD 0) l.tail := by cases l <;> rfl

theorem nxx_eq (l : List (List ℕ)) (k : List ℕ → List (List ℕ) → Bool) : nxx l k = k (l.headD []) l.tail := by cases l <;> rfl

theorem tl (a b e : ℕ) : (Nat.land a b).testBit e = (a.testBit e && b.testBit e) := Nat.testBit_and a b e
theorem tor (a b e : ℕ) : (Nat.lor a b).testBit e = (a.testBit e || b.testBit e) := Nat.testBit_or a b e
theorem tx (a b e : ℕ) : (Nat.xor a b).testBit e = (Bool.xor (a.testBit e) (b.testBit e)) := Nat.testBit_xor a b e

def B (e : ℕ) (l : List ℕ) (j : ℕ) : Bool := (l.getD j 0).testBit e

theorem B_nil (e j : ℕ) : B e [] j = false := by simp [B]
theorem B_zero (e x : ℕ) (l : List ℕ) : B e (x :: l) 0 = x.testBit e := by simp [B]
theorem B_succ (e x : ℕ) (l : List ℕ) (j : ℕ) : B e (x :: l) (j + 1) = B e l j := by simp [B]
theorem B_head (e : ℕ) (l : List ℕ) : (l.headD 0).testBit e = B e l 0 := by cases l <;> simp [B]
theorem B_tail (e : ℕ) (l : List ℕ) (j : ℕ) : B e l.tail j = B e l (j + 1) := by cases l <;> simp [B]

def R (L : List (List ℕ)) (i : ℕ) : List ℕ := L.getD i []

theorem R_nil (i : ℕ) : R [] i = [] := by simp [R]
theorem R_zero (x : List ℕ) (L : List (List ℕ)) : R (x :: L) 0 = x := by simp [R]
theorem R_succ (x : List ℕ) (L : List (List ℕ)) (i : ℕ) : R (x :: L) (i + 1) = R L i := by simp [R]
theorem R_head (L : List (List ℕ)) : L.headD [] = R L 0 := by cases L <;> simp [R]
theorem R_tail (L : List (List ℕ)) (i : ℕ) : R L.tail i = R L (i + 1) := by cases L <;> simp [R]

theorem R_mem {e : ℕ} {L : List (List ℕ)} {i j : ℕ} (h : B e (R L i) j = true) : R L i ∈ L := by
  induction L generalizing i with
  | nil => rw [R_nil, B_nil] at h; exact absurd h Bool.false_ne_true
  | cons x L ih =>
    cases i with
    | zero => rw [R_zero]; exact List.mem_cons_self
    | succ i => rw [R_succ] at h ⊢; exact List.mem_cons_of_mem _ (ih h)

def Gd (e : ℕ) (F : Bool → Bool → Bool) (a b : List ℕ) (j : ℕ) : Bool := decide (j < a.length) && F (B e a j) (B e b j)

theorem Gd_nil (e : ℕ) (F : Bool → Bool → Bool) (b : List ℕ) (j : ℕ) : Gd e F [] b j = false := by simp [Gd]

theorem Gd_succ (e : ℕ) (F : Bool → Bool → Bool) (u : ℕ) (a b : List ℕ) (j : ℕ) :
    Gd e F (u :: a) b (j + 1) = Gd e F a b.tail j := by simp [Gd, B_succ, B_tail]

theorem Gd_zero (e : ℕ) (F : Bool → Bool → Bool) (u : ℕ) (a b : List ℕ) :
    Gd e F (u :: a) b 0 = F (u.testBit e) ((b.headD 0).testBit e) := by
  rw [B_head]; simp [Gd, B_zero]

theorem Gd_and (e : ℕ) (a b : List ℕ) (j : ℕ) : Gd e (· && ·) a b j = (B e a j && B e b j) := by
  unfold Gd
  by_cases h : j < a.length
  · simp [h]
  · have : B e a j = false := by unfold B; rw [List.getD_eq_default _ _ (by omega), Nat.zero_testBit]
    rw [this]; simp

def Cr (e : ℕ) (F : Bool → Bool → Bool) (a b : List ℕ) (j : ℕ) : Prop :=
  Gd e F a b j = true ∧ ∀ i, Gd e F a b i = true → i = j

theorem pg_use {e : ℕ} {f : ℕ → ℕ → ℕ} {F : Bool → Bool → Bool} (hF : ∀ u v, (f u v).testBit e = F (u.testBit e) (v.testBit e)) :
    ∀ (a b : List ℕ) (o t : ℕ) (k : List ℕ → ℕ → ℕ → Bool), pg f a b o t k = true →
    ∃ g o' t', k g o' t' = true ∧ (∀ j, B e g j = Gd e F a b j) ∧
      (o'.testBit e = false → o.testBit e = false ∧ ∀ j, Gd e F a b j = false) ∧
      (t'.testBit e = false → t.testBit e = false ∧ (o.testBit e = true → ∀ j, Gd e F a b j = false) ∧
        ∀ i j, Gd e F a b i = true → Gd e F a b j = true → i = j)
  | [], b, o, t, k, h => ⟨[], o, t, h, fun j => by rw [B_nil, Gd_nil], fun h => ⟨h, fun j => Gd_nil e F b j⟩,
      fun h => ⟨h, fun _ j => Gd_nil e F b j, fun i j hi => by rw [Gd_nil] at hi; exact absurd hi Bool.false_ne_true⟩⟩
  | u :: a, b, o, t, k, h => by
    have h' : nx b (fun v b' => fc (f u v) fun g => fc (Nat.lor t (Nat.land o g)) fun t' => fc (Nat.lor o g) fun o' =>
      pg f a b' o' t' fun l o t => k (g :: l) o t) = true := h
    rw [nx_eq, fc_eq, fc_eq, fc_eq] at h'
    obtain ⟨g, o', t', hk, hg, ho, ht⟩ := pg_use hF a b.tail _ _ _ h'
    have h0 : (f u (b.headD 0)).testBit e = Gd e F (u :: a) b 0 := by rw [hF, Gd_zero]
    have hs : ∀ j, Gd e F (u :: a) b (j + 1) = Gd e F a b.tail j := fun j => Gd_succ _ _ _ _ _ _
    refine ⟨_, o', t', hk, ?_, ?_, ?_⟩
    · rintro (_ | j)
      · rw [B_zero, h0]
      · rw [B_succ, hg, hs]
    · intro h
      obtain ⟨h1, h2⟩ := ho h
      rw [tor, h0, Bool.or_eq_false_iff] at h1
      refine ⟨h1.1, ?_⟩
      rintro (_ | j)
      · exact h1.2
      · rw [hs]; exact h2 j
    · intro h
      obtain ⟨h1, h2, h3⟩ := ht h
      rw [tor, tl, h0, Bool.or_eq_false_iff] at h1
      rw [tor, h0] at h2
      refine ⟨h1.1, ?_, ?_⟩
      · intro hot
        have h4 := h1.2
        rw [hot, Bool.true_and] at h4
        rw [hot, Bool.true_or] at h2
        rintro (_ | j)
        · exact h4
        · rw [hs]; exact h2 rfl j
      · have key : Gd e F (u :: a) b 0 = true → ∀ j, Gd e F (u :: a) b (j + 1) = false := by
          intro hz j
          rw [hz, Bool.or_true] at h2
          rw [hs]; exact h2 rfl j
        rintro (_ | i) (_ | j) hi hj
        · rfl
        · rw [key hi j] at hj; exact absurd hj Bool.false_ne_true
        · rw [key hj i] at hi; exact absurd hi Bool.false_ne_true
        · rw [hs] at hi hj; rw [h3 i j hi hj]

theorem mg_use {e n : ℕ} : ∀ (g x y : List ℕ) (k : List ℕ → List ℕ → Bool), mg n g x y k = true →
    ∃ p q, k p q = true ∧ (∀ j, B e p j = true → B e x j = true ∨ (B e g j && n.testBit e) = true) ∧
      (∀ j, B e q j = true → B e y j = true ∨ (B e g j && n.testBit e) = true)
  | [], x, y, k, h => ⟨[], [], h, fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true,
      fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | u :: g, x, y, k, h => by
    have h' : nx x (fun a x' => nx y fun b y' => fc (Nat.land u n) fun c => fc (Nat.lor a c) fun p => fc (Nat.lor b c) fun q =>
      mg n g x' y' fun l r => k (p :: l) (q :: r)) = true := h
    rw [nx_eq, nx_eq, fc_eq, fc_eq, fc_eq] at h'
    obtain ⟨p, q, hk, hp, hq⟩ := mg_use (e := e) g _ _ _ h'
    refine ⟨_, _, hk, ?_, ?_⟩
    · rintro (_ | j) hj
      · rw [B_zero, tor, tl, B_head, Bool.or_eq_true] at hj
        rwa [B_zero]
      · rw [B_succ] at hj ⊢
        have := hp j hj
        rwa [B_tail] at this
    · rintro (_ | j) hj
      · rw [B_zero, tor, tl, B_head, Bool.or_eq_true] at hj
        rwa [B_zero]
      · rw [B_succ] at hj ⊢
        have := hq j hj
        rwa [B_tail] at this

theorem ly_use {e M : ℕ} {f : ℕ → ℕ → ℕ} {F : Bool → Bool → Bool} (hF : ∀ u v, (f u v).testBit e = F (u.testBit e) (v.testBit e))
    (hM : M.testBit e = true) {a : List ℕ} : ∀ (Q Y : List (List ℕ)) (x : List ℕ) (z : ℕ)
    (k : List (List ℕ) → List ℕ → ℕ → Bool), ly f M a Q Y x z k = true →
    ∃ Z x' f', k Z x' f' = true ∧ (∀ j, B e x' j = true → B e x j = true ∨ ∃ b ∈ Q, Cr e F a b j) ∧
      (∀ i j, B e (R Z i) j = true → B e (R Y i) j = true ∨ (R Q i ∈ Q ∧ Cr e F a (R Q i) j)) ∧
      (f'.testBit e = false → z.testBit e = false ∨ ∃ b ∈ Q, ∀ j, Gd e F a b j = false)
  | [], Y, x, z, k, h => ⟨[], x, z, h, fun j hj => .inl hj,
      fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true, fun h => .inl h⟩
  | b :: Q, Y, x, z, k, h => by
    have h' : nxx Y (fun y Y' => pg f a b 0 0 fun g o t => fc (Nat.land z o) fun f' => fc (Nat.xor M t) fun n =>
      mg n g x y fun x' y' => ly f M a Q Y' x' f' fun R x z => k (y' :: R) x z) = true := h
    rw [nxx_eq] at h'
    obtain ⟨g, o, t, h1, hg, ho, ht⟩ := pg_use hF _ _ _ _ _ h'
    rw [fc_eq, fc_eq] at h1
    obtain ⟨p, q, h2, hp, hq⟩ := mg_use (e := e) _ _ _ _ h1
    obtain ⟨Z, x', f', hk, hx, hZ, hf⟩ := ly_use hF hM Q _ _ _ _ h2
    have hc : ∀ j, (B e g j && (Nat.xor M t).testBit e) = true → Cr e F a b j := by
      intro j hj
      rw [Bool.and_eq_true, hg, tx, hM, Bool.true_xor, Bool.not_eq_true'] at hj
      exact ⟨hj.1, fun i hi => (ht hj.2).2.2 i j hi hj.1⟩
    refine ⟨_, x', f', hk, ?_, ?_, ?_⟩
    · intro j hj
      rcases hx j hj with h | ⟨c, hc', h⟩
      · rcases hp j h with h | h
        · exact .inl h
        · exact .inr ⟨b, List.mem_cons_self, hc j h⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc', h⟩
    · rintro (_ | i) j hj
      · rw [R_zero] at hj ⊢
        rcases hq j hj with h | h
        · rw [R_head] at h; exact .inl h
        · exact .inr ⟨List.mem_cons_self, hc j h⟩
      · rw [R_succ] at hj ⊢
        rcases hZ i j hj with h | ⟨h, h'⟩
        · rw [R_tail] at h; exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h, h'⟩
    · intro h
      rcases hf h with h | ⟨c, hc', h⟩
      · rw [tl, Bool.and_eq_false_iff] at h
        rcases h with h | h
        · exact .inl h
        · exact .inr ⟨b, List.mem_cons_self, (ho h).2⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc', h⟩

theorem lx_use {e M : ℕ} {f : ℕ → ℕ → ℕ} {F : Bool → Bool → Bool} (hF : ∀ u v, (f u v).testBit e = F (u.testBit e) (v.testBit e))
    (hM : M.testBit e = true) {Q : List (List ℕ)} : ∀ (P Y : List (List ℕ)) (z : ℕ)
    (k : List (List ℕ) → List (List ℕ) → ℕ → Bool), lx f M Q P Y z k = true →
    ∃ X Y' f', k X Y' f' = true ∧ (∀ i j, B e (R X i) j = true → R P i ∈ P ∧ ∃ b ∈ Q, Cr e F (R P i) b j) ∧
      (∀ i j, B e (R Y' i) j = true → B e (R Y i) j = true ∨ (R Q i ∈ Q ∧ ∃ a ∈ P, Cr e F a (R Q i) j)) ∧
      (f'.testBit e = false → z.testBit e = false ∨ ∃ a ∈ P, ∃ b ∈ Q, ∀ j, Gd e F a b j = false)
  | [], Y, z, k, h => ⟨[], Y, z, h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true,
      fun i j hj => .inl hj, fun h => .inl h⟩
  | a :: P, Y, z, k, h => by
    have h' : ly f M a Q Y [] z (fun Y' x f' => lx f M Q P Y' f' fun X Y z => k (x :: X) Y z) = true := h
    obtain ⟨Z, x, f', h1, hx, hZ, hf⟩ := ly_use hF hM _ _ _ _ _ h'
    obtain ⟨X, Y', f'', hk, hX, hY, hf'⟩ := lx_use hF hM P _ _ _ h1
    refine ⟨_, Y', f'', hk, ?_, ?_, ?_⟩
    · rintro (_ | i) j hj
      · rw [R_zero] at hj ⊢
        rcases hx j hj with h | h
        · rw [B_nil] at h; exact absurd h Bool.false_ne_true
        · exact ⟨List.mem_cons_self, h⟩
      · rw [R_succ] at hj ⊢
        exact ⟨List.mem_cons_of_mem _ (hX i j hj).1, (hX i j hj).2⟩
    · intro i j hj
      rcases hY i j hj with h | ⟨h, c, hc, h'⟩
      · rcases hZ i j h with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h, a, List.mem_cons_self, h'⟩
      · exact .inr ⟨h, c, List.mem_cons_of_mem _ hc, h'⟩
    · intro h
      rcases hf' h with h | ⟨c, hc, h⟩
      · rcases hf h with h | h
        · exact .inl h
        · exact .inr ⟨a, List.mem_cons_self, h⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

theorem row1_use {e r : ℕ} : ∀ (l acc : List ℕ) (k : List ℕ → Bool), row1 r l acc k = true →
    ∃ t, k t = true ∧ ∀ j, B e t j = true → B e acc j = true ∨ (r.testBit e && B e l j) = true
  | [], acc, k, h => ⟨[], h, fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | x :: l, acc, k, h => by
    have h' : nx acc (fun a acc' => fc (Nat.lor a (Nat.land r x)) fun a' => row1 r l acc' fun t => k (a' :: t)) = true := h
    rw [nx_eq, fc_eq] at h'
    obtain ⟨t, hk, ht⟩ := row1_use (e := e) l _ _ h'
    refine ⟨_, hk, ?_⟩
    rintro (_ | j) hj
    · rw [B_zero, tor, tl, B_head, Bool.or_eq_true] at hj
      rwa [B_zero]
    · rw [B_succ] at hj ⊢
      have := ht j hj
      rwa [B_tail] at this

theorem triu_use {e : ℕ} : ∀ (l : List ℕ) (T : List (List ℕ)) (k : List (List ℕ) → Bool), triu l T k = true →
    ∃ U, k U = true ∧ ∀ i j, B e (R U i) j = true → B e (R T i) j = true ∨ (B e l i && B e l (i + 1 + j)) = true
  | [], T, k, h => ⟨[], h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | r :: l, T, k, h => by
    have h' : nxx T (fun t T' => row1 r l t fun t' => triu l T' fun S => k (t' :: S)) = true := h
    rw [nxx_eq] at h'
    obtain ⟨t, h1, ht⟩ := row1_use (e := e) _ _ _ h'
    obtain ⟨U, hk, hU⟩ := triu_use (e := e) l _ _ h1
    refine ⟨_, hk, ?_⟩
    rintro (_ | i) j hj
    · rw [R_zero] at hj
      rw [B_zero, show 0 + 1 + j = j + 1 by omega, B_succ]
      have := ht j hj
      rwa [R_head] at this
    · rw [R_succ] at hj
      rw [B_succ, show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, B_succ]
      have := hU i j hj
      rwa [R_tail] at this

theorem trif_use {e : ℕ} : ∀ (L T : List (List ℕ)) (k : List (List ℕ) → Bool), trif L T k = true →
    ∃ U, k U = true ∧ ∀ i j, B e (R U i) j = true → B e (R T i) j = true ∨
      ∃ r, (B e (R L r) i && B e (R L r) (i + 1 + j)) = true
  | [], T, k, h => ⟨T, h, fun i j hj => .inl hj⟩
  | l :: L, T, k, h => by
    have h' : triu l T (fun T' => trif L T' k) = true := h
    obtain ⟨U, h1, hU⟩ := triu_use (e := e) _ _ _ h'
    obtain ⟨V, hk, hV⟩ := trif_use (e := e) L _ _ h1
    refine ⟨V, hk, fun i j hj => ?_⟩
    rcases hV i j hj with h | ⟨r, h⟩
    · rcases hU i j h with h | h
      · exact .inl h
      · exact .inr ⟨0, by rwa [R_zero]⟩
    · exact .inr ⟨r + 1, by rwa [R_succ]⟩

theorem zipk_use (f : ℕ → ℕ → ℕ) : ∀ (l m : List ℕ) (k : List ℕ → Bool), zipk f l m k = true →
    ∃ z, k z = true ∧ z.length = l.length ∧
      ∀ j, (j < l.length → z.getD j 0 = f (l.getD j 0) (m.getD j 0)) ∧ (¬ j < l.length → z.getD j 0 = 0)
  | [], m, k, h => ⟨[], h, rfl, fun j => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => by simp⟩⟩
  | x :: l, m, k, h => by
    have h' : nx m (fun y m' => fc (f x y) fun z => zipk f l m' fun t => k (z :: t)) = true := h
    rw [nx_eq, fc_eq] at h'
    obtain ⟨z, hk, hzl, hz⟩ := zipk_use f l _ _ h'
    have ht : ∀ j, m.tail.getD j 0 = m.getD (j + 1) 0 := fun j => by cases m <;> simp
    have hh : m.headD 0 = m.getD 0 0 := by cases m <;> simp
    refine ⟨_, hk, by rw [List.length_cons, List.length_cons, hzl], ?_⟩
    rintro (_ | j)
    · exact ⟨fun _ => by rw [← hh]; simp only [List.getD_cons_zero], fun h => absurd (by simp) h⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (hz j).1 (by simpa using h)
        rw [ht] at this
        simpa using this
      · have := (hz j).2 (by simpa using h)
        simpa using this

theorem zipk_b {e : ℕ} {f : ℕ → ℕ → ℕ} {F : Bool → Bool → Bool} (hF : ∀ u v, (f u v).testBit e = F (u.testBit e) (v.testBit e))
    {l m : List ℕ} {k : List ℕ → Bool} (h : zipk f l m k = true) :
    ∃ z, k z = true ∧ ∀ j, B e z j = true → F (B e l j) (B e m j) = true := by
  obtain ⟨z, hk, _, hz⟩ := zipk_use f l m k h
  refine ⟨z, hk, fun j hj => ?_⟩
  unfold B at hj ⊢
  by_cases hl : j < l.length
  · rw [(hz j).1 hl, hF] at hj; exact hj
  · rw [(hz j).2 hl, Nat.zero_testBit] at hj; exact absurd hj Bool.false_ne_true

theorem zz_use {e : ℕ} {f : ℕ → ℕ → ℕ} {F : Bool → Bool → Bool} (hF : ∀ u v, (f u v).testBit e = F (u.testBit e) (v.testBit e)) :
    ∀ (l m : List (List ℕ)) (k : List (List ℕ) → Bool), zz f l m k = true →
    ∃ t, k t = true ∧ ∀ i j, B e (R t i) j = true → F (B e (R l i) j) (B e (R m i) j) = true
  | [], m, k, h => ⟨[], h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | x :: l, m, k, h => by
    have h' : nxx m (fun y m' => zipk f x y fun z => zz f l m' fun t => k (z :: t)) = true := h
    rw [nxx_eq] at h'
    obtain ⟨z, h1, hz⟩ := zipk_b hF h'
    obtain ⟨t, hk, ht⟩ := zz_use hF l _ _ h1
    refine ⟨_, hk, ?_⟩
    rintro (_ | i) j hj
    · rw [R_zero] at hj ⊢
      have := hz j hj
      rwa [R_head] at this
    · rw [R_succ] at hj ⊢
      have := ht i j hj
      rwa [R_tail] at this

theorem triv_use {e : ℕ} : ∀ (l m : List ℕ) (T : List (List ℕ)) (k : List (List ℕ) → Bool), triv l m T k = true →
    ∃ U, k U = true ∧ ∀ i j, B e (R U i) j = true → B e (R T i) j = true ∨ (B e l i && B e m (i + 1 + j)) = true
  | [], m, T, k, h => ⟨[], h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | r :: l, m, T, k, h => by
    have h' : nx m (fun _ m' => nxx T fun t T' => row1 r m' t fun t' => triv l m' T' fun S => k (t' :: S)) = true := h
    rw [nx_eq, nxx_eq] at h'
    obtain ⟨t, h1, ht⟩ := row1_use (e := e) _ _ _ h'
    obtain ⟨U, hk, hU⟩ := triv_use (e := e) l _ _ _ h1
    refine ⟨_, hk, ?_⟩
    rintro (_ | i) j hj
    · rw [R_zero] at hj
      rw [B_zero, show 0 + 1 + j = j + 1 by omega]
      have := ht j hj
      rwa [R_head, B_tail] at this
    · rw [R_succ] at hj
      rw [B_succ, show i + 1 + 1 + j = (i + 1 + j) + 1 by omega]
      have := hU i j hj
      rwa [R_tail, B_tail] at this

def Mt (e : ℕ) (W : List ℕ → ℕ → Prop) (i j s : ℕ) (v : Bool) : Prop := ∃ r, W r i ∧ W r j ∧ B e r s = v

theorem mk_use {e : ℕ} {W : List ℕ → ℕ → Prop} : ∀ (V C a b c d : List (List ℕ))
    (k : List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool), mk V C a b c d k = true →
    (∀ r j, B e (R C r) j = true → W (R V r) j) →
    ∃ a' b' c' d', k a' b' c' d' = true ∧
      (∀ i j, B e (R a' i) j = true → B e (R a i) j = true ∨ Mt e W i (i + 1 + j) i true) ∧
      (∀ i j, B e (R b' i) j = true → B e (R b i) j = true ∨ Mt e W i (i + 1 + j) i false) ∧
      (∀ i j, B e (R c' i) j = true → B e (R c i) j = true ∨ Mt e W i (i + 1 + j) (i + 1 + j) true) ∧
      (∀ i j, B e (R d' i) j = true → B e (R d i) j = true ∨ Mt e W i (i + 1 + j) (i + 1 + j) false)
  | [], C, a, b, c, d, k, h, _ => ⟨a, b, c, d, h, fun _ _ h => .inl h, fun _ _ h => .inl h, fun _ _ h => .inl h, fun _ _ h => .inl h⟩
  | v :: V, C, a, b, c, d, k, h, hW => by
    have h' : nxx C (fun r C' => zipk Nat.land r v fun u => zipk (fun x y => Nat.xor x (Nat.land x y)) r v fun w =>
      triv u r a fun a' => triv w r b fun b' => triv r u c fun c' => triv r w d fun d' => mk V C' a' b' c' d' k) = true := h
    rw [nxx_eq] at h'
    obtain ⟨u, h1, hu⟩ := zipk_b (e := e) (F := (· && ·)) (fun x y => tl x y e) h'
    obtain ⟨w, h1, hw⟩ := zipk_b (e := e) (F := fun x y => Bool.xor x (x && y)) (fun x y => by rw [tx, tl]) h1
    obtain ⟨a1, h1, ha⟩ := triv_use (e := e) _ _ _ _ h1
    obtain ⟨b1, h1, hb⟩ := triv_use (e := e) _ _ _ _ h1
    obtain ⟨c1, h1, hc⟩ := triv_use (e := e) _ _ _ _ h1
    obtain ⟨d1, h1, hd⟩ := triv_use (e := e) _ _ _ _ h1
    obtain ⟨a2, b2, c2, d2, hk, ha2, hb2, hc2, hd2⟩ := mk_use V C.tail a1 b1 c1 d1 k h1 (fun r j hj => by
      rw [R_tail] at hj
      have := hW (r + 1) j hj
      rwa [R_succ] at this)
    have hW0 : ∀ j, B e (C.headD []) j = true → W v j := fun j hj => by
      rw [R_head] at hj
      have := hW 0 j hj
      rwa [R_zero] at this
    have hu' : ∀ j, B e u j = true → W v j ∧ B e v j = true := fun j hj => by
      have := hu j hj
      rw [Bool.and_eq_true] at this
      exact ⟨hW0 j this.1, this.2⟩
    have hw' : ∀ j, B e w j = true → W v j ∧ B e v j = false := fun j hj => by
      have q := hw j hj
      have x2 : ∀ a b : Bool, Bool.xor a (a && b) = true → a = true ∧ b = false := by decide
      exact ⟨hW0 j (x2 _ _ q).1, (x2 _ _ q).2⟩
    refine ⟨a2, b2, c2, d2, hk, ?_, ?_, ?_, ?_⟩
    · intro i j hj
      rcases ha2 i j hj with q | q
      · rcases ha i j q with q | q
        · exact .inl q
        · rw [Bool.and_eq_true] at q
          exact .inr ⟨v, (hu' _ q.1).1, hW0 _ q.2, (hu' _ q.1).2⟩
      · exact .inr q
    · intro i j hj
      rcases hb2 i j hj with q | q
      · rcases hb i j q with q | q
        · exact .inl q
        · rw [Bool.and_eq_true] at q
          exact .inr ⟨v, (hw' _ q.1).1, hW0 _ q.2, (hw' _ q.1).2⟩
      · exact .inr q
    · intro i j hj
      rcases hc2 i j hj with q | q
      · rcases hc i j q with q | q
        · exact .inl q
        · rw [Bool.and_eq_true] at q
          exact .inr ⟨v, hW0 _ q.1, (hu' _ q.2).1, (hu' _ q.2).2⟩
      · exact .inr q
    · intro i j hj
      rcases hd2 i j hj with q | q
      · rcases hd i j q with q | q
        · exact .inl q
        · rw [Bool.and_eq_true] at q
          exact .inr ⟨v, hW0 _ q.1, (hw' _ q.2).1, (hw' _ q.2).2⟩
      · exact .inr q

theorem or1_use {e : ℕ} : ∀ (l : List ℕ) (a : ℕ) (k : ℕ → Bool), or1 l a k = true →
    ∃ b, k b = true ∧ (b.testBit e = true → a.testBit e = true ∨ ∃ j, B e l j = true)
  | [], a, k, h => ⟨a, h, fun h => .inl h⟩
  | x :: l, a, k, h => by
    have h' : fc (Nat.lor a x) (fun a' => or1 l a' k) = true := h
    rw [fc_eq] at h'
    obtain ⟨b, hk, hb⟩ := or1_use (e := e) l _ _ h'
    refine ⟨b, hk, fun h => ?_⟩
    rcases hb h with h | ⟨j, h⟩
    · rw [tor, Bool.or_eq_true] at h
      exact h.imp id fun h => ⟨0, by rwa [B_zero]⟩
    · exact .inr ⟨j + 1, by rwa [B_succ]⟩

theorem or2_use {e : ℕ} : ∀ (l : List (List ℕ)) (a : ℕ) (k : ℕ → Bool), or2 l a k = true →
    ∃ b, k b = true ∧ (b.testBit e = true → a.testBit e = true ∨ ∃ i j, B e (R l i) j = true)
  | [], a, k, h => ⟨a, h, fun h => .inl h⟩
  | x :: l, a, k, h => by
    have h' : or1 x a (fun a' => or2 l a' k) = true := h
    obtain ⟨c, h1, hc⟩ := or1_use (e := e) _ _ _ h'
    obtain ⟨b, hk, hb⟩ := or2_use (e := e) l _ _ h1
    refine ⟨b, hk, fun h => ?_⟩
    rcases hb h with h | ⟨i, j, h⟩
    · exact (hc h).imp id fun ⟨j, h⟩ => ⟨0, j, by rwa [R_zero]⟩
    · exact .inr ⟨i + 1, j, by rwa [R_succ]⟩

theorem dot_use {e : ℕ} : ∀ (d s : List ℕ) (a : ℕ) (k : ℕ → Bool), dot d s a k = true →
    ∃ b, k b = true ∧ (b.testBit e = true ↔ a.testBit e = true ∨ ∃ j, (B e d j && B e s j) = true)
  | [], s, a, k, h => ⟨a, h, fun h => .inl h, fun h => h.elim id fun ⟨j, h⟩ => by
      rw [B_nil] at h; exact absurd h Bool.false_ne_true⟩
  | x :: d, s, a, k, h => by
    have h' : nx s (fun y s' => fc (Nat.lor a (Nat.land x y)) fun a' => dot d s' a' k) = true := h
    rw [nx_eq, fc_eq] at h'
    obtain ⟨b, hk, hb⟩ := dot_use (e := e) d _ _ _ h'
    refine ⟨b, hk, ?_⟩
    rw [hb, tor, tl, B_head, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨j, h⟩)
      · exact .inl h
      · exact .inr ⟨0, by rwa [B_zero]⟩
      · exact .inr ⟨j + 1, by rwa [B_succ, ← B_tail]⟩
    · rintro (h | ⟨_ | j, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr (by rwa [B_zero] at h))
      · exact .inr ⟨j, by rwa [B_succ, ← B_tail] at h⟩

theorem row2_use {e p q : ℕ} : ∀ (d s D S : List ℕ) (k : List ℕ → List ℕ → Bool), row2 p q d s D S k = true →
    ∃ D' S', k D' S' = true ∧
      (∀ j, B e D' j = true → B e D j = true ∨ (p.testBit e && B e s j) = true ∨ (q.testBit e && B e d j) = true) ∧
      (∀ j, B e S' j = true → B e S j = true ∨ (p.testBit e && B e d j) = true ∨ (q.testBit e && B e s j) = true)
  | [], s, D, S, k, h => ⟨[], [], h, fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true,
      fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | x :: d, s, D, S, k, h => by
    have h' : nx s (fun y s' => nx D fun u D' => nx S fun v S' =>
      fc (Nat.lor u (Nat.lor (Nat.land p y) (Nat.land q x))) fun u' =>
      fc (Nat.lor v (Nat.lor (Nat.land p x) (Nat.land q y))) fun v' => row2 p q d s' D' S' fun l r => k (u' :: l) (v' :: r)) = true := h
    rw [nx_eq, nx_eq, nx_eq, fc_eq, fc_eq] at h'
    obtain ⟨D', S', hk, hD, hS⟩ := row2_use (e := e) d _ _ _ _ h'
    refine ⟨_, _, hk, ?_, ?_⟩
    · rintro (_ | j) hj
      · rw [B_zero, tor, tor, tl, tl, B_head, B_head, Bool.or_eq_true, Bool.or_eq_true] at hj
        rwa [B_zero]
      · rw [B_succ] at hj ⊢
        have := hD j hj
        rwa [B_tail, B_tail] at this
    · rintro (_ | j) hj
      · rw [B_zero, tor, tor, tl, tl, B_head, B_head, Bool.or_eq_true, Bool.or_eq_true] at hj
        rwa [B_zero]
      · rw [B_succ] at hj ⊢
        have := hS j hj
        rwa [B_tail, B_tail] at this

theorem tri2_use {e : ℕ} : ∀ (d s : List ℕ) (D S : List (List ℕ)) (k : List (List ℕ) → List (List ℕ) → Bool),
    tri2 d s D S k = true → ∃ D' S', k D' S' = true ∧
      (∀ i j, B e (R D' i) j = true → B e (R D i) j = true ∨ (B e d i && B e s (i + 1 + j)) = true ∨
        (B e s i && B e d (i + 1 + j)) = true) ∧
      (∀ i j, B e (R S' i) j = true → B e (R S i) j = true ∨ (B e d i && B e d (i + 1 + j)) = true ∨
        (B e s i && B e s (i + 1 + j)) = true)
  | [], s, D, S, k, h => ⟨[], [], h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true,
      fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | p :: d, s, D, S, k, h => by
    have h' : nx s (fun q s' => nxx D fun Dr D' => nxx S fun Sr S' =>
      row2 p q d s' Dr Sr fun a b => tri2 d s' D' S' fun l r => k (a :: l) (b :: r)) = true := h
    rw [nx_eq, nxx_eq, nxx_eq] at h'
    obtain ⟨a, b, h1, ha, hb⟩ := row2_use (e := e) _ _ _ _ _ h'
    obtain ⟨D', S', hk, hD, hS⟩ := tri2_use (e := e) d _ _ _ _ h1
    refine ⟨_, _, hk, ?_, ?_⟩
    · rintro (_ | i) j hj
      · rw [R_zero] at hj
        have := ha j hj
        rw [R_head, B_tail, B_head] at this
        rwa [B_zero, show 0 + 1 + j = j + 1 by omega, B_succ]
      · rw [R_succ] at hj
        have := hD i j hj
        rw [R_tail, B_tail, B_tail] at this
        rwa [B_succ, show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, B_succ]
    · rintro (_ | i) j hj
      · rw [R_zero] at hj
        have := hb j hj
        rw [R_head, B_tail, B_head] at this
        rwa [B_zero, show 0 + 1 + j = j + 1 by omega, B_succ]
      · rw [R_succ] at hj
        have := hS i j hj
        rw [R_tail, B_tail, B_tail] at this
        rwa [B_succ, show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, B_succ]

theorem bip_use {e : ℕ} : ∀ (n : ℕ) (D S : List (List ℕ)) (b : ℕ) (k : ℕ → Bool) (c : ℕ → Bool), bip n D S b k = true →
    (∀ i j, B e (R D i) j = true → c i ≠ c (i + 1 + j)) → (∀ i j, B e (R S i) j = true → c i = c (i + 1 + j)) →
    b.testBit e = false → ∃ b', k b' = true ∧ b'.testBit e = false
  | 0, D, S, b, k, c, h, _, _, hb => ⟨b, h, hb⟩
  | n + 1, D, S, b, k, c, h, hD, hS, hb => by
    have h' : nxx D (fun d D' => nxx S fun s S' => dot d s b fun b' => tri2 d s D' S' fun D'' S'' => bip n D'' S'' b' k) = true := h
    rw [nxx_eq, nxx_eq] at h'
    obtain ⟨b', h1, hb'⟩ := dot_use (e := e) _ _ _ _ h'
    obtain ⟨D', S', h2, hD', hS'⟩ := tri2_use (e := e) _ _ _ _ _ h1
    simp only [R_head] at hb'
    simp only [R_head, R_tail] at hD' hS'
    have hd : ∀ j, B e (R D 0) j = true → c 0 ≠ c (j + 1) := fun j hj => by
      have := hD 0 j hj; rwa [show 0 + 1 + j = j + 1 by omega] at this
    have hs : ∀ j, B e (R S 0) j = true → c 0 = c (j + 1) := fun j hj => by
      have := hS 0 j hj; rwa [show 0 + 1 + j = j + 1 by omega] at this
    have b2 : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    refine bip_use (e := e) n D' S' b' k (fun i => c (i + 1)) h2 ?_ ?_ ?_
    · intro i j hj
      show c (i + 1) ≠ c (i + 1 + j + 1)
      rcases hD' i j hj with h | h | h
      · have := hD (i + 1) j h
        rwa [show i + 1 + 1 + j = i + 1 + j + 1 by omega] at this
      · rw [Bool.and_eq_true] at h
        intro q
        exact hd i h.1 ((hs _ h.2).trans q.symm)
      · rw [Bool.and_eq_true] at h
        intro q
        exact hd _ h.2 ((hs i h.1).trans q)
    · intro i j hj
      show c (i + 1) = c (i + 1 + j + 1)
      rcases hS' i j hj with h | h | h
      · have := hS (i + 1) j h
        rwa [show i + 1 + 1 + j = i + 1 + j + 1 by omega] at this
      · rw [Bool.and_eq_true] at h
        exact b2 _ _ _ (hd i h.1) (hd _ h.2)
      · rw [Bool.and_eq_true] at h
        exact (hs i h.1).symm.trans (hs _ h.2)
    · rw [Bool.eq_false_iff]
      intro q
      rcases hb'.1 q with q | ⟨j, q⟩
      · rw [hb] at q; exact Bool.false_ne_true q
      · rw [Bool.and_eq_true] at q
        exact hd j q.1 (hs j q.2)

theorem bip_out {e : ℕ} : ∀ (n : ℕ) (D S : List (List ℕ)) (b : ℕ) (k : ℕ → Bool), bip n D S b k = true →
    ∃ b', k b' = true ∧ (b'.testBit e = true ∨ b'.testBit e = false)
  | 0, _, _, b, _, h => ⟨b, h, by cases b.testBit e <;> simp⟩
  | n + 1, D, S, b, k, h => by
    have h' : nxx D (fun d D' => nxx S fun s S' => dot d s b fun b' => tri2 d s D' S' fun D'' S'' => bip n D'' S'' b' k) = true := h
    rw [nxx_eq, nxx_eq] at h'
    obtain ⟨b', h1, _⟩ := dot_use (e := e) _ _ _ _ h'
    obtain ⟨D', S', h2, _⟩ := tri2_use (e := e) _ _ _ _ _ h1
    exact bip_out n D' S' b' k h2

theorem fl_use {n M m1 m2 f e : ℕ} {D : List (List ℕ)} {k : ℕ → Bool} {X : ℕ → ℕ → Prop} (h : fl n M m1 m2 f D k = true)
    (hM : M.testBit e = true) (hcf : ∀ i j, B e (R D i) j = true → X i (i + 1 + j)) : ∃ d, k d = true ∧ (d.testBit e = true →
      f.testBit e = false ∨ (m1.testBit e = true ∧ ∃ i j, i ≠ j ∧ X i j) ∨
      (m2.testBit e = true ∧ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ X i j ∧ c i = c j)) := by
  unfold fl at h
  obtain ⟨any, h, hany⟩ := or2_use (e := e) _ _ _ h
  have ha : any.testBit e = true → ∃ i j, i ≠ j ∧ X i j := fun hd => by
    rcases hany hd with q | ⟨i, j, q⟩
    · rw [Nat.zero_testBit] at q; exact absurd q Bool.false_ne_true
    · exact ⟨i, i + 1 + j, by omega, hcf i j q⟩
  have hcalc : ∀ bad : ℕ, (Nat.lor (Nat.xor M f) (Nat.lor (Nat.land m1 any) (Nat.land m2 bad))).testBit e = true →
      f.testBit e = false ∨ (m1.testBit e = true ∧ any.testBit e = true) ∨ (m2.testBit e = true ∧ bad.testBit e = true) := by
    intro bad hd
    rw [tor, tor, tx, tl, tl, hM, Bool.true_xor, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      Bool.and_eq_true] at hd
    exact hd
  by_cases hc : ∃ c : ℕ → Bool, ∀ i j, i ≠ j → X i j → c i ≠ c j
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨bad, h, hbad⟩ := bip_use (e := e) n D [] 0 _ c h (fun i j hj => hc _ _ (by omega) (hcf i j hj))
      (fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true) (Nat.zero_testBit e)
    rw [fc_eq] at h
    refine ⟨_, h, fun hd => ?_⟩
    rcases hcalc bad hd with q | q | q
    · exact .inl q
    · exact .inr (.inl ⟨q.1, ha q.2⟩)
    · rw [hbad] at q; exact absurd q.2 Bool.false_ne_true
  · push_neg at hc
    obtain ⟨bad, h, _⟩ := bip_out (e := e) n D [] 0 _ h
    rw [fc_eq] at h
    refine ⟨_, h, fun hd => ?_⟩
    rcases hcalc bad hd with q | q | q
    · exact .inl q
    · exact .inr (.inl ⟨q.1, ha q.2⟩)
    · exact .inr (.inr ⟨q.1, fun c => by
        obtain ⟨i, j, h1, h2, h3⟩ := hc c
        exact ⟨i, j, h1, h2, h3⟩⟩)

def Cf (e : ℕ) (P Q : List (List ℕ)) (i j : ℕ) : Prop :=
  (∃ a ∈ P, (∃ b ∈ Q, Cr e (· && ·) a b i) ∧ ∃ b ∈ Q, Cr e (· && ·) a b j) ∧
    ∃ b ∈ Q, (∃ a ∈ P, Cr e (· && ·) a b i) ∧ ∃ a ∈ P, Cr e (· && ·) a b j

theorem ev_use {n M m1 m2 e : ℕ} {P Q : List (List ℕ)} {k : ℕ → Bool} (h : ev n M m1 m2 P Q k = true)
    (hM : M.testBit e = true) : ∃ d, k d = true ∧ (d.testBit e = true →
      (∃ a ∈ P, ∃ b ∈ Q, ∀ j, Gd e (· && ·) a b j = false) ∨
      (m1.testBit e = true ∧ ∃ i j, i ≠ j ∧ Cf e P Q i j) ∨
      (m2.testBit e = true ∧ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ Cf e P Q i j ∧ c i = c j)) := by
  unfold ev at h
  obtain ⟨X, Y, f, h, hX, hY, hf⟩ := lx_use (F := (· && ·)) (fun u v => tl u v e) hM _ _ _ _ h
  obtain ⟨TX, h, hTX⟩ := trif_use (e := e) _ _ _ h
  obtain ⟨TY, h, hTY⟩ := trif_use (e := e) _ _ _ h
  obtain ⟨D, h, hD⟩ := zz_use (F := (· && ·)) (fun u v => tl u v e) _ _ _ h
  have hcf : ∀ i j, B e (R D i) j = true → Cf e P Q i (i + 1 + j) := by
    intro i j hj
    have h12 := hD i j hj
    rw [Bool.and_eq_true] at h12
    obtain ⟨h1, h2⟩ := h12
    constructor
    · rcases hTX i j h1 with h | ⟨r, h⟩
      · rw [R_nil, B_nil] at h; exact absurd h Bool.false_ne_true
      · rw [Bool.and_eq_true] at h
        exact ⟨_, (hX r _ h.1).1, (hX r _ h.1).2, (hX r _ h.2).2⟩
    · rcases hTY i j h2 with h | ⟨r, h⟩
      · rw [R_nil, B_nil] at h; exact absurd h Bool.false_ne_true
      · rw [Bool.and_eq_true] at h
        rcases hY r _ h.1 with q | q
        · rw [R_nil, B_nil] at q; exact absurd q Bool.false_ne_true
        · rcases hY r _ h.2 with q' | q'
          · rw [R_nil, B_nil] at q'; exact absurd q' Bool.false_ne_true
          · exact ⟨_, q.1, q.2, q'.2⟩
  obtain ⟨d, h, hd⟩ := fl_use h hM hcf
  refine ⟨d, h, fun q => (hd q).imp (fun q => ?_) id⟩
  rcases hf q with q | q
  · rw [hM] at q; exact absurd q.symm Bool.false_ne_true
  · exact q

def Cx (e : ℕ) (P Q : List (List ℕ)) (r : List ℕ) (i : ℕ) : Prop :=
  (r ∈ P ∧ ∃ b ∈ Q, Cr e Bool.xor r b i) ∨ (r ∈ Q ∧ ∃ a ∈ P, Cr e Bool.xor a r i)

def Cf2 (e : ℕ) (P Q : List (List ℕ)) (i j : ℕ) : Prop :=
  ∃ r r', Cx e P Q r i ∧ Cx e P Q r j ∧ Cx e P Q r' i ∧ Cx e P Q r' j ∧ (B e r i ≠ B e r' i ∨ B e r j ≠ B e r' j)

theorem ev2_use {n M m1 m2 e : ℕ} {P Q : List (List ℕ)} {k : ℕ → Bool} (h : ev2 n M m1 m2 P Q k = true)
    (hM : M.testBit e = true) : ∃ d, k d = true ∧ (d.testBit e = true →
      (∃ a ∈ P, ∃ b ∈ Q, ∀ j, Gd e Bool.xor a b j = false) ∨
      (m1.testBit e = true ∧ ∃ i j, i ≠ j ∧ Cf2 e P Q i j) ∨
      (m2.testBit e = true ∧ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ Cf2 e P Q i j ∧ c i = c j)) := by
  unfold ev2 at h
  obtain ⟨X, Y, f, h, hX, hY, hf⟩ := lx_use (F := Bool.xor) (fun u v => tx u v e) hM _ _ _ _ h
  obtain ⟨a, b, c, d, h, ha, hb, hc, hd⟩ := mk_use (e := e) (W := Cx e P Q) _ _ _ _ _ _ _ h
    (fun r j hj => .inl (hX r j hj))
  obtain ⟨a', b', c', d', h, ha', hb', hc', hd'⟩ := mk_use (e := e) (W := Cx e P Q) _ _ _ _ _ _ _ h
    (fun r j hj => (hY r j hj).elim (fun q => by rw [R_nil, B_nil] at q; exact absurd q Bool.false_ne_true) .inr)
  obtain ⟨x, h, hx⟩ := zz_use (F := (· && ·)) (fun u v => tl u v e) _ _ _ h
  obtain ⟨y, h, hy⟩ := zz_use (F := (· && ·)) (fun u v => tl u v e) _ _ _ h
  obtain ⟨D, h, hD⟩ := zz_use (F := (· || ·)) (fun u v => tor u v e) _ _ _ h
  have nn : ∀ {p : Prop} (i j : ℕ), B e (R [] i) j = true → p := fun i j q => by
    rw [R_nil, B_nil] at q; exact absurd q Bool.false_ne_true
  have hcf : ∀ i j, B e (R D i) j = true → Cf2 e P Q i (i + 1 + j) := by
    intro i j hj
    have h12 := hD i j hj
    rw [Bool.or_eq_true] at h12
    rcases h12 with q | q
    · have q := hx i j q
      rw [Bool.and_eq_true] at q
      obtain ⟨r, r1, r2, r3⟩ := (ha' i j q.1).elim (fun q => (ha i j q).elim (nn i j) id) id
      obtain ⟨s, s1, s2, s3⟩ := (hb' i j q.2).elim (fun q => (hb i j q).elim (nn i j) id) id
      exact ⟨r, s, r1, r2, s1, s2, .inl (by rw [r3, s3]; decide)⟩
    · have q := hy i j q
      rw [Bool.and_eq_true] at q
      obtain ⟨r, r1, r2, r3⟩ := (hc' i j q.1).elim (fun q => (hc i j q).elim (nn i j) id) id
      obtain ⟨s, s1, s2, s3⟩ := (hd' i j q.2).elim (fun q => (hd i j q).elim (nn i j) id) id
      exact ⟨r, s, r1, r2, s1, s2, .inr (by rw [r3, s3]; decide)⟩
  obtain ⟨d, h, hd⟩ := fl_use h hM hcf
  refine ⟨d, h, fun q => (hd q).imp (fun q => ?_) id⟩
  rcases hf q with q | q
  · rw [hM] at q; exact absurd q.symm Bool.false_ne_true
  · exact q

noncomputable def mapk (f : ℕ → ℕ) (l : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k []) (fun a _ ih k => fc (f a) fun x => ih fun t => k (x :: t)) l

noncomputable def rp (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.succ (Nat.mul (Nat.pow 2 s) ih)) n

noncomputable def cat (m : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add (Nat.mod x (Nat.pow 2 m)) (Nat.mul (Nat.pow 2 m) ih)) l

noncomputable def len (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

noncomputable def flat (t : BinaryTree ℕ) : List ℕ → List ℕ :=
  BinaryTree.rec (motive := fun _ => List ℕ → List ℕ) (fun a => a) (fun c _ _ l r a => l (c :: r a)) t

noncomputable def tmem (t : BinaryTree ℕ) : ℕ → Bool :=
  BinaryTree.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun c _ _ l r x => bif Nat.beq x c then true else bif Nat.ble x c then l x else r x) t

noncomputable def look (L : List (ℕ × BinaryTree ℕ)) (x : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ ih => bif Nat.ble x p.1 then tmem p.2 x else ih) L

def fld (N c i : ℕ) : ℕ := Nat.mod (Nat.shiftRight c (Nat.mul N i)) (Nat.pow 2 N)

def put (N c g sh : ℕ) : ℕ :=
  Nat.add (Nat.mod c (Nat.pow 2 sh)) (Nat.mul (Nat.pow 2 sh) (Nat.add g (Nat.mul (Nat.pow 2 N) (Nat.shiftRight c sh))))

noncomputable def ins (N n : ℕ) : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → Bool) → Bool) (fun _ _ _ _ => false) (fun _ ih c g i k =>
    bif Nat.ble g (fld N c i) then ih c g (Nat.succ i) k else fc (put N c g (Nat.mul N i)) k) n

def rem (N c i : ℕ) : ℕ :=
  Nat.add (Nat.mod c (Nat.pow 2 (Nat.mul N i))) (Nat.mul (Nat.pow 2 (Nat.mul N i)) (Nat.shiftRight c (Nat.mul N (Nat.succ i))))

def nw (O o a b : ℕ) : ℕ := bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor O a

noncomputable def kid (N n : ℕ) (t : List (ℕ × BinaryTree ℕ)) (ty o i j c : ℕ) : Bool :=
  fc (fld N c i) fun a => fc (fld N c j) fun b => fc (nw (Nat.sub (Nat.pow 2 N) 1) o a b) fun g =>
  bif Nat.beq ty 0 then fc (rem N c j) fun c' => fc (rem N c' i) fun c'' => ins N (Nat.succ n) c'' g 0 (look t) else
  bif Nat.beq ty 1 then fc (rem N c i) fun c' => ins N (Nat.succ (Nat.succ n)) c' g 0 (look t) else
  bif Nat.beq ty 2 then fc (rem N c j) fun c' => ins N (Nat.succ (Nat.succ n)) c' g 0 (look t) else
  ins N (Nat.succ (Nat.succ (Nat.succ n))) c g 0 (look t)

noncomputable def bits (f : ℕ → Bool) (m : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => Nat.beq x 0) (fun _ ih x => bif Nat.beq x 0 then true else
    fc (Nat.log2 x) fun i => bif f i then ih (Nat.sub x (Nat.pow 2 i)) else false) m

noncomputable def prs (m : ℕ) (f : ℕ → ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun a k => k a) (fun p _ ih a k =>
    bif fc (Nat.mod a (Nat.pow 2 m)) (fun x => bif Nat.beq x 0 then true else f p.1 p.2 x) then
      fc (Nat.shiftRight a m) fun a' => ih a' k else false) l

noncomputable def ops (N n S m B : ℕ) (PR : List (ℕ × ℕ)) (q : ℕ × List (ℕ × BinaryTree ℕ)) (OP : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun a k => k a) (fun o _ ih a k =>
    prs m (fun i j x => bits (fun r => fc (Nat.mod (Nat.shiftRight B (Nat.mul S r)) (Nat.pow 2 S)) (kid N n q.2 q.1 o i j)) m x) PR a
      fun a' => ih a' k) OP

noncomputable def surv (N n S m B : ℕ) (PR : List (ℕ × ℕ)) (OP : List ℕ) (T : List (ℕ × List (ℕ × BinaryTree ℕ))) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun q _ ih a => ops N n S m B PR q OP a ih) T

noncomputable def lane (N B U MM R1 R2 Ro Rt L1 O1 : ℕ) (OP SN IA IB KP : List ℕ) (x : ℕ) (ne : List ℕ) (nz nf : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → Bool) : Bool :=
  mapk (fun s => Nat.mul (Nat.mod (Nat.land (Nat.shiftRight B (Nat.add (Nat.mul N s) x)) U) MM) R1) SN fun W =>
  dot W IA 0 fun a => dot W IB 0 fun b =>
  fc (cat L1 (OP.map fun o => nw O1 o a b)) fun g =>
  zipk (fun w d => Nat.lor d (Nat.xor g (Nat.mul w Ro))) W ne fun ne' =>
  fc (Nat.lor nz g) fun nz' => fc (Nat.land nf g) fun nf' =>
  zipk (fun w kp => Nat.land (Nat.mul w R2) kp) W KP fun V => fc (Nat.mul g Rt) fun g' => k (g' :: V) ne' nz' nf'

noncomputable def cols (f : ℕ → List ℕ → ℕ → ℕ → (List ℕ → List ℕ → ℕ → ℕ → Bool) → Bool) (l : List ℕ) :
    List ℕ → ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → ℕ → Bool) → Bool)
    (fun ne nz nf k => k [] ne nz nf) (fun x _ ih ne nz nf k => f x ne nz nf fun r ne' nz' nf' =>
      ih ne' nz' nf' fun R ne nz nf => k (r :: R) ne nz nf) l

noncomputable def ngl (M : ℕ) (Q : List (List ℕ)) : (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List ℕ) → Bool) → Bool) (fun k => k []) (fun r _ ih k =>
    mapk (Nat.xor M) r fun r' => ih fun t => k (r' :: t)) Q

noncomputable def pat (f : ℕ × ℕ → ℕ) (m s : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  cat m (l.map fun p => bif Nat.beq (f p) s then Nat.sub (Nat.pow 2 m) 1 else 0)

def d1 (ty : ℕ) : Bool := bif Nat.beq ty 0 then true else Nat.beq ty 1
def d2 (ty : ℕ) : Bool := bif Nat.beq ty 0 then true else Nat.beq ty 2

def kpt (O1 a b ty : ℕ) : ℕ := Nat.xor O1 (Nat.lor (bif d1 ty then a else 0) (bif d2 ty then b else 0))

def mo (ty : ℕ) : ℕ := bif Nat.beq ty 0 then 0 else bif Nat.beq ty 3 then 2 else 1

noncomputable def msk (s c L2 M2 : ℕ) (T : List (ℕ × List (ℕ × BinaryTree ℕ))) : ℕ :=
  cat L2 (T.map fun q => bif Nat.ble s (Nat.add (mo q.1) c) then M2 else 0)

noncomputable def chunk (N l S s nf0 : ℕ) (PR : List (ℕ × ℕ)) (OP SN PX PY : List ℕ) (T : List (ℕ × List (ℕ × BinaryTree ℕ)))
    (t : BinaryTree ℕ) : Bool :=
  fc (len (flat t [])) fun m => bif (bif Nat.ble (Nat.succ (Nat.succ m)) S then Nat.ble (Nat.mul N l) S else false) then
  fc (Nat.mul m PR.length) fun L1 => fc (Nat.mul OP.length L1) fun L2 => fc (rp m PR.length) fun R1 => fc (rp L1 OP.length) fun Ro =>
  fc (rp L2 T.length) fun Rt => fc (Nat.mul Ro Rt) fun R2 => fc (Nat.sub (Nat.pow 2 L1) 1) fun O1 =>
  fc (Nat.sub (Nat.pow 2 L2) 1) fun M2 => fc (Nat.sub (Nat.pow 2 (Nat.mul L2 T.length)) 1) fun M =>
  fc (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1) fun MM => fc (rp S m) fun U => fc (cat S (flat t [])) fun B =>
  mapk (fun s => pat Prod.fst m s PR) SN fun IA => mapk (fun s => pat Prod.snd m s PR) SN fun IB =>
  zipk (fun a b => cat L2 (T.map fun q => Nat.mul (kpt O1 a b q.1) Ro)) IA IB fun KP =>
  cols (lane N B U MM R1 R2 Ro Rt L1 O1 OP SN IA IB KP) PX [] 0 (Nat.mul nf0 M2) fun P ne nz nf =>
  cols (lane N B U MM R1 R2 Ro Rt L1 O1 OP SN IA IB KP) PY ne nz nf fun Q ne nz nf => ngl M Q fun Q' =>
  mapk (Nat.xor M2) ne fun ne => or1 ne (Nat.lor (Nat.xor M2 nz) nf) fun dup =>
  fc (Nat.mul (Nat.mod dup (Nat.pow 2 L2)) Rt) fun dup' =>
  fc (msk s 1 L2 M2 T) fun A1 => fc (msk s 2 L2 M2 T) fun A2 =>
  ev (Nat.succ l) M A1 A2 P Q' fun dA =>
  bif Nat.ble s 1 then
    fc (Nat.xor M (Nat.land M (Nat.lor dA dup'))) fun alive => surv N (Nat.sub l 2) S m B PR OP T alive
  else fc (msk s 3 L2 M2 T) fun A3 =>
    ev2 (Nat.succ l) M A2 A3 P Q fun dB =>
    fc (Nat.xor M (Nat.land M (Nat.lor (Nat.land dA (Nat.lor A1 dB)) dup'))) fun alive =>
      surv N (Nat.sub l 2) S m B PR OP T alive else false

theorem add_bit {m a x : ℕ} (hx : x < 2 ^ m) (j : ℕ) :
    (Nat.add x (Nat.mul (Nat.pow 2 m) a)).testBit j = if j < m then x.testBit j else a.testBit (j - m) := by
  have := Nat.testBit_two_pow_mul_add a hx j
  rw [Nat.add_comm] at this
  exact this

theorem mod_bit (x m j : ℕ) : (Nat.mod x (Nat.pow 2 m)).testBit j = (decide (j < m) && x.testBit j) :=
  Nat.testBit_mod_two_pow x m j

theorem mod_lt' (x m : ℕ) : Nat.mod x (Nat.pow 2 m) < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem shr_bit (x m j : ℕ) : (Nat.shiftRight x m).testBit j = x.testBit (m + j) := Nat.testBit_shiftRight x

theorem one_bit (n j : ℕ) : (Nat.sub (Nat.pow 2 n) 1).testBit j = decide (j < n) := Nat.testBit_two_pow_sub_one n j

theorem cat_cons (m x : ℕ) (l : List ℕ) :
    cat m (x :: l) = Nat.add (Nat.mod x (Nat.pow 2 m)) (Nat.mul (Nat.pow 2 m) (cat m l)) := rfl

theorem cat_bit {m i : ℕ} (hi : i < m) : ∀ (l : List ℕ) (p : ℕ), (cat m l).testBit (p * m + i) = (l.getD p 0).testBit i
  | [], p => by
    show (0 : ℕ).testBit _ = _
    simp
  | x :: l, p => by
    rw [cat_cons, add_bit (mod_lt' x m)]
    cases p with
    | zero => rw [Nat.zero_mul, Nat.zero_add, if_pos hi, mod_bit]; simp [hi]
    | succ p =>
      have e : (p + 1) * m + i = m + (p * m + i) := by ring
      rw [if_neg (by rw [e]; omega), e, Nat.add_sub_cancel_left, cat_bit hi l p]
      simp

theorem cat_lt (m : ℕ) : ∀ l : List ℕ, cat m l < 2 ^ (m * l.length)
  | [] => by show 0 < _; simp
  | x :: l => by
    rw [cat_cons, List.length_cons, Nat.mul_succ, pow_add]
    have h1 := mod_lt' x m
    have h2 := cat_lt m l
    show Nat.mod x (Nat.pow 2 m) + 2 ^ m * cat m l < _
    nlinarith

theorem mul_rp_succ (x s n : ℕ) : x * rp s (n + 1) = Nat.add x (Nat.mul (Nat.pow 2 s) (x * rp s n)) := by
  show x * (2 ^ s * rp s n + 1) = x + 2 ^ s * (x * rp s n)
  ring

theorem rp_bit {x m i : ℕ} (hx : x < 2 ^ m) (hi : i < m) : ∀ {n p : ℕ}, p < n → (Nat.mul x (rp m n)).testBit (p * m + i) = x.testBit i
  | 0, p, h => absurd h (by omega)
  | n + 1, p, h => by
    show (x * rp m (n + 1)).testBit _ = _
    rw [mul_rp_succ, add_bit hx]
    cases p with
    | zero => rw [Nat.zero_mul, Nat.zero_add, if_pos hi]
    | succ p =>
      have e : (p + 1) * m + i = m + (p * m + i) := by ring
      rw [if_neg (by rw [e]; omega), e, Nat.add_sub_cancel_left]
      exact rp_bit hx hi (by omega)

theorem rp_lt {x m : ℕ} (hx : x < 2 ^ m) : ∀ n : ℕ, Nat.mul x (rp m n) < 2 ^ (m * n)
  | 0 => by show x * 0 < _; simp
  | n + 1 => by
    show x * rp m (n + 1) < _
    rw [mul_rp_succ, Nat.mul_succ, pow_add]
    have := rp_lt hx n
    show x + 2 ^ m * (x * rp m n) < _
    have h2 : x * rp m n < 2 ^ (m * n) := this
    nlinarith

theorem rp_ge {m n j : ℕ} (h : m * n ≤ j) (hm : 0 < m) : (rp m n).testBit j = false := by
  have h1 : (1 : ℕ) < 2 ^ m := Nat.one_lt_two_pow (by omega)
  have := rp_lt h1 n
  rw [show Nat.mul 1 (rp m n) = rp m n from Nat.one_mul _] at this
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h))

theorem dig {S p : ℕ} (hp : p < S) (cs : List ℕ) (hS : cs.length + 2 ≤ S) :
    ∀ v, v = Nat.mod (Nat.land (Nat.shiftRight (cat S cs) p) (rp S cs.length)) (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1) →
      v < 2 ^ cs.length ∧ ∀ i, v.testBit i = (cs.getD i 0).testBit p := by
  set bl : List ℕ := cs.map fun c => (c.testBit p).toNat with hbl
  have hT : Nat.land (Nat.shiftRight (cat S cs) p) (rp S cs.length) = cat S bl := by
    apply Nat.eq_of_testBit_eq
    intro j
    have hS0 : 0 < S := by omega
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < S ∧ j = q * S + r :=
      ⟨j / S, j % S, Nat.mod_lt _ hS0, by rw [Nat.mul_comm]; exact (Nat.div_add_mod j S).symm⟩
    rw [tl, shr_bit, cat_bit hr]
    have hb : (bl.getD q 0).testBit r = (decide (r = 0) && (cs.getD q 0).testBit p) := by
      rw [hbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases cs[q]? with
      | none => simp
      | some c =>
        show ((c.testBit p).toNat).testBit r = _
        rcases r with _ | r
        · cases h : c.testBit p <;> simp [h]
        · cases h : c.testBit p <;> simp [h, Nat.testBit_succ]
    rw [hb]
    by_cases hq : q < cs.length
    · have h1 : (1 : ℕ) < 2 ^ S := Nat.one_lt_two_pow (by omega)
      have := rp_bit h1 hr hq
      rw [show Nat.mul 1 (rp S cs.length) = rp S cs.length from Nat.one_mul _] at this
      rw [this]
      rcases r with _ | r
      · rw [Nat.add_zero, Nat.add_comm, cat_bit hp]
        simp
      · rw [show (1 : ℕ).testBit (r + 1) = false by simp [Nat.testBit_succ]]
        simp
    · rw [rp_ge (by nlinarith) hS0, List.getD_eq_default _ _ (by omega)]
      simp
  have hmod : ∀ l : List ℕ, cat S (l.map fun c => (c.testBit p).toNat) ≡ cat 1 (l.map fun c => (c.testBit p).toNat)
      [MOD 2 ^ (S - 1) - 1] := by
    intro l
    induction l with
    | nil => exact Nat.ModEq.refl _
    | cons c l ih =>
      rw [List.map_cons, cat_cons, cat_cons]
      have hb : (c.testBit p).toNat < 2 := by cases c.testBit p <;> simp
      have e1 : Nat.mod (c.testBit p).toNat (Nat.pow 2 S) = (c.testBit p).toNat :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le hb (by
          show 2 ≤ 2 ^ S
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)))
      have e2 : Nat.mod (c.testBit p).toNat (Nat.pow 2 1) = (c.testBit p).toNat := Nat.mod_eq_of_lt hb
      rw [e1, e2]
      refine Nat.ModEq.add_left _ (Nat.ModEq.mul ?_ ih)
      show 2 ^ S ≡ 2 ^ 1 [MOD _]
      have h2 : 2 ^ S = 2 * (2 ^ (S - 1) - 1) + 2 := by
        have : 2 ^ S = 2 * 2 ^ (S - 1) := by rw [← pow_succ']; congr 1; omega
        have h1 : 1 ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
        omega
      rw [h2]
      show (2 * (2 ^ (S - 1) - 1) + 2) % _ = 2 ^ 1 % _
      rw [Nat.mul_add_mod_self_right, pow_one]
  intro v hv
  rw [hT] at hv
  have hlt : cat 1 bl < 2 ^ cs.length := by
    have := cat_lt 1 bl
    rwa [Nat.one_mul, hbl, List.length_map] at this
  have hle : 2 ^ cs.length ≤ 2 ^ (S - 1) - 1 := by
    have h1 : 2 ^ cs.length ≤ 2 ^ (S - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (S - 1) = 2 * 2 ^ (S - 2) := by rw [← pow_succ']; congr 1; omega
    have h3 : 1 ≤ 2 ^ (S - 2) := Nat.one_le_two_pow
    omega
  have hv' : v = cat 1 bl := by
    rw [hv]
    have h1 : cat S bl % (2 ^ (S - 1) - 1) = cat 1 bl % (2 ^ (S - 1) - 1) := hmod cs
    exact h1.trans (Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle))
  refine ⟨hv' ▸ hlt, fun i => ?_⟩
  rw [hv']
  have := cat_bit (m := 1) (i := 0) (by norm_num) bl i
  rw [Nat.mul_one, Nat.add_zero] at this
  rw [this, hbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases cs[i]? with
  | none => simp
  | some c => cases h : c.testBit p <;> simp [h]

theorem mapk_eq (f : ℕ → ℕ) : ∀ (l : List ℕ) (k : List ℕ → Bool), mapk f l k = k (l.map f)
  | [], _ => rfl
  | a :: l, k => by
    show fc (f a) (fun x => mapk f l fun t => k (x :: t)) = _
    rw [fc_eq, mapk_eq f l]; rfl

theorem getD_map (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) (h : j < l.length) : (l.map f).getD j 0 = f (l.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem dot_lt {m : ℕ} : ∀ (d s : List ℕ) (a : ℕ) (k : ℕ → Bool), dot d s a k = true → a < 2 ^ m →
    (∀ j, d.getD j 0 < 2 ^ m) → ∃ b, k b = true ∧ b < 2 ^ m ∧ ∀ e, (b.testBit e = true ↔ a.testBit e = true ∨
      ∃ j, (B e d j && B e s j) = true)
  | [], s, a, k, h, ha, _ => ⟨a, h, ha, fun e => ⟨fun h => .inl h, fun h => h.elim id fun ⟨j, h⟩ => by
      rw [B_nil] at h; exact absurd h Bool.false_ne_true⟩⟩
  | x :: d, s, a, k, h, ha, hd => by
    have h' : nx s (fun y s' => fc (Nat.lor a (Nat.land x y)) fun a' => dot d s' a' k) = true := h
    rw [nx_eq, fc_eq] at h'
    have hx : x < 2 ^ m := by simpa using hd 0
    obtain ⟨b, hk, hl, hb⟩ := dot_lt d _ _ _ h'
      (Nat.or_lt_two_pow ha (lt_of_le_of_lt Nat.and_le_left hx)) (fun j => by simpa using hd (j + 1))
    refine ⟨b, hk, hl, fun e => ?_⟩
    rw [hb e, tor, tl, B_head, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨j, h⟩)
      · exact .inl h
      · exact .inr ⟨0, by rwa [B_zero]⟩
      · exact .inr ⟨j + 1, by rwa [B_succ, ← B_tail]⟩
    · rintro (h | ⟨_ | j, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr (by rwa [B_zero] at h))
      · exact .inr ⟨j, by rwa [B_succ, ← B_tail] at h⟩

def op3 (o : ℕ) (a b : Bool) : Bool := bif Nat.beq o 0 then a && b else bif Nat.beq o 1 then a || b else !a

theorem nw_bit {O e : ℕ} (o a b : ℕ) (hO : O.testBit e = true) : (nw O o a b).testBit e = op3 o (a.testBit e) (b.testBit e) := by
  unfold nw op3
  cases Nat.beq o 0
  · cases Nat.beq o 1
    · simp only [cond_false]
      rw [tx, hO, Bool.true_xor]
    · exact tor _ _ _
  · exact tl _ _ _

theorem mr (a b m r : ℕ) (h : a < b) (h' : r < m) : a * m + r < b * m :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right m (Nat.succ_le_of_lt h))

theorem map_getD {α : Type} (f : α → ℕ) (d : α) (l : List α) {j : ℕ} (h : j < l.length) :
    (l.map f).getD j 0 = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem lane_use {N l S np no nt i p o u v x nz nf e1 e2 e L1 L2 O1 ty : ℕ} {cs OP SN IA IB KP ne : List ℕ} {kp : ℕ → Bool}
    {k : List ℕ → List ℕ → ℕ → ℕ → Bool} (hS : cs.length + 2 ≤ S) (hl : N * l ≤ S) (hSN : SN = List.range l) (hno : OP.length = no)
    (hL1 : L1 = cs.length * np) (hL2 : L2 = no * L1) (h1 : e1 = p * cs.length + i) (h2 : e2 = o * L1 + e1) (h3 : e = ty * L2 + e2)
    (hi : i < cs.length) (hp : p < np) (ho : o < no) (hty : ty < nt) (hu : u < l) (hv : v < l) (hx : x < N)
    (hO : O1.testBit e1 = true)
    (hA : ∀ s, s < l → B e1 IA s = decide (u = s)) (hB : ∀ s, s < l → B e1 IB s = decide (v = s))
    (hK : ∀ s, s < l → B e KP s = kp s)
    (h : lane N (cat S cs) (rp S cs.length) (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1) (rp cs.length np)
      (Nat.mul (rp L1 no) (rp L2 nt)) (rp L1 no) (rp L2 nt) L1 O1 OP SN IA IB KP x ne nz nf k = true) :
    ∃ r ne' nz' nf', k r ne' nz' nf' = true ∧ r.length = l + 1 ∧ ne'.length = l ∧
      (B e r 0 = op3 (OP.getD o 0) ((cs.getD i 0).testBit (N * u + x)) ((cs.getD i 0).testBit (N * v + x))) ∧
      (∀ s, B e r (s + 1) = (decide (s < l) && (kp s && (cs.getD i 0).testBit (N * s + x)))) ∧
      (∀ s, s < l → B e2 ne' s = false → B e2 ne s = false ∧
        op3 (OP.getD o 0) ((cs.getD i 0).testBit (N * u + x)) ((cs.getD i 0).testBit (N * v + x)) = (cs.getD i 0).testBit (N * s + x)) ∧
      (nz'.testBit e2 = false → nz.testBit e2 = false ∧
        op3 (OP.getD o 0) ((cs.getD i 0).testBit (N * u + x)) ((cs.getD i 0).testBit (N * v + x)) = false) ∧
      (nf'.testBit e2 = true → nf.testBit e2 = true ∧
        op3 (OP.getD o 0) ((cs.getD i 0).testBit (N * u + x)) ((cs.getD i 0).testBit (N * v + x)) = true) := by
  set m := cs.length with hm
  set c := cs.getD i 0 with hc
  have hl1 : e1 < L1 := by rw [h1, hL1, Nat.mul_comm m np]; exact mr p np m i hp hi
  have hl2 : e2 < L2 := by rw [h2, hL2]; exact mr o no L1 e1 ho hl1
  unfold lane at h
  rw [mapk_eq] at h
  set W := SN.map fun s => Nat.mul (Nat.mod (Nat.land (Nat.shiftRight (cat S cs) (Nat.add (Nat.mul N s) x)) (rp S m))
    (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1)) (rp m np) with hW
  have hWl : W.length = l := by rw [hW, List.length_map, hSN, List.length_range]
  have hSg : ∀ s, s < l → SN.getD s 0 = s := fun s hs => by rw [hSN]; simp [List.getD_eq_getElem?_getD, hs]
  have hWs : ∀ s, s < l → (W.getD s 0 < 2 ^ L1 ∧ (W.getD s 0).testBit e1 = c.testBit (N * s + x)) := by
    intro s hs
    have hps : N * s + x < S := by nlinarith
    obtain ⟨q1, q2⟩ := dig hps cs hS _ rfl
    rw [hW, getD_map _ _ _ (by rw [hSN, List.length_range]; exact hs), hSg s hs, hL1, h1]
    exact ⟨rp_lt q1 np, (rp_bit q1 hi hp).trans (q2 i)⟩
  have hWg : ∀ s, ¬ s < l → W.getD s 0 = 0 := fun s hs => List.getD_eq_default _ _ (by rw [hWl]; omega)
  have hWlt : ∀ s, W.getD s 0 < 2 ^ L1 := by
    intro s
    by_cases hs : s < l
    · exact (hWs s hs).1
    · rw [hWg s hs]; exact Nat.two_pow_pos _
  have pick : ∀ (I : List ℕ) (w : ℕ), w < l → (∀ s, s < l → B e1 I s = decide (w = s)) →
      ((∃ j, (B e1 W j && B e1 I j) = true) ↔ c.testBit (N * w + x) = true) := by
    intro I w hw hI
    constructor
    · rintro ⟨j, hj⟩
      rw [Bool.and_eq_true] at hj
      by_cases hjl : j < l
      · rw [hI j hjl, decide_eq_true_eq] at hj
        rw [hj.2, ← (hWs j hjl).2]; exact hj.1
      · have := hj.1
        rw [B, hWg j hjl, Nat.zero_testBit] at this
        exact absurd this Bool.false_ne_true
    · intro h
      exact ⟨w, by rw [hI w hw, B, (hWs w hw).2, h]; simp⟩
  obtain ⟨a, h, ha, ha'⟩ := dot_lt (m := L1) _ _ _ _ h (Nat.two_pow_pos _) hWlt
  obtain ⟨b, h, hb, hb'⟩ := dot_lt (m := L1) _ _ _ _ h (Nat.two_pow_pos _) hWlt
  have hae : a.testBit e1 = c.testBit (N * u + x) := by
    rw [Bool.eq_iff_iff, ha' e1, pick IA u hu hA, Nat.zero_testBit]; simp
  have hbe : b.testBit e1 = c.testBit (N * v + x) := by
    rw [Bool.eq_iff_iff, hb' e1, pick IB v hv hB, Nat.zero_testBit]; simp
  rw [fc_eq] at h
  set g := cat L1 (OP.map fun o => nw O1 o a b) with hg
  set w := op3 (OP.getD o 0) (c.testBit (N * u + x)) (c.testBit (N * v + x)) with hw
  have hge : g.testBit e2 = w := by
    rw [hg, h2, cat_bit hl1, getD_map _ _ _ (by rw [hno]; exact ho), nw_bit _ _ _ hO, hae, hbe]
  have hglt : g < 2 ^ L2 := by
    have := cat_lt L1 (OP.map fun o => nw O1 o a b)
    rw [List.length_map, hno, Nat.mul_comm, ← hL2] at this
    exact this
  have hcat : ∀ s, s < l → (Nat.mul (W.getD s 0) (rp L1 no)).testBit e2 = c.testBit (N * s + x) := fun s hs => by
    rw [h2, rp_bit (hWlt s) hl1 ho, (hWs s hs).2]
  obtain ⟨ne', h, hnl, hne⟩ := zipk_use _ _ _ _ h
  rw [fc_eq, fc_eq] at h
  obtain ⟨V, h, hVl, hV⟩ := zipk_use _ _ _ _ h
  rw [fc_eq] at h
  refine ⟨_, ne', _, _, h, by rw [List.length_cons, hVl, hWl], by rw [hnl, hWl], ?_, ?_, ?_, ?_, ?_⟩
  · rw [B_zero, h3, rp_bit hglt hl2 hty, hge]
  · intro s
    rw [B_succ, B]
    by_cases hs : s < l
    · rw [(hV s).1 (by rw [hWl]; exact hs), tl]
      have hR : (Nat.mul (W.getD s 0) (Nat.mul (rp L1 no) (rp L2 nt))).testBit e = c.testBit (N * s + x) := by
        have hlt : Nat.mul (W.getD s 0) (rp L1 no) < 2 ^ L2 := by
          have := rp_lt (hWlt s) no
          rwa [Nat.mul_comm L1, ← hL2] at this
        have ha : Nat.mul (W.getD s 0) (Nat.mul (rp L1 no) (rp L2 nt)) = Nat.mul (Nat.mul (W.getD s 0) (rp L1 no)) (rp L2 nt) :=
          (Nat.mul_assoc _ _ _).symm
        rw [ha, h3, rp_bit hlt hl2 hty, hcat s hs]
      rw [hR, show (KP.getD s 0).testBit e = kp s from hK s hs, Bool.and_comm]
      simp [hs]
    · rw [(hV s).2 (by rw [hWl]; exact hs), Nat.zero_testBit]; simp [hs]
  · intro s hs h0
    rw [B, (hne s).1 (by rw [hWl]; exact hs), tor, Bool.or_eq_false_iff, tx, hge, hcat s hs] at h0
    have x2 : ∀ a b : Bool, Bool.xor a b = false → a = b := by decide
    exact ⟨h0.1, x2 _ _ h0.2⟩
  · intro h0
    rw [tor, Bool.or_eq_false_iff, hge] at h0
    exact h0
  · intro h0
    rw [tl, Bool.and_eq_true, hge] at h0
    exact h0

theorem bits_use {f : ℕ → Bool} : ∀ (m x : ℕ), bits f m x = true → ∀ i, x.testBit i = true → f i = true
  | 0, x, h, i, hi => by
    have h' : Nat.beq x 0 = true := h
    rw [Nat.eq_of_beq_eq_true h', Nat.zero_testBit] at hi
    exact absurd hi Bool.false_ne_true
  | m + 1, x, h, i, hi => by
    have h' : (bif Nat.beq x 0 then true else
      fc (Nat.log2 x) fun i => bif f i then bits f m (Nat.sub x (Nat.pow 2 i)) else false) = true := h
    cases hx : Nat.beq x 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true hx, Nat.zero_testBit] at hi
      exact absurd hi Bool.false_ne_true
    | false =>
      rw [hx, cond_false, fc_eq] at h'
      have hx0 : x ≠ 0 := by rintro rfl; exact absurd hx (by decide)
      cases hf : f (Nat.log2 x) with
      | false => rw [hf, cond_false] at h'; exact absurd h' Bool.false_ne_true
      | true =>
        rw [hf, cond_true] at h'
        by_cases hil : i = Nat.log2 x
        · rw [hil]; exact hf
        · refine bits_use m _ h' i ?_
          have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx0
          have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
          have hy : x - 2 ^ Nat.log2 x < 2 ^ Nat.log2 x := by rw [pow_succ] at h2; omega
          have e : x = 2 ^ Nat.log2 x * 1 + (x - 2 ^ Nat.log2 x) := by omega
          have h3 := Nat.testBit_two_pow_mul_add 1 hy i
          rw [← e, hi] at h3
          show (x - 2 ^ Nat.log2 x).testBit i = true
          by_cases hlt : i < Nat.log2 x
          · rw [if_pos hlt] at h3; exact h3.symm
          · rw [if_neg hlt] at h3
            have : (1 : ℕ).testBit (i - Nat.log2 x) = false := by
              obtain ⟨d, hd⟩ : ∃ d, i - Nat.log2 x = d + 1 := ⟨i - Nat.log2 x - 1, by omega⟩
              rw [hd]; simp [Nat.testBit_succ]
            rw [this] at h3
            exact absurd h3.symm Bool.false_ne_true

theorem prs_use {m : ℕ} {f : ℕ → ℕ → ℕ → Bool} : ∀ (l : List (ℕ × ℕ)) (a : ℕ) (k : ℕ → Bool), prs m f l a k = true →
    (∀ p, p < l.length → ∀ i, i < m → a.testBit (p * m + i) = true →
      ∃ x, x.testBit i = true ∧ f (l.getD p (0, 0)).1 (l.getD p (0, 0)).2 x = true) ∧
    ∃ a', k a' = true ∧ ∀ j, a'.testBit j = a.testBit (l.length * m + j)
  | [], a, k, h => ⟨fun p hp => absurd hp (Nat.not_lt_zero _), a, h, fun j => by simp⟩
  | q :: l, a, k, h => by
    have h' : (bif fc (Nat.mod a (Nat.pow 2 m)) (fun x => bif Nat.beq x 0 then true else f q.1 q.2 x) then
      fc (Nat.shiftRight a m) fun a' => prs m f l a' k else false) = true := h
    rw [fc_eq, fc_eq] at h'
    cases hc : (bif Nat.beq (Nat.mod a (Nat.pow 2 m)) 0 then true else f q.1 q.2 (Nat.mod a (Nat.pow 2 m))) with
    | false => rw [hc, cond_false] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [hc, cond_true] at h'
      obtain ⟨h1, a', hk, ha'⟩ := prs_use l _ _ h'
      refine ⟨?_, a', hk, fun j => ?_⟩
      · rintro (_ | p) hp i hi hb
        · rw [Nat.zero_mul, Nat.zero_add] at hb
          have hm : (Nat.mod a (Nat.pow 2 m)).testBit i = true := by rw [mod_bit, hb]; simp [hi]
          cases hz : Nat.beq (Nat.mod a (Nat.pow 2 m)) 0 with
          | true => rw [Nat.eq_of_beq_eq_true hz, Nat.zero_testBit] at hm; exact absurd hm Bool.false_ne_true
          | false =>
            rw [hz, cond_false] at hc
            exact ⟨_, hm, by simpa using hc⟩
        · have := h1 p (by simpa using hp) i hi (by rw [shr_bit, ← hb]; congr 1; ring)
          simpa using this
      · rw [ha', shr_bit, List.length_cons]
        congr 1; ring

theorem ops_use {N n S m : ℕ} {cs : List ℕ} {PR : List (ℕ × ℕ)} {q : ℕ × List (ℕ × BinaryTree ℕ)} : ∀ (OP : List ℕ) (a : ℕ)
    (k : ℕ → Bool), ops N n S m (cat S cs) PR q OP a k = true →
    (∀ o, o < OP.length → ∀ p, p < PR.length → ∀ i, i < m → a.testBit (o * (m * PR.length) + (p * m + i)) = true →
      kid N n q.2 q.1 (OP.getD o 0) (PR.getD p (0, 0)).1 (PR.getD p (0, 0)).2
        (Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S)) = true) ∧
    ∃ a', k a' = true ∧ ∀ j, a'.testBit j = a.testBit (OP.length * (m * PR.length) + j)
  | [], a, k, h => ⟨fun o ho => absurd ho (Nat.not_lt_zero _), a, h, fun j => by simp⟩
  | o :: OP, a, k, h => by
    have h' : prs m (fun i j x => bits (fun r => fc (Nat.mod (Nat.shiftRight (cat S cs) (Nat.mul S r)) (Nat.pow 2 S)) (kid N n q.2 q.1 o i j)) m x) PR a
      (fun a' => ops N n S m (cat S cs) PR q OP a' k) = true := h
    obtain ⟨h1, a1, h2, ha1⟩ := prs_use _ _ _ h'
    obtain ⟨h3, a2, hk, ha2⟩ := ops_use OP a1 k h2
    refine ⟨?_, a2, hk, fun j => by rw [ha2, ha1, List.length_cons]; congr 1; ring⟩
    rintro (_ | r) ho p hp i hi hb
    · obtain ⟨x, hx, hk⟩ := h1 p hp i hi (by rw [← hb]; congr 1; ring)
      have := bits_use m x hk i hx
      rw [fc_eq] at this
      exact this
    · have := h3 r (by simpa using ho) p hp i hi (by rw [ha1, ← hb]; congr 1; ring)
      simpa using this

theorem surv_use {N n S m : ℕ} {cs : List ℕ} {PR : List (ℕ × ℕ)} {OP : List ℕ} : ∀ (T : List (ℕ × List (ℕ × BinaryTree ℕ))) (a : ℕ),
    surv N n S m (cat S cs) PR OP T a = true → ∀ ti, ti < T.length → ∀ o, o < OP.length → ∀ p, p < PR.length → ∀ i, i < m →
      a.testBit (ti * (OP.length * (m * PR.length)) + (o * (m * PR.length) + (p * m + i))) = true →
      kid N n (T.getD ti (0, [])).2 (T.getD ti (0, [])).1 (OP.getD o 0) (PR.getD p (0, 0)).1 (PR.getD p (0, 0)).2
        (Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S)) = true
  | [], _, _, ti, hti => absurd hti (Nat.not_lt_zero _)
  | q :: T, a, h, ti, hti => by
    intro o ho p hp i hi hb
    have h' : ops N n S m (cat S cs) PR q OP a (surv N n S m (cat S cs) PR OP T) = true := h
    obtain ⟨h1, a1, h2, ha1⟩ := ops_use _ _ _ h'
    cases ti with
    | zero => exact h1 o ho p hp i hi (by rw [← hb]; congr 1; ring)
    | succ ti =>
      have := surv_use T a1 h2 ti (by simpa using hti) o ho p hp i hi (by rw [ha1, ← hb]; congr 1; ring)
      simpa using this

theorem fld_bit (N c i b : ℕ) : (fld N c i).testBit b = (decide (b < N) && c.testBit (N * i + b)) := by
  unfold fld
  rw [mod_bit, shr_bit]; rfl

theorem fld_lt (N c i : ℕ) : fld N c i < 2 ^ N := mod_lt' _ _

theorem rem_bit (N c i j : ℕ) : (rem N c i).testBit j = if j < N * i then c.testBit j else c.testBit (j + N) := by
  unfold rem
  rw [add_bit (mod_lt' c (Nat.mul N i)), mod_bit, shr_bit]
  show (if j < N * i then decide (j < N * i) && c.testBit j else c.testBit (N * (i + 1) + (j - N * i))) = _
  by_cases h : j < N * i
  · simp [h]
  · rw [if_neg h, if_neg h]; congr 1; rw [Nat.mul_succ]; omega

theorem put_bit {N c g sh : ℕ} (hg : g < 2 ^ N) (j : ℕ) : (put N c g sh).testBit j =
    if j < sh then c.testBit j else if j < sh + N then g.testBit (j - sh) else c.testBit (j - N) := by
  unfold put
  rw [add_bit (mod_lt' c sh), add_bit hg, mod_bit, shr_bit]
  by_cases h : j < sh
  · simp [h]
  · rw [if_neg h, if_neg h]
    by_cases h2 : j < sh + N
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]; congr 1; omega

theorem fld_rem (N c i r : ℕ) : fld N (rem N c i) r = if r < i then fld N c r else fld N c (r + 1) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < N
  · by_cases h : r < i
    · rw [if_pos h, fld_bit, fld_bit, rem_bit, if_pos (by nlinarith [Nat.mul_le_mul_left N (show r + 1 ≤ i from h)])]
    · rw [if_neg h, fld_bit, fld_bit, rem_bit, if_neg (by nlinarith [Nat.mul_le_mul_left N (show i ≤ r by omega)])]
      congr 2; ring
  · have h1 := fld_bit N (rem N c i) r b
    rw [h1]
    split_ifs <;> rw [fld_bit] <;> simp [hb]

theorem fld_put {N c g i : ℕ} (hg : g < 2 ^ N) (r : ℕ) :
    fld N (put N c g (N * i)) r = if r < i then fld N c r else if r = i then g else fld N c (r - 1) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < N
  · rw [fld_bit, put_bit hg]
    by_cases h : r < i
    · rw [if_pos h, if_pos (by nlinarith [Nat.mul_le_mul_left N (show r + 1 ≤ i from h)]), fld_bit]
    · rw [if_neg h, if_neg (by nlinarith [Nat.mul_le_mul_left N (show i ≤ r by omega)])]
      by_cases h2 : r = i
      · subst h2
        rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left]; simp [hb]
      · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        rw [if_neg h2, if_neg (by nlinarith [Nat.mul_le_mul_left N (show i + 1 ≤ q + 1 by omega)]), fld_bit,
          Nat.add_sub_cancel]
        congr 2
        rw [Nat.mul_succ]; omega
  · rw [fld_bit]
    split_ifs
    · rw [fld_bit]; simp [hb]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [hb]
    · rw [fld_bit]; simp [hb]

def St (N l c : ℕ) : Finset ℕ := (Finset.range l).image (fld N c)

theorem mem_St {N l c w : ℕ} : w ∈ St N l c ↔ ∃ r < l, fld N c r = w := by simp [St]

theorem St_inj {N l c : ℕ} (h : (St N l c).card = l) {r r' : ℕ} (hr : r < l) (hr' : r' < l)
    (e : fld N c r = fld N c r') : r = r' := by
  have := Finset.card_image_iff.1 (show ((Finset.range l).image (fld N c)).card = (Finset.range l).card by
    rw [Finset.card_range]; exact h)
  exact this (Finset.mem_coe.2 (Finset.mem_range.2 hr)) (Finset.mem_coe.2 (Finset.mem_range.2 hr')) e

theorem St_rem {N l c i : ℕ} (h : (St N (l + 1) c).card = l + 1) (hi : i < l + 1) :
    St N l (rem N c i) = (St N (l + 1) c).erase (fld N c i) := by
  ext w
  rw [Finset.mem_erase, mem_St, mem_St]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [fld_rem]
    split_ifs with hri
    · exact ⟨fun e => by have := St_inj h (by omega) hi e; omega, r, by omega, rfl⟩
    · exact ⟨fun e => by have := St_inj h (by omega) hi e; omega, r + 1, by omega, rfl⟩
  · rintro ⟨hn, r, hr, rfl⟩
    rcases Nat.lt_trichotomy r i with hri | hri | hri
    · exact ⟨r, by omega, by rw [fld_rem, if_pos hri]⟩
    · exact absurd (by rw [hri]) hn
    · refine ⟨r - 1, by omega, ?_⟩
      rw [fld_rem, if_neg (by omega), Nat.sub_add_cancel (by omega)]

theorem St_put {N l c g i : ℕ} (hg : g < 2 ^ N) (hi : i ≤ l) : St N (l + 1) (put N c g (N * i)) = insert g (St N l c) := by
  ext w
  rw [Finset.mem_insert, mem_St, mem_St]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [fld_put hg]
    split_ifs with h1 h2
    · exact .inr ⟨r, by omega, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨r - 1, by omega, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨i, by omega, by rw [fld_put hg, if_neg (by omega), if_pos rfl]⟩
    · by_cases h : r < i
      · exact ⟨r, by omega, by rw [fld_put hg, if_pos h]⟩
      · exact ⟨r + 1, by omega, by rw [fld_put hg, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]⟩

theorem ins_use {N c g : ℕ} : ∀ (n i : ℕ) (k : ℕ → Bool), ins N n c g i k = true → ∃ r, r < i + n ∧ k (put N c g (N * r)) = true
  | 0, _, _, h => absurd h (by show ¬ (false = true); decide)
  | n + 1, i, k, h => by
    have h' : (bif Nat.ble g (fld N c i) then ins N n c g (Nat.succ i) k else fc (put N c g (Nat.mul N i)) k) = true := h
    cases hc : Nat.ble g (fld N c i) with
    | true =>
      rw [hc, cond_true] at h'
      obtain ⟨r, hr, hk⟩ := ins_use n _ k h'
      exact ⟨r, by omega, hk⟩
    | false =>
      rw [hc, cond_false, fc_eq] at h'
      exact ⟨i, by omega, h'⟩

theorem look_use : ∀ (L : List (ℕ × BinaryTree ℕ)) (x : ℕ), look L x = true → ∃ p ∈ L, tmem p.2 x = true
  | [], _, h => absurd h (by show ¬ (false = true); decide)
  | p :: L, x, h => by
    have h' : (bif Nat.ble x p.1 then tmem p.2 x else look L x) = true := h
    cases hc : Nat.ble x p.1 with
    | true => rw [hc, cond_true] at h'; exact ⟨p, List.mem_cons_self, h'⟩
    | false =>
      rw [hc, cond_false] at h'
      obtain ⟨q, hq, h2⟩ := look_use L x h'
      exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩

def chd (ty : ℕ) (T : Finset ℕ) (a b g : ℕ) : Finset ℕ :=
  if ty = 0 then insert g ((T.erase b).erase a) else if ty = 1 then insert g (T.erase a) else
  if ty = 2 then insert g (T.erase b) else insert g T

def lv (n ty : ℕ) : ℕ := if ty = 0 then n + 1 else if ty = 1 then n + 2 else if ty = 2 then n + 2 else n + 3

theorem nw_lt {N o a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) : nw (Nat.sub (Nat.pow 2 N) 1) o a b < 2 ^ N := by
  unfold nw
  cases Nat.beq o 0
  · cases Nat.beq o 1
    · exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) ha
    · exact Nat.or_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ hb

theorem kid_use {N n ty o i j c : ℕ} {t : List (ℕ × BinaryTree ℕ)} (h : kid N n t ty o i j c = true)
    (hc : (St N (n + 2) c).card = n + 2) (hi : i < n + 2) (hj : j < n + 2) (hij : ty = 0 → i < j) :
    ∃ p ∈ t, ∃ c', tmem p.2 c' = true ∧
      St N (lv n ty) c' = chd ty (St N (n + 2) c) (fld N c i) (fld N c j) (nw (Nat.sub (Nat.pow 2 N) 1) o (fld N c i) (fld N c j)) := by
  unfold kid at h
  rw [fc_eq, fc_eq, fc_eq] at h
  set g := nw (Nat.sub (Nat.pow 2 N) 1) o (fld N c i) (fld N c j) with hg
  have hgl : g < 2 ^ N := nw_lt (fld_lt _ _ _) (fld_lt _ _ _)
  have hj' : fld N c j ∈ St N (n + 2) c := mem_St.2 ⟨j, hj, rfl⟩
  have hi' : fld N c i ∈ St N (n + 2) c := mem_St.2 ⟨i, hi, rfl⟩
  have e1 := St_rem (l := n + 1) (i := j) hc hj
  have e2 := St_rem (l := n + 1) (i := i) hc hi
  unfold lv chd
  by_cases h0 : ty = 0
  · subst h0
    rw [show Nat.beq 0 0 = true from rfl, cond_true, fc_eq, fc_eq] at h
    obtain ⟨r, hr, hk⟩ := ins_use _ _ _ h
    obtain ⟨p, hp, ht⟩ := look_use _ _ hk
    refine ⟨p, hp, _, ht, ?_⟩
    have hc1 : (St N (n + 1) (rem N c j)).card = n + 1 := by
      rw [e1, Finset.card_erase_of_mem hj', hc]; omega
    have hfi : fld N (rem N c j) i = fld N c i := by rw [fld_rem, if_pos (hij rfl)]
    rw [if_pos rfl, if_pos rfl, St_put hgl (by omega), St_rem (l := n) hc1 (by omega), e1, hfi]
  · rw [if_neg h0, if_neg h0]
    rw [show Nat.beq ty 0 = false by
      cases hb : Nat.beq ty 0 with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      | false => rfl, cond_false] at h
    by_cases h1 : ty = 1
    · subst h1
      rw [show Nat.beq 1 1 = true from rfl, cond_true, fc_eq] at h
      obtain ⟨r, hr, hk⟩ := ins_use _ _ _ h
      obtain ⟨p, hp, ht⟩ := look_use _ _ hk
      refine ⟨p, hp, _, ht, ?_⟩
      rw [if_pos rfl, if_pos rfl, St_put hgl (by omega), e2]
    · rw [if_neg h1, if_neg h1]
      rw [show Nat.beq ty 1 = false by
        cases hb : Nat.beq ty 1 with
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h1
        | false => rfl, cond_false] at h
      by_cases h2 : ty = 2
      · subst h2
        rw [show Nat.beq 2 2 = true from rfl, cond_true, fc_eq] at h
        obtain ⟨r, hr, hk⟩ := ins_use _ _ _ h
        obtain ⟨p, hp, ht⟩ := look_use _ _ hk
        refine ⟨p, hp, _, ht, ?_⟩
        rw [if_pos rfl, if_pos rfl, St_put hgl (by omega), e1]
      · rw [if_neg h2, if_neg h2]
        rw [show Nat.beq ty 2 = false by
          cases hb : Nat.beq ty 2 with
          | true => exact absurd (Nat.eq_of_beq_eq_true hb) h2
          | false => rfl, cond_false] at h
        obtain ⟨r, hr, hk⟩ := ins_use _ _ _ h
        obtain ⟨p, hp, ht⟩ := look_use _ _ hk
        exact ⟨p, hp, _, ht, St_put hgl (by omega)⟩

theorem pat_bit {m i : ℕ} (hi : i < m) (f : ℕ × ℕ → ℕ) (s : ℕ) (l : List (ℕ × ℕ)) {p : ℕ} (hp : p < l.length) :
    (pat f m s l).testBit (p * m + i) = decide (f (l.getD p (0, 0)) = s) := by
  unfold pat
  rw [cat_bit hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  show (bif Nat.beq (f l[p]) s then Nat.sub (Nat.pow 2 m) 1 else 0).testBit i = decide (f l[p] = s)
  cases h : Nat.beq (f l[p]) s with
  | true => rw [cond_true, one_bit, Nat.eq_of_beq_eq_true h]; simp [hi]
  | false =>
    rw [cond_false, Nat.zero_testBit]
    have : ¬ f l[p] = s := fun e => by rw [e, Nat.beq_refl] at h; exact absurd h (by decide)
    simp [this]

def kp (ty u v s : ℕ) : Bool :=
  !((decide (ty = 0 ∨ ty = 1) && decide (u = s)) || (decide (ty = 0 ∨ ty = 2) && decide (v = s)))

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false =>
    have : ¬ a = b := fun e => by rw [e, Nat.beq_refl] at h; exact absurd h (by decide)
    simp [this]

theorem kpt_bit {O1 a b e ty u v s : ℕ} (hO : O1.testBit e = true) (ha : a.testBit e = decide (u = s))
    (hb : b.testBit e = decide (v = s)) : (kpt O1 a b ty).testBit e = kp ty u v s := by
  have h1 : (bif d1 ty then a else 0).testBit e = (decide (ty = 0 ∨ ty = 1) && decide (u = s)) := by
    have hd : d1 ty = decide (ty = 0 ∨ ty = 1) := by
      unfold d1
      rw [beq_dec, beq_dec]
      by_cases h : ty = 0 <;> simp [h]
    rw [hd]
    cases decide (ty = 0 ∨ ty = 1)
    · simp
    · rw [cond_true, ha]; simp
  have h2 : (bif d2 ty then b else 0).testBit e = (decide (ty = 0 ∨ ty = 2) && decide (v = s)) := by
    have hd : d2 ty = decide (ty = 0 ∨ ty = 2) := by
      unfold d2
      rw [beq_dec, beq_dec]
      by_cases h : ty = 0 <;> simp [h]
    rw [hd]
    cases decide (ty = 0 ∨ ty = 2)
    · simp
    · rw [cond_true, hb]; simp
  unfold kpt kp
  rw [tx, hO, tor, h1, h2, Bool.true_xor]

theorem cols_use {e2 l : ℕ} {Row : List ℕ → ℕ → Prop} {g : ℕ → Bool} {wd : ℕ → ℕ → Bool}
    {f : ℕ → List ℕ → ℕ → ℕ → (List ℕ → List ℕ → ℕ → ℕ → Bool) → Bool} : ∀ (xs : List ℕ)
    (_ : ∀ x ∈ xs, ∀ ne nz nf k, f x ne nz nf k = true → ∃ r ne' nz' nf', k r ne' nz' nf' = true ∧ Row r x ∧ ne'.length = l ∧
      (∀ s, s < l → B e2 ne' s = false → B e2 ne s = false ∧ g x = wd s x) ∧
      (nz'.testBit e2 = false → nz.testBit e2 = false ∧ g x = false) ∧ (nf'.testBit e2 = true → nf.testBit e2 = true ∧ g x = true))
    (ne : List ℕ) (nz nf : ℕ) (k : List (List ℕ) → List ℕ → ℕ → ℕ → Bool), ne.length ≤ l → cols f xs ne nz nf k = true →
    ∃ P ne' nz' nf', k P ne' nz' nf' = true ∧ ne'.length ≤ l ∧ (∀ a ∈ P, ∃ x ∈ xs, Row a x) ∧ (∀ x ∈ xs, ∃ a ∈ P, Row a x) ∧
      (∀ s, s < l → B e2 ne' s = false → B e2 ne s = false ∧ ∀ x ∈ xs, g x = wd s x) ∧
      (nz'.testBit e2 = false → nz.testBit e2 = false ∧ ∀ x ∈ xs, g x = false) ∧
      (nf'.testBit e2 = true → nf.testBit e2 = true ∧ ∀ x ∈ xs, g x = true)
  | [], _, ne, nz, nf, k, hn, h => ⟨[], ne, nz, nf, h, hn, by simp, by simp, fun s _ h => ⟨h, by simp⟩, fun h => ⟨h, by simp⟩,
      fun h => ⟨h, by simp⟩⟩
  | x :: xs, hf, ne, nz, nf, k, hn, h => by
    have h' : f x ne nz nf (fun r ne' nz' nf' => cols f xs ne' nz' nf' fun R ne nz nf => k (r :: R) ne nz nf) = true := h
    obtain ⟨r, ne1, nz1, nf1, h1, hr, hl1, ha, hb, hc⟩ := hf x List.mem_cons_self _ _ _ _ h'
    obtain ⟨P, ne2, nz2, nf2, h2, hl2, hP, hP', ha2, hb2, hc2⟩ :=
      cols_use xs (fun y hy => hf y (List.mem_cons_of_mem _ hy)) ne1 nz1 nf1 _ (le_of_eq hl1) h1
    refine ⟨_, ne2, nz2, nf2, h2, hl2, ?_, ?_, ?_, ?_, ?_⟩
    · intro a hap
      rcases List.mem_cons.1 hap with rfl | q
      · exact ⟨x, List.mem_cons_self, hr⟩
      · obtain ⟨y, hy, h⟩ := hP a q
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | q
      · exact ⟨r, List.mem_cons_self, hr⟩
      · obtain ⟨a, hap, h⟩ := hP' y q
        exact ⟨a, List.mem_cons_of_mem _ hap, h⟩
    · intro s hs h
      obtain ⟨q1, q2⟩ := ha2 s hs h
      obtain ⟨q3, q4⟩ := ha s hs q1
      exact ⟨q3, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ q4) (q2 y)⟩
    · intro h
      obtain ⟨q1, q2⟩ := hb2 h
      obtain ⟨q3, q4⟩ := hb q1
      exact ⟨q3, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ q4) (q2 y)⟩
    · intro h
      obtain ⟨q1, q2⟩ := hc2 h
      obtain ⟨q3, q4⟩ := hc q1
      exact ⟨q3, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ q4) (q2 y)⟩

theorem ngl_use {M e : ℕ} (hM : M.testBit e = true) : ∀ (Q : List (List ℕ)) (k : List (List ℕ) → Bool), ngl M Q k = true →
    ∃ Q', k Q' = true ∧ (∀ b ∈ Q', ∃ a ∈ Q, ∀ j, B e b j = (decide (j < a.length) && !B e a j))
  | [], k, h => ⟨[], h, by simp⟩
  | r :: Q, k, h => by
    have h' : mapk (Nat.xor M) r (fun r' => ngl M Q fun t => k (r' :: t)) = true := h
    rw [mapk_eq] at h'
    obtain ⟨Q', hk, h1⟩ := ngl_use hM Q _ h'
    refine ⟨_, hk, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | q
    · refine ⟨r, List.mem_cons_self, fun j => ?_⟩
      unfold B
      by_cases hj : j < r.length
      · rw [getD_map _ _ _ hj, tx, hM, Bool.true_xor]; simp [hj]
      · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), Nat.zero_testBit]; simp [hj]
    · obtain ⟨a, ha, h⟩ := h1 b q
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem fail {N G C e : ℕ} {T : Finset ℕ} {ω : ℕ → ℕ} {P Q : List (List ℕ)} (h1 : ∀ w ∈ T, ∃ j, ω j = w)
    (h2 : ∀ j, ω j ≠ 0 → ω j ∈ T) (hP : ∀ a ∈ P, ∃ x < N, G.testBit x = true ∧ ∀ j, B e a j = (ω j).testBit x)
    (hQ : ∀ b ∈ Q, ∃ y < N, G.testBit y = false ∧ ∀ j, (B e b j = true → (ω j).testBit y = false) ∧
      (ω j ≠ 0 → (ω j).testBit y = false → B e b j = true))
    (hs : Sep N G false T) (hc : Col N G false T C) :
    (¬ ∃ a ∈ P, ∃ b ∈ Q, ∀ j, Gd e (· && ·) a b j = false) ∧ (C ≤ 1 → ¬ ∃ i j, i ≠ j ∧ Cf e P Q i j) ∧
      (C ≤ 2 → ¬ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ Cf e P Q i j ∧ c i = c j) := by
  have hne : ∀ j x, (ω j).testBit x = true → ω j ≠ 0 := fun j x h e => by
    rw [e, Nat.zero_testBit] at h; exact Bool.false_ne_true h
  have hg : ∀ w x y, G.testBit x = true → (Good G false w x y ↔ w.testBit x = true ∧ w.testBit y = false) := by
    intro w x y hx
    unfold Good good
    rw [hx]
    cases w.testBit x <;> cases w.testBit y <;> simp
  have hg' : ∀ w x y, G.testBit y = false → (Good G false w y x ↔ w.testBit x = true ∧ w.testBit y = false) := by
    intro w x y hy
    unfold Good good
    rw [hy]
    cases w.testBit x <;> cases w.testBit y <;> simp
  have hcr : ∀ a ∈ P, ∀ b ∈ Q, ∀ j, Cr e (· && ·) a b j → ∃ x y, x < N ∧ y < N ∧ G.testBit x = true ∧ G.testBit y = false ∧
      (∀ j, B e a j = (ω j).testBit x) ∧ (∀ j, B e b j = true → (ω j).testBit y = false) ∧ ω j ∈ T ∧ (ω j).testBit x = true ∧
      (ω j).testBit y = false ∧ ∀ i, (ω i).testBit x = true → (ω i).testBit y = false → i = j := by
    intro a ha b hb j hj
    obtain ⟨x, hx, hGx, hax⟩ := hP a ha
    obtain ⟨y, hy, hGy, hby⟩ := hQ b hb
    obtain ⟨q1, q2⟩ := hj
    simp only [Gd_and] at q1 q2
    rw [Bool.and_eq_true, hax] at q1
    refine ⟨x, y, hx, hy, hGx, hGy, hax, fun j => (hby j).1, h2 j (hne j x q1.1), q1.1, (hby j).1 q1.2, fun i hi hi' => ?_⟩
    exact q2 i (by rw [hax, hi, (hby i).2 (hne i x hi) hi']; rfl)
  have hdiff : ∀ i j, i ≠ j → Cf e P Q i j → ω i ∈ T ∧ ω j ∈ T ∧ ω i ≠ ω j ∧ Conf N G false T (ω i) (ω j) := by
    rintro i j hij ⟨⟨a, ha, ⟨b, hb, c1⟩, ⟨b', hb', c2⟩⟩, ⟨d, hd, ⟨f, hf, c3⟩, ⟨f', hf', c4⟩⟩⟩
    obtain ⟨x1, y1, hx1, hy1, gx1, gy1, ax1, -, t1, p1, n1, u1⟩ := hcr _ ha _ hb _ c1
    obtain ⟨x2, y2, hx2, hy2, gx2, gy2, ax2, -, t2, p2, n2, u2⟩ := hcr _ ha _ hb' _ c2
    obtain ⟨y3, hy3, gy3, by3⟩ := hQ d hd
    obtain ⟨xa, hxa, gxa, hpa⟩ := hP a ha
    obtain ⟨xf, hxf, gxf, hpf⟩ := hP f hf
    obtain ⟨xg, hxg, gxg, hpg⟩ := hP f' hf'
    have crx : ∀ q (b : List ℕ), b ∈ Q → Cr e (· && ·) a b q → Crit N G false T (ω q) xa ∧ (ω q).testBit xa = true := by
      intro q b hb hc'
      obtain ⟨yb, hyb, gyb, hbb⟩ := hQ b hb
      obtain ⟨q1, q2⟩ := hc'
      simp only [Gd_and] at q1 q2
      rw [Bool.and_eq_true, hpa] at q1
      refine ⟨⟨hxa, yb, hyb, by rw [gxa, gyb]; rfl, (hg _ _ _ gxa).2 ⟨q1.1, (hbb q).1 q1.2⟩, fun c hcT hcq hgd => ?_⟩, q1.1⟩
      obtain ⟨r, rfl⟩ := h1 c hcT
      obtain ⟨g1, g2⟩ := (hg _ _ _ gxa).1 hgd
      exact hcq (by rw [q2 r (by rw [hpa, g1, (hbb r).2 (hne r _ g1) g2]; rfl)])
    have cry : ∀ q (a : List ℕ), a ∈ P → Cr e (· && ·) a d q → Crit N G false T (ω q) y3 ∧ (ω q).testBit y3 = false := by
      intro q a ha hc'
      obtain ⟨x, hx, gx, hax⟩ := hP a ha
      obtain ⟨q1, q2⟩ := hc'
      simp only [Gd_and] at q1 q2
      rw [Bool.and_eq_true, hax] at q1
      refine ⟨⟨hy3, x, hx, by rw [gx, gy3]; rfl, (hg' _ _ _ gy3).2 ⟨q1.1, (by3 q).1 q1.2⟩, fun c hcT hcq hgd => ?_⟩, (by3 q).1 q1.2⟩
      obtain ⟨r, rfl⟩ := h1 c hcT
      obtain ⟨g1, g2⟩ := (hg' _ _ _ gy3).1 hgd
      exact hcq (by rw [q2 r (by rw [hax, g1, (by3 r).2 (hne r _ g1) g2]; rfl)])
    refine ⟨t1, t2, fun heq => ?_, xa, y3, (crx i b hb c1).1, (crx j b' hb' c2).1, (cry i f hf c3).1, (cry j f' hf' c4).1, .inl ?_⟩
    · exact hij (u2 i (by rw [heq]; exact p2) (by rw [heq]; exact n2))
    · rw [(crx i b hb c1).2, (cry i f hf c3).2]; decide
  obtain ⟨c, hcC, hcc⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨x, hx, hGx, hax⟩ := hP a ha
    obtain ⟨y, hy, hGy, hby⟩ := hQ b hb
    obtain ⟨w, hw, hgd⟩ := hs x hx y hy (by rw [hGx, hGy]; rfl)
    obtain ⟨j, rfl⟩ := h1 w hw
    obtain ⟨g1, g2⟩ := (hg _ _ _ hGx).1 hgd
    have := hab j
    rw [Gd_and] at this
    rw [hax, g1, (hby j).2 (hne j x g1) g2] at this
    exact absurd this (by decide)
  · rintro hC1 ⟨i, j, hij, hcf⟩
    obtain ⟨t1, t2, hd, hcn⟩ := hdiff i j hij hcf
    have b1 := hcC _ t1
    have b2 := hcC _ t2
    exact hcc _ t1 _ t2 hd (by omega) hcn
  · intro hC2 hall
    obtain ⟨i, j, hij, hcf, hceq⟩ := hall fun j => decide (c (ω j) = 0)
    obtain ⟨t1, t2, hd, hcn⟩ := hdiff i j hij hcf
    have b1 := hcC _ t1
    have b2 := hcC _ t2
    refine hcc _ t1 _ t2 hd ?_ hcn
    have : (c (ω i) = 0) ↔ (c (ω j) = 0) := by simpa using hceq
    omega

theorem good_true (G w x y : ℕ) : Good G true w x y ↔ Bool.xor (w.testBit x) (w.testBit y) = true := by
  unfold Good good; simp

theorem fail2 {N G C e : ℕ} {T : Finset ℕ} {ω : ℕ → ℕ} {P Q : List (List ℕ)} (h1 : ∀ w ∈ T, ∃ j, ω j = w)
    (h2 : ∀ j, ω j ≠ 0 → ω j ∈ T)
    (hP : ∀ a ∈ P, (∃ x < N, G.testBit x = true ∧ ∀ j, B e a j = (ω j).testBit x) ∧ ∀ j, ω j ≠ 0 → j < a.length)
    (hQ : ∀ b ∈ Q, ∃ y < N, G.testBit y = false ∧ ∀ j, B e b j = (ω j).testBit y)
    (hs : Sep N G true T) (hc : Col N G true T C) :
    (¬ ∃ a ∈ P, ∃ b ∈ Q, ∀ j, Gd e Bool.xor a b j = false) ∧ (C ≤ 1 → ¬ ∃ i j, i ≠ j ∧ Cf2 e P Q i j) ∧
      (C ≤ 2 → ¬ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ Cf2 e P Q i j ∧ c i = c j) := by
  have hgd : ∀ a ∈ P, ∀ b ∈ Q, ∀ x y, (∀ j, B e a j = (ω j).testBit x) → (∀ j, B e b j = (ω j).testBit y) → ∀ j,
      (Gd e Bool.xor a b j = true ↔ Bool.xor ((ω j).testBit x) ((ω j).testBit y) = true) := by
    intro a ha b _ x y hx hy j
    unfold Gd
    rw [hx, hy]
    by_cases hj : j < a.length
    · simp [hj]
    · have : ω j = 0 := by by_contra q; exact hj ((hP a ha).2 j q)
      rw [this]; simp
  have hne : ∀ j x y, Bool.xor ((ω j).testBit x) ((ω j).testBit y) = true → ω j ∈ T := by
    intro j x y h
    apply h2
    intro e0
    rw [e0] at h
    simp at h
  have xc : ∀ a b : Bool, Bool.xor a b = Bool.xor b a := by decide
  have hp : ∀ r ∈ P, ∀ x < N, G.testBit x = true → (∀ j, B e r j = (ω j).testBit x) → ∀ i, (∃ b ∈ Q, Cr e Bool.xor r b i) →
      ω i ∈ T ∧ (∀ j, ω j = ω i → j = i) ∧ Crit N G true T (ω i) x := by
    rintro r hr x hx gx hrx i ⟨b, hb, q1, q2⟩
    obtain ⟨y, hy, gy, hby⟩ := hQ b hb
    have k := hgd r hr b hb x y hrx hby
    have u : ∀ j, Bool.xor ((ω j).testBit x) ((ω j).testBit y) = true → j = i := fun j hj => q2 j ((k j).2 hj)
    refine ⟨hne i x y ((k i).1 q1), fun j hj => u j (by rw [hj]; exact (k i).1 q1), hx, y, hy, by rw [gx, gy]; rfl,
      (good_true _ _ _ _).2 ((k i).1 q1), fun c hc hci hg => ?_⟩
    obtain ⟨j, rfl⟩ := h1 c hc
    exact hci (by rw [u j ((good_true _ _ _ _).1 hg)])
  have hq : ∀ r ∈ Q, ∀ y < N, G.testBit y = false → (∀ j, B e r j = (ω j).testBit y) → ∀ i, (∃ a ∈ P, Cr e Bool.xor a r i) →
      ω i ∈ T ∧ (∀ j, ω j = ω i → j = i) ∧ Crit N G true T (ω i) y := by
    rintro r hr y hy gy hry i ⟨a, ha, q1, q2⟩
    obtain ⟨⟨x, hx, gx, hax⟩, _⟩ := hP a ha
    have k := hgd a ha r hr x y hax hry
    have u : ∀ j, Bool.xor ((ω j).testBit x) ((ω j).testBit y) = true → j = i := fun j hj => q2 j ((k j).2 hj)
    refine ⟨hne i x y ((k i).1 q1), fun j hj => u j (by rw [hj]; exact (k i).1 q1), hy, x, hx, by rw [gx, gy]; rfl,
      (good_true _ _ _ _).2 (by rw [xc]; exact (k i).1 q1), fun c hc hci hg => ?_⟩
    obtain ⟨j, rfl⟩ := h1 c hc
    exact hci (by rw [u j (by rw [xc]; exact (good_true _ _ _ _).1 hg)])
  have hpq : ∀ r, r ∈ P → r ∈ Q → False := by
    intro r hr hr'
    obtain ⟨⟨x, hx, gx, hrx⟩, _⟩ := hP r hr
    obtain ⟨y, hy, gy, hry⟩ := hQ r hr'
    obtain ⟨w, hw, hg⟩ := hs x hx y hy (by rw [gx, gy]; rfl)
    obtain ⟨j, rfl⟩ := h1 w hw
    have := (good_true _ _ _ _).1 hg
    rw [← hrx, ← hry, Bool.xor_self] at this
    exact Bool.false_ne_true this
  have hpt : ∀ r i j, Cx e P Q r i → Cx e P Q r j → ω i ∈ T ∧ ω j ∈ T ∧ (∀ j', ω j' = ω i → j' = i) ∧
      ∃ x, (∀ j, B e r j = (ω j).testBit x) ∧ Crit N G true T (ω i) x ∧ Crit N G true T (ω j) x := by
    rintro r i j (⟨hr, c1⟩ | ⟨hr, c1⟩) (⟨hr', c2⟩ | ⟨hr', c2⟩)
    · obtain ⟨⟨x, hx, gx, hrx⟩, _⟩ := hP r hr
      have k1 := hp r hr x hx gx hrx i c1
      have k2 := hp r hr x hx gx hrx j c2
      exact ⟨k1.1, k2.1, k1.2.1, x, hrx, k1.2.2, k2.2.2⟩
    · exact absurd hr' fun q => hpq r hr q
    · exact absurd hr' fun q => hpq r q hr
    · obtain ⟨y, hy, gy, hry⟩ := hQ r hr
      have k1 := hq r hr y hy gy hry i c1
      have k2 := hq r hr y hy gy hry j c2
      exact ⟨k1.1, k2.1, k1.2.1, y, hry, k1.2.2, k2.2.2⟩
  have hdiff : ∀ i j, i ≠ j → Cf2 e P Q i j → ω i ∈ T ∧ ω j ∈ T ∧ ω i ≠ ω j ∧ Conf N G true T (ω i) (ω j) := by
    rintro i j hij ⟨r, r', c1, c2, c3, c4, hd⟩
    obtain ⟨t1, t2, u, x, bx, k1, k2⟩ := hpt r i j c1 c2
    obtain ⟨_, _, _, x', bx', k3, k4⟩ := hpt r' i j c3 c4
    refine ⟨t1, t2, fun q => hij (u j q.symm).symm, x, x', k1, k2, k3, k4, ?_⟩
    rw [bx, bx', bx, bx'] at hd
    exact hd
  obtain ⟨c, hcC, hcc⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨⟨x, hx, gx, hax⟩, _⟩ := hP a ha
    obtain ⟨y, hy, gy, hby⟩ := hQ b hb
    obtain ⟨w, hw, hg⟩ := hs x hx y hy (by rw [gx, gy]; rfl)
    obtain ⟨j, rfl⟩ := h1 w hw
    have := (hgd a ha b hb x y hax hby j).2 ((good_true _ _ _ _).1 hg)
    rw [hab j] at this
    exact Bool.false_ne_true this
  · rintro hC1 ⟨i, j, hij, hcf⟩
    obtain ⟨t1, t2, hd, hcn⟩ := hdiff i j hij hcf
    have b1 := hcC _ t1
    have b2 := hcC _ t2
    exact hcc _ t1 _ t2 hd (by omega) hcn
  · intro hC2 hall
    obtain ⟨i, j, hij, hcf, hceq⟩ := hall fun j => decide (c (ω j) = 0)
    obtain ⟨t1, t2, hd, hcn⟩ := hdiff i j hij hcf
    have b1 := hcC _ t1
    have b2 := hcC _ t2
    refine hcc _ t1 _ t2 hd ?_ hcn
    have : (c (ω i) = 0) ↔ (c (ω j) = 0) := by simpa using hceq
    omega
def Dead (N G k l : ℕ) (t : BinaryTree ℕ) : Prop :=
  ∀ c, tmem t c = true → (St N l c).card = l → ∀ m, ¬ Live N G k m (St N l c)

theorem mem_flat_acc : ∀ (t : BinaryTree ℕ) (a : List ℕ) (x : ℕ), x ∈ a → x ∈ flat t a
  | .nil, _, _, h => h
  | .node c l r, a, x, h => by
    show x ∈ flat l (c :: flat r a)
    exact mem_flat_acc l _ x (List.mem_cons_of_mem _ (mem_flat_acc r a x h))

theorem mem_flat : ∀ (t : BinaryTree ℕ) (a : List ℕ) (x : ℕ), tmem t x = true → x ∈ flat t a
  | .nil, _, _, h => absurd h (by show ¬ (false = true); decide)
  | .node c l r, a, x, h => by
    have h' : (bif Nat.beq x c then true else bif Nat.ble x c then tmem l x else tmem r x) = true := h
    show x ∈ flat l (c :: flat r a)
    cases hb : Nat.beq x c with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact mem_flat_acc l _ _ List.mem_cons_self
    | false =>
      rw [hb, cond_false] at h'
      cases hl : Nat.ble x c with
      | true => rw [hl, cond_true] at h'; exact mem_flat l _ x h'
      | false =>
        rw [hl, cond_false] at h'
        exact mem_flat_acc l _ x (List.mem_cons_of_mem _ (mem_flat r a x h'))

theorem len_eq : ∀ l : List ℕ, len l = l.length
  | [] => rfl
  | _ :: l => by show Nat.succ (len l) = _; rw [len_eq l, List.length_cons]

theorem fld_mod {N S c r : ℕ} (h : N * (r + 1) ≤ S) : fld N (Nat.mod c (Nat.pow 2 S)) r = fld N c r := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [fld_bit, fld_bit, mod_bit]
  by_cases hb : b < N
  · have : N * r + b < S := by rw [Nat.mul_succ] at h; omega
    simp [this]
  · simp [hb]

theorem if_bit {P : Bool} {L j : ℕ} (hj : j < L) : (bif P then Nat.sub (Nat.pow 2 L) 1 else 0).testBit j = P := by
  cases P
  · rw [cond_false, Nat.zero_testBit]
  · rw [cond_true, one_bit, decide_eq_true hj]

def slot (N c l ty u v g : ℕ) : ℕ → ℕ
  | 0 => g
  | s + 1 => if s < l ∧ kp ty u v s = true then fld N c s else 0

theorem lv_mo (n ty : ℕ) (h : ty < 4) : lv n ty = n + 1 + mo ty := by interval_cases ty <;> rfl

theorem chd_card {n ty a b g : ℕ} {T : Finset ℕ} (hcard : T.card = n + 2) (haT : a ∈ T) (hbT : b ∈ T) (hab : a ≠ b) (hgT : g ∉ T) :
    (chd ty T a b g).card = lv n ty := by
  unfold chd lv
  split_ifs
  · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase q)),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab, haT⟩), Finset.card_erase_of_mem hbT, hcard]; omega
  · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase q), Finset.card_erase_of_mem haT, hcard]; omega
  · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase q), Finset.card_erase_of_mem hbT, hcard]; omega
  · rw [Finset.card_insert_of_notMem hgT, hcard]

theorem msk_bit {s c L2 M2 ti e2 : ℕ} {T : List (ℕ × List (ℕ × BinaryTree ℕ))} (hti : ti < T.length) (h2 : e2 < L2)
    (hM : M2 = Nat.sub (Nat.pow 2 L2) 1) : (msk s c L2 M2 T).testBit (ti * L2 + e2) = decide (s ≤ mo (T.getD ti (0, [])).1 + c) := by
  unfold msk
  rw [cat_bit h2, map_getD _ (0, []) _ hti, hM, if_bit h2]
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  rfl

theorem cut_st {N S n i c : ℕ} {cs : List ℕ} (hcD : cs.getD i 0 = c) (hlS : N * (n + 2) ≤ S) :
    (∀ r, r < n + 2 → fld N (Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S)) r = fld N c r) ∧
      St N (n + 2) (Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S)) = St N (n + 2) c := by
  set T := St N (n + 2) c with hT
  set c0 := Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S) with hc0
  have hc0c : ∀ r, r < n + 2 → fld N c0 r = fld N c r := by
    intro r hr
    have hrS : N * (r + 1) ≤ S := le_trans (Nat.mul_le_mul_left N (by omega)) hlS
    rw [hc0, fld_mod hrS]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [fld_bit, fld_bit, shr_bit]
    by_cases hb : b < N
    · have : N * r + b < S := by rw [Nat.mul_succ] at hrS; omega
      rw [show S * i + (N * r + b) = i * S + (N * r + b) by ring, cat_bit this, hcD]
    · simp [hb]
  have hSt : St N (n + 2) c0 = T := by
    ext w
    rw [mem_St, mem_St]
    exact ⟨fun ⟨r, hr, e⟩ => ⟨r, hr, by rw [← hc0c r hr]; exact e⟩, fun ⟨r, hr, e⟩ => ⟨r, hr, by rw [hc0c r hr]; exact e⟩⟩
  exact ⟨hc0c, hSt⟩

theorem slots {N n c u v g ty : ℕ} (hcard : (St N (n + 2) c).card = n + 2) (hu : u < n + 2) (hv : v < n + 2) (hty4 : ty < 4) :
    (∀ w ∈ chd ty (St N (n + 2) c) (fld N c u) (fld N c v) g, ∃ j, slot N c (n + 2) ty u v g j = w) ∧
    (∀ j, slot N c (n + 2) ty u v g j ≠ 0 → slot N c (n + 2) ty u v g j ∈ chd ty (St N (n + 2) c) (fld N c u) (fld N c v) g) := by
  set T := St N (n + 2) c with hT
  set a := fld N c u with ha
  set b := fld N c v with hb
  set ω := slot N c (n + 2) ty u v g with hω
  have hsl1 : ∀ w ∈ chd ty T a b g, ∃ j, ω j = w := by
    intro w hw
    have hstay : ∀ r, r < n + 2 → fld N c r = w → kp ty u v r = true → ∃ j, ω j = w := fun r hr e hkp =>
      ⟨r + 1, by rw [hω]; show (if r < n + 2 ∧ kp ty u v r = true then fld N c r else 0) = w; rw [if_pos ⟨hr, hkp⟩, e]⟩
    have hno : ∀ r, fld N c r = w → w ≠ a → u ≠ r := fun r e h q => h (by rw [← e, ← q])
    have hno' : ∀ r, fld N c r = w → w ≠ b → v ≠ r := fun r e h q => h (by rw [← e, ← q])
    unfold chd at hw
    split_ifs at hw with z0 z1 z2
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, rfl⟩
      · obtain ⟨w1, hw⟩ := Finset.mem_erase.1 hw
        obtain ⟨w2, hw⟩ := Finset.mem_erase.1 hw
        obtain ⟨r, hr, hrw⟩ := mem_St.1 hw
        exact hstay r hr hrw (by unfold kp; simp [hno r hrw w1, hno' r hrw w2])
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, rfl⟩
      · obtain ⟨w1, hw⟩ := Finset.mem_erase.1 hw
        obtain ⟨r, hr, hrw⟩ := mem_St.1 hw
        exact hstay r hr hrw (by unfold kp; simp [hno r hrw w1, z1])
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, rfl⟩
      · obtain ⟨w1, hw⟩ := Finset.mem_erase.1 hw
        obtain ⟨r, hr, hrw⟩ := mem_St.1 hw
        exact hstay r hr hrw (by unfold kp; simp [hno' r hrw w1, z2])
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, rfl⟩
      · obtain ⟨r, hr, hrw⟩ := mem_St.1 hw
        exact hstay r hr hrw (by unfold kp; simp [z0, z1, z2])
  have hsl2 : ∀ j, ω j ≠ 0 → ω j ∈ chd ty T a b g := by
    rintro (_ | s) hj
    · show g ∈ _
      unfold chd
      split_ifs <;> exact Finset.mem_insert_self _ _
    · have hj' : (if s < n + 2 ∧ kp ty u v s = true then fld N c s else 0) ≠ 0 := hj
      show (if s < n + 2 ∧ kp ty u v s = true then fld N c s else 0) ∈ _
      by_cases hsk : s < n + 2 ∧ kp ty u v s = true
      · rw [if_pos hsk]
        obtain ⟨hs, hkp⟩ := hsk
        have hsT : fld N c s ∈ T := mem_St.2 ⟨s, hs, rfl⟩
        have hna : u ≠ s → fld N c s ≠ a := fun h q => h (St_inj hcard hu hs q.symm)
        have hnb : v ≠ s → fld N c s ≠ b := fun h q => h (St_inj hcard hv hs q.symm)
        unfold kp at hkp
        unfold chd
        have h4 : ty = 0 ∨ ty = 1 ∨ ty = 2 ∨ ty = 3 := by omega
        rcases h4 with z | z | z | z
        · rw [z] at hkp ⊢
          simp at hkp
          rw [if_pos rfl]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hna hkp.1, Finset.mem_erase.2 ⟨hnb hkp.2, hsT⟩⟩)
        · rw [z] at hkp ⊢
          simp at hkp
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hna hkp, hsT⟩)
        · rw [z] at hkp ⊢
          simp at hkp
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hnb hkp, hsT⟩)
        · rw [z]
          exact Finset.mem_insert_of_mem hsT
      · rw [if_neg hsk] at hj'; exact absurd rfl hj'
  exact ⟨hsl1, hsl2⟩

set_option maxHeartbeats 4000000 in
theorem chunk_use {N G l n S s k nf0 : ℕ} {PR : List (ℕ × ℕ)} {OP SN PX PY : List ℕ} {Ls : List (ℕ × List (ℕ × BinaryTree ℕ))}
    {t : BinaryTree ℕ} (h : chunk N l S s nf0 PR OP SN PX PY Ls t = true) (hln : l = n + 2) (hsl : s + l = k + 3)
    (hSN : SN = List.range l) (hPX : ∀ x ∈ PX, x < N ∧ G.testBit x = true) (hPY : ∀ y ∈ PY, y < N ∧ G.testBit y = false)
    (hcov : ∀ x < N, x ∈ PX ∨ x ∈ PY) {c : ℕ} (hmem : tmem t c = true) (hcard : (St N l c).card = l) {p u v oi ti : ℕ}
    (hp : p < PR.length) (hpe : PR.getD p (0, 0) = (u, v)) (hu : u < l) (hv : v < l) (huv : u ≠ v) (ho : oi < OP.length)
    (hti : ti < Ls.length) (hty4 : (Ls.getD ti (0, [])).1 < 4) (hlt : (Ls.getD ti (0, [])).1 = 0 → u < v)
    (hD : ∀ p ∈ (Ls.getD ti (0, [])).2, Dead N G k (lv n (Ls.getD ti (0, [])).1) p.2)
    (hgT : nw (Nat.sub (Nat.pow 2 N) 1) (OP.getD oi 0) (fld N c u) (fld N c v) ∉ St N l c)
    (hg0 : 0 < nw (Nat.sub (Nat.pow 2 N) 1) (OP.getD oi 0) (fld N c u) (fld N c v))
    (hg1 : nf0 = 0 ∨ nw (Nat.sub (Nat.pow 2 N) 1) (OP.getD oi 0) (fld N c u) (fld N c v) ≠ 2 ^ N - 1) (mm : ℕ) :
    ¬ Live N G k mm (chd (Ls.getD ti (0, [])).1 (St N l c) (fld N c u) (fld N c v)
      (nw (Nat.sub (Nat.pow 2 N) 1) (OP.getD oi 0) (fld N c u) (fld N c v))) := by
  subst hln
  intro hL'
  set ty := (Ls.getD ti (0, [])).1 with hty
  set cs := flat t [] with hcs
  have hcm : c ∈ cs := mem_flat t [] c hmem
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hcm
  have hcD : cs.getD i 0 = c := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hci
  set m := cs.length with hm
  set T := St N (n + 2) c with hT
  set g := nw (Nat.sub (Nat.pow 2 N) 1) (OP.getD oi 0) (fld N c u) (fld N c v) with hg
  set a := fld N c u with ha
  set b := fld N c v with hb
  have haT : a ∈ T := mem_St.2 ⟨u, hu, rfl⟩
  have hbT : b ∈ T := mem_St.2 ⟨v, hv, rfl⟩
  have hab : a ≠ b := fun e => huv (St_inj hcard hu hv e)
  have hglt : g < 2 ^ N := nw_lt (fld_lt _ _ _) (fld_lt _ _ _)
  have hcd : (chd ty T a b g).card = lv n ty := chd_card hcard haT hbT hab hgT
  obtain ⟨hk1, hfit⟩ := hL'.fit
  rw [hcd, lv_mo n ty hty4] at hk1 hfit
  unfold chunk at h
  rw [fc_eq, len_eq] at h
  cases hck : (bif Nat.ble (Nat.succ (Nat.succ cs.length)) S then Nat.ble (Nat.mul N (n + 2)) S else false) with
  | false => rw [hck, cond_false] at h; exact absurd h Bool.false_ne_true
  | true =>
  rw [hck, cond_true] at h
  have hck' : cs.length + 2 ≤ S ∧ N * (n + 2) ≤ S := by
    cases h1 : Nat.ble (Nat.succ (Nat.succ cs.length)) S with
    | false => rw [h1, cond_false] at hck; exact absurd hck Bool.false_ne_true
    | true =>
      rw [h1, cond_true] at hck
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true hck⟩
  obtain ⟨hS, hlS⟩ := hck'
  simp only [fc_eq, mapk_eq] at h
  set L1 := Nat.mul cs.length PR.length with hL1
  set L2 := Nat.mul OP.length L1 with hL2
  set e1 := p * cs.length + i with he1
  set e2 := oi * L1 + e1 with he2
  set e := ti * L2 + e2 with he
  have hl1 : e1 < L1 := by rw [he1, hL1]; exact lt_of_lt_of_eq (mr p PR.length m i hp hi) (Nat.mul_comm _ _)
  have hl2 : e2 < L2 := mr oi OP.length L1 e1 ho hl1
  have hleM : e < Nat.mul L2 Ls.length := lt_of_lt_of_eq (mr ti Ls.length L2 e2 hti hl2) (Nat.mul_comm _ _)
  obtain ⟨KP, h, _, hKP⟩ := zipk_use _ _ _ _ h
  have hSg : ∀ s, s < n + 2 → SN.getD s 0 = s := fun s hs => by rw [hSN]; simp [List.getD_eq_getElem?_getD, hs]
  have hSl : SN.length = n + 2 := by rw [hSN, List.length_range]
  set IA := SN.map fun s => pat Prod.fst cs.length s PR with hIA
  set IB := SN.map fun s => pat Prod.snd cs.length s PR with hIB
  have hAb : ∀ s, s < n + 2 → B e1 IA s = decide (u = s) := by
    intro s hs
    rw [B, hIA, getD_map _ _ _ (by rw [hSl]; exact hs), hSg s hs, he1, pat_bit hi _ _ _ hp, hpe]
  have hBb : ∀ s, s < n + 2 → B e1 IB s = decide (v = s) := by
    intro s hs
    rw [B, hIB, getD_map _ _ _ (by rw [hSl]; exact hs), hSg s hs, he1, pat_bit hi _ _ _ hp, hpe]
  have hOe : (Nat.sub (Nat.pow 2 L1) 1).testBit e1 = true := by rw [one_bit, decide_eq_true_eq]; exact hl1
  have hkl : ∀ x y ty, x < 2 ^ L1 → y < 2 ^ L1 → kpt (Nat.sub (Nat.pow 2 L1) 1) x y ty < 2 ^ L1 := by
    intro x y ty hx hy
    unfold kpt
    refine Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos L1) Nat.one_pos) (Nat.or_lt_two_pow ?_ ?_)
    · cases d1 ty
      · exact Nat.two_pow_pos L1
      · exact hx
    · cases d2 ty
      · exact Nat.two_pow_pos L1
      · exact hy
  have hpl : ∀ (f : ℕ × ℕ → ℕ) s, pat f cs.length s PR < 2 ^ L1 := by
    intro f s
    have := cat_lt cs.length (PR.map fun p => bif Nat.beq (f p) s then Nat.sub (Nat.pow 2 cs.length) 1 else 0)
    rw [List.length_map] at this
    exact this
  have hKb : ∀ s, s < n + 2 → B e KP s = kp ty u v s := by
    intro s hs
    rw [B, (hKP s).1 (by rw [hIA, List.length_map, hSl]; exact hs), he, cat_bit hl2, map_getD _ (0, []) _ hti, he2,
      rp_bit (hkl _ _ _ (by rw [hIA, getD_map _ _ _ (by rw [hSl]; exact hs)]; exact hpl _ _)
        (by rw [hIB, getD_map _ _ _ (by rw [hSl]; exact hs)]; exact hpl _ _)) hl1 ho]
    exact kpt_bit hOe (hAb s hs) (hBb s hs)
  have hMe : (Nat.sub (Nat.pow 2 (Nat.mul L2 Ls.length)) 1).testBit e = true := by
    rw [one_bit, decide_eq_true_eq]; exact hleM
  have hM2 : (Nat.sub (Nat.pow 2 L2) 1).testBit e2 = true := by
    rw [one_bit, decide_eq_true_eq]; exact hl2
  have hgbit : ∀ x, x < N → op3 (OP.getD oi 0) (c.testBit (N * u + x)) (c.testBit (N * v + x)) = g.testBit x := by
    intro x hx
    rw [hg, nw_bit _ _ _ (by rw [one_bit, decide_eq_true hx]), ha, hb, fld_bit, fld_bit, decide_eq_true hx, Bool.true_and, Bool.true_and]
  set ω := slot N c (n + 2) ty u v g with hω
  set Row : List ℕ → ℕ → Prop := fun r x => r.length = n + 3 ∧ ∀ j, B e r j = (ω j).testBit x with hRow
  have hlane : ∀ x, x < N → ∀ ne nz nf k, lane N (cat S cs) (rp S cs.length) (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1)
      (rp cs.length PR.length) (Nat.mul (rp L1 OP.length) (rp L2 Ls.length)) (rp L1 OP.length) (rp L2 Ls.length)
      L1 (Nat.sub (Nat.pow 2 L1) 1) OP SN IA IB KP x ne nz nf k = true →
      ∃ r ne' nz' nf', k r ne' nz' nf' = true ∧ Row r x ∧ ne'.length = n + 2 ∧
        (∀ s, s < n + 2 → B e2 ne' s = false → B e2 ne s = false ∧ g.testBit x = (fld N c s).testBit x) ∧
        (nz'.testBit e2 = false → nz.testBit e2 = false ∧ g.testBit x = false) ∧
        (nf'.testBit e2 = true → nf.testBit e2 = true ∧ g.testBit x = true) := by
    intro x hx ne nz nf k hk
    obtain ⟨r, ne', nz', nf', q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
      lane_use (ty := ti) (o := oi) (u := u) (v := v) (kp := kp ty u v) hS hlS hSN rfl rfl rfl he1 he2 he hi hp ho hti hu hv hx hOe hAb hBb hKb hk
    rw [hcD] at q3 q4 q5 q6 q7
    rw [hgbit x hx] at q3 q5 q6 q7
    refine ⟨r, ne', nz', nf', q0, ⟨q1, ?_⟩, q2, ?_, q6, q7⟩
    · rintro (_ | s)
      · exact q3
      · rw [q4 s]
        show _ = (if s < n + 2 ∧ kp ty u v s = true then fld N c s else 0).testBit x
        by_cases hs : s < n + 2
        · cases hkp : kp ty u v s
          · simp
          · rw [if_pos ⟨hs, rfl⟩, fld_bit, decide_eq_true hs, decide_eq_true hx]; simp
        · rw [if_neg (fun q => hs q.1), Nat.zero_testBit]; simp [hs]
    · intro s hs hb0
      obtain ⟨z1, z2⟩ := q5 s hs hb0
      exact ⟨z1, by rw [z2, fld_bit, decide_eq_true hx]; simp⟩
  obtain ⟨P, ne, nz, nf, h, hnl, hP, _, hne, hnz, hnf⟩ :=
    cols_use (e2 := e2) (l := n + 2) (Row := Row) (g := fun x => g.testBit x) (wd := fun s x => (fld N c s).testBit x) PX
      (fun x hx => hlane x (hPX x hx).1) [] 0 _ _ (by simp) h
  obtain ⟨Q, ne2, nz2, nf2, h, hnl2, hQ, _, hne2, hnz2, hnf2⟩ :=
    cols_use (e2 := e2) (l := n + 2) (Row := Row) (g := fun x => g.testBit x) (wd := fun s x => (fld N c s).testBit x) PY
      (fun x hx => hlane x (hPY x hx).1) ne nz nf _ hnl h
  obtain ⟨Q', h, hQ'⟩ := ngl_use hMe _ _ h
  obtain ⟨dup, h, hdup⟩ := or1_use (e := e2) _ _ _ h
  have hdup0 : dup.testBit e2 = false := by
    rw [Bool.eq_false_iff]
    intro hd
    rcases hdup hd with q | ⟨s, q⟩
    · rw [tor, tx, hM2, Bool.true_xor, Bool.or_eq_true, Bool.not_eq_true'] at q
      rcases q with q | q
      · obtain ⟨q1, q2⟩ := hnz2 q
        obtain ⟨_, q4⟩ := hnz q1
        have : g = 0 := by
          apply Nat.eq_of_testBit_eq
          intro x
          rw [Nat.zero_testBit]
          by_cases hx : x < N
          · exact (hcov x hx).elim (q4 x) (q2 x)
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hglt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        omega
      · obtain ⟨q1, q2⟩ := hnf2 q
        obtain ⟨q3, q4⟩ := hnf q1
        rcases hg1 with hg1 | hg1
        · rw [hg1, show Nat.mul 0 (Nat.sub (Nat.pow 2 L2) 1) = 0 from Nat.zero_mul _, Nat.zero_testBit] at q3
          exact absurd q3 Bool.false_ne_true
        apply hg1
        apply Nat.eq_of_testBit_eq
        intro x
        rw [Nat.testBit_two_pow_sub_one]
        by_cases hx : x < N
        · rw [decide_eq_true hx]; exact (hcov x hx).elim (q4 x) (q2 x)
        · rw [decide_eq_false hx]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hglt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · have hs : s < ne2.length := by
        by_contra hs
        rw [B, List.getD_eq_default _ _ (by rw [List.length_map]; omega), Nat.zero_testBit] at q
        exact Bool.false_ne_true q
      rw [B, getD_map _ _ _ hs, tx, hM2, Bool.true_xor, Bool.not_eq_true'] at q
      obtain ⟨q1, q2⟩ := hne2 s (by omega) q
      obtain ⟨_, q4⟩ := hne s (by omega) q1
      apply hgT
      rw [show g = fld N c s by
        apply Nat.eq_of_testBit_eq
        intro x
        by_cases hx : x < N
        · exact (hcov x hx).elim (q4 x) (q2 x)
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hglt (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (fld_lt N c s) (Nat.pow_le_pow_right (by norm_num) (by omega)))]]
      exact mem_St.2 ⟨s, by omega, rfl⟩
  have hdup1 : (Nat.mul (Nat.mod dup (Nat.pow 2 L2)) (rp L2 Ls.length)).testBit e = false := by
    rw [he, rp_bit (mod_lt' dup _) hl2 hti, mod_bit, hdup0, Bool.and_false]
  have hmask : ∀ c, (msk s c L2 (Nat.sub (Nat.pow 2 L2) 1) Ls).testBit e = decide (s ≤ mo ty + c) := fun c =>
    msk_bit hti hl2 rfl
  obtain ⟨hsl1, hsl2⟩ := slots (g := g) hcard hu hv hty4
  have hPf : ∀ a ∈ P, ∃ x < N, G.testBit x = true ∧ ∀ j, B e a j = (ω j).testBit x := by
    intro r hr
    obtain ⟨x, hx, hrow⟩ := hP r hr
    exact ⟨x, (hPX x hx).1, (hPX x hx).2, hrow.2⟩
  have hlen : ∀ r, Row r 0 ∨ r.length = n + 3 → ∀ j, ω j ≠ 0 → j < r.length := by
    intro r hr j hj
    have hr : r.length = n + 3 := hr.elim (fun q => q.1) id
    rw [hr]
    by_contra hjl
    apply hj
    obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
    show (if s < n + 2 ∧ kp ty u v s = true then fld N c s else 0) = 0
    rw [if_neg (fun q => by omega)]
  have final : ∀ dead, dead.testBit e = false → surv N (Nat.sub (n + 2) 2) S cs.length (cat S cs) PR OP Ls
      (Nat.xor (Nat.sub (Nat.pow 2 (Nat.mul L2 Ls.length)) 1) (Nat.land (Nat.sub (Nat.pow 2 (Nat.mul L2 Ls.length)) 1)
        (Nat.lor dead (Nat.mul (Nat.mod dup (Nat.pow 2 L2)) (rp L2 Ls.length))))) = true → False := by
    intro dead hdead0 h
    have hk := surv_use Ls _ h ti hti oi ho p hp i hi (by
      show (_ : ℕ).testBit e = true
      rw [tx, tl, tor, hMe, hdead0, hdup1]; rfl)
    rw [hpe] at hk
    obtain ⟨hc0c, hSt⟩ := cut_st (n := n) hcD hlS
    obtain ⟨q, hq, c', hc', hst⟩ := kid_use (n := n) hk (by rw [hSt]; exact hcard) hu hv hlt
    rw [hSt, hc0c u hu, hc0c v hv] at hst
    have := hD q hq c' hc' (by rw [hst]; exact hcd)
    rw [hst] at this
    exact this mm hL'
  obtain ⟨dA, h, hdA⟩ := ev_use h hMe
  have hA0 : Sep N G false (chd ty T a b g) → Col N G false (chd ty T a b g) (k + 2 - (n + 1 + mo ty)) → dA.testBit e = false := by
    intro hsep hcol
    have hfail := fail (e := e) (ω := ω) (P := P) (Q := Q') hsl1 hsl2 hPf
      (by
        intro r hr
        obtain ⟨q, hq, hrq⟩ := hQ' r hr
        obtain ⟨y, hy, hrow⟩ := hQ q hq
        refine ⟨y, (hPY y hy).1, (hPY y hy).2, fun j => ⟨fun hb => ?_, fun hj hz => ?_⟩⟩
        · rw [hrq j, Bool.and_eq_true, Bool.not_eq_true', hrow.2 j] at hb; exact hb.2
        · rw [hrq j, hrow.2 j, hz]
          have := hlen q (.inr hrow.1) j hj
          simp [this])
      hsep hcol
    rw [Bool.eq_false_iff]
    intro hd
    rcases hdA hd with q | ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact hfail.1 q
    · rw [hmask, decide_eq_true_eq] at q1
      exact hfail.2.1 (by omega) q2
    · rw [hmask, decide_eq_true_eq] at q1
      exact hfail.2.2 (by omega) q2
  cases hs1 : Nat.ble s 1 with
  | true =>
    rw [hs1, cond_true] at h
    have hs2 : s ≤ 1 := Nat.le_of_ble_eq_true hs1
    rcases hfit with ⟨_, q1, q2⟩ | ⟨_, q1, _⟩
    · exact final dA (hA0 q1 q2) h
    · omega
  | false =>
    rw [hs1, cond_false] at h
    obtain ⟨dB, h, hdB⟩ := ev2_use h hMe
    refine final _ ?_ h
    rw [tl, tor, hmask]
    rcases hfit with ⟨_, q1, q2⟩ | ⟨_, q0, q1, q2⟩
    · rw [hA0 q1 q2, Bool.false_and]
    · have hfail := fail2 (e := e) (ω := ω) (P := P) (Q := Q) hsl1 hsl2
        (fun r hr => ⟨hPf r hr, by
          obtain ⟨x, hx, hrow⟩ := hP r hr
          exact hlen r (.inr hrow.1)⟩)
        (by
          intro r hr
          obtain ⟨y, hy, hrow⟩ := hQ r hr
          exact ⟨y, (hPY y hy).1, (hPY y hy).2, hrow.2⟩)
        q1 q2
      have hB0 : dB.testBit e = false := by
        rw [Bool.eq_false_iff]
        intro hd
        rcases hdB hd with q | ⟨q3, q⟩ | ⟨q3, q⟩
        · exact hfail.1 q
        · rw [hmask, decide_eq_true_eq] at q3
          exact hfail.2.1 (by omega) q
        · rw [hmask, decide_eq_true_eq] at q3
          exact hfail.2.2 (by omega) q
      rw [hB0, Bool.or_false, decide_eq_false (by omega), Bool.and_false]

theorem dead_of {N G l n S S' s k : ℕ} {PR PN : List (ℕ × ℕ)} {SN PX PY : List ℕ} {Ls Ln : List (ℕ × List (ℕ × BinaryTree ℕ))}
    {t : BinaryTree ℕ} (h1 : chunk N l S s 1 PR [0, 1] SN PX PY Ls t = true)
    (h2 : s ≤ 1 ∨ chunk N l S' s 0 PN [2] SN PX PY Ln t = true) (hln : l = n + 2) (hsl : s + l = k + 3)
    (hSN : SN = List.range l) (hPX : ∀ x ∈ PX, x < N ∧ G.testBit x = true) (hPY : ∀ y ∈ PY, y < N ∧ G.testBit y = false)
    (hcov : ∀ x < N, x ∈ PX ∨ x ∈ PY) (hPR : ∀ v < l, ∀ u < v, ∃ p < PR.length, PR.getD p (0, 0) = (u, v))
    (hPN : ∀ u < l, ∃ p < PN.length, ∃ v < l, u ≠ v ∧ PN.getD p (0, 0) = (u, v))
    (hLs : ∀ ty < 4, mo ty + 1 ≤ s → ∃ ti < Ls.length, (Ls.getD ti (0, [])).1 = ty)
    (hLn : ∀ ty < 4, (ty = 1 ∨ ty = 3) → mo ty + 1 ≤ s → ∃ ti < Ln.length, (Ln.getD ti (0, [])).1 = ty)
    (hD : ∀ q ∈ Ls, ∀ p ∈ q.2, Dead N G k (lv n q.1) p.2) (hDn : ∀ q ∈ Ln, ∀ p ∈ q.2, Dead N G k (lv n q.1) p.2) :
    Dead N G (k + 1) l t := by
  intro c hmem hcard m hL
  have hmem' : ∀ (L : List (ℕ × List (ℕ × BinaryTree ℕ))) ti, ti < L.length → L.getD ti (0, []) ∈ L := by
    intro L ti h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  have hnw : ∀ o a b, wop o a b = nw (Nat.sub (Nat.pow 2 N) 1) ([0, 1].getD (if o = true then 0 else 1) 0) a b := by
    intro o a b
    cases o <;> rfl
  have key : ∀ u v, u < v → v < l → ∀ o : Bool, wop o (fld N c u) (fld N c v) ∉ St N l c → 0 < wop o (fld N c u) (fld N c v) →
      wop o (fld N c u) (fld N c v) ≠ 2 ^ N - 1 → ∀ ty < 4, ∀ m,
      ¬ Live N G k m (chd ty (St N l c) (fld N c u) (fld N c v) (wop o (fld N c u) (fld N c v))) := by
    intro u v huv hv o hgT hg0 hg1 ty hty4 m hL'
    have hu : u < l := by omega
    have hcd := chd_card (n := n) (ty := ty) (by rw [hcard, hln]) (mem_St.2 ⟨u, hu, rfl⟩) (mem_St.2 ⟨v, hv, rfl⟩)
      (fun e => by have := St_inj hcard hu hv e; omega) hgT
    have hk := hL'.fit.1
    rw [hcd, lv_mo n ty hty4] at hk
    obtain ⟨ti, hti, hte⟩ := hLs ty hty4 (by omega)
    obtain ⟨p, hp, hpe⟩ := hPR v hv u huv
    rw [hnw] at hgT hg0 hg1 hL'
    subst hte
    exact chunk_use h1 hln hsl hSN hPX hPY hcov hmem hcard hp hpe hu hv (by omega)
      (show (if o = true then 0 else 1) < 2 by cases o <;> decide) hti hty4 (fun _ => huv) (hD _ (hmem' Ls ti hti)) hgT hg0
      (.inr hg1) m hL'
  rcases hL with ⟨_, hTG⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, h1', hl⟩ | ⟨m', hm', a, ha, hg, h0, hl⟩
  · rw [hTG, Finset.card_singleton] at hcard; omega
  · obtain ⟨u, hu, rfl⟩ := mem_St.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_St.1 hb
    rcases Nat.lt_trichotomy u v with huv | huv | huv
    · have hkey := key u v huv hv o hg h0 h1'
      rcases hl with hl | hl | hl
      · exact hkey 3 (by omega) _ hl
      · exact hkey 2 (by omega) _ hl
      · rw [Finset.erase_right_comm] at hl; exact hkey 0 (by omega) _ hl
    · exact hab (by rw [huv])
    · rw [wop_comm] at hg h0 h1' hl
      have hkey := key v u huv hu o hg h0 h1'
      rcases hl with hl | hl | hl
      · exact hkey 3 (by omega) _ hl
      · exact hkey 1 (by omega) _ hl
      · exact hkey 0 (by omega) _ hl
  · obtain ⟨u, hu, rfl⟩ := mem_St.1 ha
    obtain ⟨p, hp, v, hv, huv, hpe⟩ := hPN u hu
    have kn : ∀ ty, (ty = 1 ∨ ty = 3) →
        ¬ Live N G k m' (chd ty (St N l c) (fld N c u) (fld N c v) (2 ^ N - 1 ^^^ fld N c u)) := by
      intro ty hty hL'
      have hty4 : ty < 4 := by omega
      have hn0 : ty ≠ 0 := by omega
      have hcd := chd_card (n := n) (ty := ty) (by rw [hcard, hln]) (mem_St.2 ⟨u, hu, rfl⟩) (mem_St.2 ⟨v, hv, rfl⟩)
        (fun e => huv (St_inj hcard hu hv e)) hg
      have hk := hL'.fit.1
      rw [hcd, lv_mo n ty hty4] at hk
      have hs2 : ¬ s ≤ 1 := by
        have : 1 ≤ mo ty := by interval_cases ty <;> first | exact absurd rfl hn0 | decide
        omega
      obtain ⟨ti, hti, hte⟩ := hLn ty hty4 hty (by omega)
      subst hte
      exact chunk_use (oi := 0) (h2.resolve_left hs2) hln hsl hSN hPX hPY hcov hmem hcard hp hpe hu hv huv (by decide) hti hty4
        (fun q => absurd q hn0) (hDn _ (hmem' Ln ti hti)) hg h0 (.inl rfl) m' hL'
    rcases hl with hl | hl
    · exact kn 3 (.inr rfl) hl
    · exact kn 1 (.inl rfl) hl

def ein (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

def Us (out : ℕ) : List Gate → ℕ → ℕ → Prop
  | [], _, w => w = out
  | g :: gs, n, w => Us out gs (n + 1) w ∨ (Us out gs (n + 1) n ∧ w ∈ ein g)

def cst (O w : ℕ) : Prop := w = 0 ∨ w = O

open Classical in
noncomputable def ns (O out : ℕ) : List Gate → List ℕ → ℕ
  | [], _ => 0
  | g :: gs, W => (if Us out gs (W.length + 1) W.length ∧ ¬ ∃ i ∈ ein g, cst O (W.getD i 0) then 1 else 0) +
      ns O out gs (W ++ [gw O W g])

theorem getD_app (W : List ℕ) (x : ℕ) {i : ℕ} (hi : i < W.length) : (W ++ [x]).getD i 0 = W.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_last (W : List ℕ) (x : ℕ) : (W ++ [x]).getD W.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem gw_cases {N : ℕ} (W : List ℕ) (hW : ∀ w ∈ W, w < 2 ^ N) (g : Gate) (h : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hl : g.inputs.length ≤ 2) :
    (cst (2 ^ N - 1) (gw (2 ^ N - 1) W g) ∨ ∃ i ∈ ein g, gw (2 ^ N - 1) W g = W.getD i 0) ∨
    ((¬ ∃ i ∈ ein g, cst (2 ^ N - 1) (W.getD i 0)) ∧
      ((∃ i ∈ ein g, ∃ j ∈ ein g, W.getD i 0 ≠ W.getD j 0 ∧ ∃ o, gw (2 ^ N - 1) W g = wop o (W.getD i 0) (W.getD j 0)) ∨
        (g.op = .not ∧ ∃ i ∈ ein g, gw (2 ^ N - 1) W g = 2 ^ N - 1 ^^^ W.getD i 0))) := by
  obtain ⟨op, is⟩ := g
  by_cases hop : op = .not
  · subst hop
    cases is with
    | nil => exact .inl (.inl (.inr (Nat.xor_zero _)))
    | cons i is =>
      have he : ein ⟨GateOp.not, i :: is⟩ = [i] := rfl
      have e : gw (2 ^ N - 1) W ⟨GateOp.not, i :: is⟩ = 2 ^ N - 1 ^^^ W.getD i 0 := rfl
      rw [he, e]
      by_cases hc : cst (2 ^ N - 1) (W.getD i 0)
      · rcases hc with q | q
        · exact .inl (.inl (.inr (by rw [q, Nat.xor_zero])))
        · exact .inl (.inl (.inl (by rw [q, Nat.xor_self])))
      · exact .inr ⟨by simpa using hc, .inr ⟨rfl, i, by simp, rfl⟩⟩
  · replace h : op = .and ∨ op = .or := by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h hop
    have he : ein ⟨op, is⟩ = is := by rcases h with h | h <;> subst h <;> rfl
    rw [he]
    simp only at hl
    match is, hl with
    | [], _ =>
      rcases h with h | h <;> subst h
      · exact .inl (.inl (.inr rfl))
      · exact .inl (.inl (.inl rfl))
    | [i], _ =>
      refine .inl (.inr ⟨i, by simp, ?_⟩)
      rcases h with h | h <;> subst h
      · exact andO (getD_lt W hW i)
      · exact Nat.or_zero _
    | [i, j], _ =>
      have la := getD_lt W hW i
      have lb := getD_lt W hW j
      have e : ∃ o, gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = wop o (W.getD i 0) (W.getD j 0) := by
        rcases h with h | h <;> subst h
        · exact ⟨true, by show W.getD i 0 &&& (W.getD j 0 &&& (2 ^ N - 1)) = _; rw [andO lb]; rfl⟩
        · exact ⟨false, by show W.getD i 0 ||| (W.getD j 0 ||| 0) = _; rw [Nat.or_zero]; rfl⟩
      obtain ⟨o, e⟩ := e
      by_cases hab : W.getD i 0 = W.getD j 0
      · refine .inl (.inr ⟨i, by simp, ?_⟩)
        rw [e, ← hab]
        cases o
        · exact Nat.or_self _
        · exact Nat.and_self _
      · by_cases hc : ∃ r ∈ [i, j], cst (2 ^ N - 1) (W.getD r 0)
        · left
          rw [e]
          generalize ha : W.getD i 0 = a at *
          generalize hb : W.getD j 0 = b at *
          have hc' : cst (2 ^ N - 1) a ∨ cst (2 ^ N - 1) b := by
            obtain ⟨r, hr, hc⟩ := hc
            rcases List.mem_cons.1 hr with q | q
            · rw [q, ha] at hc; exact .inl hc
            · rw [List.mem_singleton.1 q, hb] at hc; exact .inr hc
          have mi : ∃ r ∈ [i, j], a = W.getD r 0 := ⟨i, by simp, ha.symm⟩
          have mj : ∃ r ∈ [i, j], b = W.getD r 0 := ⟨j, by simp, hb.symm⟩
          cases o
          · show cst _ (a ||| b) ∨ ∃ r ∈ [i, j], a ||| b = W.getD r 0
            rcases hc' with (q | q) | (q | q)
            · rw [q, Nat.zero_or]; exact .inr mj
            · rw [q, Nat.or_comm, orO lb]; exact .inl (.inr rfl)
            · rw [q, Nat.or_zero]; exact .inr mi
            · rw [q, orO la]; exact .inl (.inr rfl)
          · show cst _ (a &&& b) ∨ ∃ r ∈ [i, j], a &&& b = W.getD r 0
            rcases hc' with (q | q) | (q | q)
            · rw [q, Nat.zero_and]; exact .inl (.inl rfl)
            · rw [q, Nat.and_comm, andO lb]; exact .inr mj
            · rw [q, Nat.and_zero]; exact .inl (.inl rfl)
            · rw [q, andO la]; exact .inr mi
        · exact .inr ⟨hc, .inl ⟨i, by simp, j, by simp, hab, o, e⟩⟩
open Classical in
theorem ns_cons (O out : ℕ) (g : Gate) (gs : List Gate) (W : List ℕ) : ns O out (g :: gs) W =
    (if Us out gs (W.length + 1) W.length ∧ ¬ ∃ i ∈ ein g, cst O (W.getD i 0) then 1 else 0) + ns O out gs (W ++ [gw O W g]) := rfl

def Av (out : ℕ) (gs : List Gate) (W : List ℕ) (w : ℕ) : Prop := ∃ i, i < W.length ∧ Us out gs W.length i ∧ W.getD i 0 = w

theorem lt_of_getD {W : List ℕ} {i : ℕ} (h : W.getD i 0 ≠ 0) : i < W.length := by
  by_contra hn
  exact h (List.getD_eq_default _ _ (by omega))

theorem len_app (W : List ℕ) (x : ℕ) : (W ++ [x]).length = W.length + 1 := by rw [List.length_append, List.length_singleton]

theorem app_lt {N : ℕ} {W : List ℕ} (hW : ∀ w ∈ W, w < 2 ^ N) (g : Gate) : ∀ w ∈ W ++ [gw (2 ^ N - 1) W g], w < 2 ^ N := by
  intro w hw
  rcases List.mem_append.1 hw with h | h
  · exact hW w h
  · rw [List.mem_singleton.1 h]; exact gw_lt W hW g

theorem live_of_use {N out G : ℕ} : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) → (∀ w ∈ W, w < 2 ^ N) →
    G = (run (2 ^ N - 1) gs W).getD out 0 → ¬ cst (2 ^ N - 1) G →
    ∃ (m : ℕ) (T : Finset ℕ), (∀ w ∈ T, ¬ cst (2 ^ N - 1) w ∧ Av out gs W w) ∧ Live N G (ns (2 ^ N - 1) out gs W) m T
  | [], W, _, _, hG, hc => by
    refine ⟨0, {G}, fun w hw => ?_, Live.leaf _⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    have e : W.getD out 0 = w := hG.symm
    exact ⟨hc, out, lt_of_getD (fun q => hc (.inl (e.symm.trans q))), rfl, e⟩
  | g :: gs, W, hg, hW, hG, hc => by
    obtain ⟨gop, glen⟩ := hg g (by simp)
    obtain ⟨m, T, hT, hL⟩ := live_of_use (out := out) gs (W ++ [gw (2 ^ N - 1) W g]) (fun g h => hg g (by simp [h])) (app_lt hW g) hG hc
    have hcase := gw_cases W hW g gop glen
    rw [ns_cons]
    generalize hxd : gw (2 ^ N - 1) W g = x at *
    have hsplit : ∀ w ∈ T, Av out (g :: gs) W w ∨ (w = x ∧ Us out gs (W.length + 1) W.length) := by
      intro w hw
      obtain ⟨i, hi, hu, he⟩ := (hT w hw).2
      rw [len_app] at hi hu
      by_cases h : i < W.length
      · exact .inl ⟨i, h, .inl hu, by rw [← he, getD_app W x h]⟩
      · have e : i = W.length := by omega
        rw [e, getD_last] at he
        rw [e] at hu
        exact .inr ⟨he.symm, hu⟩
    have hin : Us out gs (W.length + 1) W.length → ∀ i ∈ ein g, ¬ cst (2 ^ N - 1) (W.getD i 0) → Av out (g :: gs) W (W.getD i 0) :=
      fun hu i hi hn => ⟨i, lt_of_getD fun q => hn (.inl q), .inr ⟨hu, hi⟩, rfl⟩
    have keep : (x ∈ T → Us out gs (W.length + 1) W.length → Av out (g :: gs) W x) →
        ∀ w ∈ T, ¬ cst (2 ^ N - 1) w ∧ Av out (g :: gs) W w := by
      intro h w hw
      refine ⟨(hT w hw).1, (hsplit w hw).elim id fun q => ?_⟩
      rw [q.1]; exact h (q.1 ▸ hw) q.2
    have hold : Us out gs (W.length + 1) W.length → x ∈ T → (cst (2 ^ N - 1) x ∨ ∃ i ∈ ein g, x = W.getD i 0) →
        Av out (g :: gs) W x := by
      intro hu hx h
      rcases h with h | ⟨i, hi, e⟩
      · exact absurd h (hT x hx).1
      · rw [e]; exact hin hu i hi (e ▸ (hT x hx).1)
    by_cases hst : Us out gs (W.length + 1) W.length ∧ ¬ ∃ i ∈ ein g, cst (2 ^ N - 1) (W.getD i 0)
    · rw [if_pos hst, Nat.add_comm]
      obtain ⟨hu, hnc⟩ := hst
      by_cases hx : x ∈ T ∧ ¬ Av out (g :: gs) W x
      · obtain ⟨xT, xA⟩ := hx
        have xc := (hT x xT).1
        have hp : insert x (T.erase x) = T := Finset.insert_erase xT
        have hR : ∀ w ∈ T.erase x, ¬ cst (2 ^ N - 1) w ∧ Av out (g :: gs) W w := by
          intro w hw
          refine ⟨(hT w (Finset.mem_of_mem_erase hw)).1, (hsplit w (Finset.mem_of_mem_erase hw)).elim id fun q => ?_⟩
          exact absurd q.1 (Finset.ne_of_mem_erase hw)
        have hA : ∀ i ∈ ein g, ¬ cst (2 ^ N - 1) (W.getD i 0) ∧ Av out (g :: gs) W (W.getD i 0) := fun i hi =>
          ⟨fun q => hnc ⟨i, hi, q⟩, hin hu i hi fun q => hnc ⟨i, hi, q⟩⟩
        rcases hcase with h | ⟨_, h | ⟨hnot, i, hi, hop⟩⟩
        · exact absurd (hold hu xT h) xA
        · obtain ⟨i, hi, j, hj, ab, o, hop⟩ := h
          have ha' := hA i hi
          have hb' := hA j hj
          generalize W.getD i 0 = a at *
          generalize W.getD j 0 = b at *
          generalize T.erase x = R at *
          subst hp
          have hTT : ∀ w ∈ insert a (insert b R), ¬ cst (2 ^ N - 1) w ∧ Av out (g :: gs) W w := by
            intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact ha'
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact hb'
            · exact hR w hw
          have xn : x ∉ insert a (insert b R) := fun h => xA (hTT x h).2
          have x0 : 0 < x := Nat.pos_of_ne_zero fun q => xc (.inl q)
          have x1 : x ≠ 2 ^ N - 1 := fun q => xc (.inr q)
          have ma : a ∈ insert a (insert b R) := by simp
          have mb : b ∈ insert a (insert b R) := by simp
          refine ⟨m, insert a (insert b R), hTT, Or.inr (Or.inl ?_)⟩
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
        · have ha' := hA i hi
          generalize W.getD i 0 = a at *
          generalize T.erase x = R at *
          subst hp
          have hTT : ∀ w ∈ insert a R, ¬ cst (2 ^ N - 1) w ∧ Av out (g :: gs) W w := by
            intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact ha'
            · exact hR w hw
          have x0 : 0 < x := Nat.pos_of_ne_zero fun q => xc (.inl q)
          refine ⟨m + 1, insert a R, hTT, Or.inr (Or.inr ⟨m, rfl, a, by simp, ?_, hop ▸ x0, ?_⟩)⟩
          · rw [← hop]
            exact fun h => xA (hTT x h).2
          · rw [← hop]
            by_cases ha : a ∈ R
            · left; rw [Finset.insert_eq_of_mem ha]; exact hL
            · right; rw [Finset.erase_insert ha]; exact hL
      · refine ⟨m, T, keep fun hxT _ => ?_, hL.succ⟩
        by_contra q
        exact hx ⟨hxT, q⟩
    · rw [if_neg hst, Nat.zero_add]
      refine ⟨m, T, keep fun hxT hu => ?_, hL⟩
      refine hold hu hxT ?_
      rcases hcase with h | ⟨h, _⟩
      · exact h
      · exact absurd ⟨hu, h⟩ hst

theorem ns_step (O out : ℕ) (g : Gate) (gs : List Gate) (W : List ℕ) :
    ns O out (g :: gs) W ≤ 1 + ns O out gs (W ++ [gw O W g]) ∧
    ((∃ i ∈ ein g, cst O (W.getD i 0)) → ns O out (g :: gs) W = ns O out gs (W ++ [gw O W g])) := by
  rw [ns_cons]
  refine ⟨by split_ifs <;> omega, fun h => ?_⟩
  rw [if_neg fun q => q.2 h, Nat.zero_add]

theorem ein_len (g : Gate) (h : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) : (ein g).length ≤ 2 := by
  obtain ⟨op, is⟩ := g
  rcases h with h | h | h <;> simp only at h <;> subst h
  · exact hl
  · exact hl
  · show (is.take 1).length ≤ 2
    rw [List.length_take]; omega

theorem ns_card {N out : ℕ} : ∀ (gs : List Gate) (W : List ℕ) (D : Finset ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) → (∀ w ∈ W, w < 2 ^ N) →
    ¬ cst (2 ^ N - 1) ((run (2 ^ N - 1) gs W).getD out 0) →
    (∀ i ∈ D, i < W.length ∧ cst (2 ^ N - 1) (W.getD i 0) ∧ Us out gs W.length i) →
    ns (2 ^ N - 1) out gs W + D.card ≤ gs.length
  | [], W, D, _, _, hc, hD => by
    have : D = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨_, h1, h2⟩ := hD i hi
      have e : i = out := h2
      exact hc (e ▸ h1)
    rw [this]; exact Nat.le_refl 0
  | g :: gs, W, D, hg, hW, hc, hD => by
    classical
    obtain ⟨gop, glen⟩ := hg g (by simp)
    have hg' : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := fun g h => hg g (by simp [h])
    obtain ⟨st1, st2⟩ := ns_step (2 ^ N - 1) out g gs W
    have hW' := app_lt hW g
    have hcase := gw_cases W hW g gop glen
    have up : ∀ i, i < W.length → cst (2 ^ N - 1) (W.getD i 0) → Us out gs (W.length + 1) i →
        i < (W ++ [gw (2 ^ N - 1) W g]).length ∧ cst (2 ^ N - 1) ((W ++ [gw (2 ^ N - 1) W g]).getD i 0) ∧
        Us out gs (W ++ [gw (2 ^ N - 1) W g]).length i := by
      intro i hi h1 h2
      rw [len_app, getD_app W _ hi]
      exact ⟨by omega, h1, h2⟩
    rw [List.length_cons]
    set D1 := D.filter (fun i => Us out gs (W.length + 1) i) with hD1
    set D2 := D.filter (fun i => ¬ Us out gs (W.length + 1) i) with hD2
    have hcard : D1.card + D2.card = D.card := Finset.card_filter_add_card_filter_not _
    have hu1 : ∀ i ∈ D1, i < W.length ∧ cst (2 ^ N - 1) (W.getD i 0) ∧ Us out gs (W.length + 1) i := by
      intro i hi
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hi
      exact ⟨(hD i q1).1, (hD i q1).2.1, q2⟩
    have ih1 := ns_card (out := out) gs (W ++ [gw (2 ^ N - 1) W g]) D1 hg' hW' hc fun i hi =>
      up i (hu1 i hi).1 (hu1 i hi).2.1 (hu1 i hi).2.2
    have hu2 : ∀ i ∈ D2, Us out gs (W.length + 1) W.length ∧ i ∈ ein g ∧ cst (2 ^ N - 1) (W.getD i 0) := by
      intro i hi
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hi
      have h := (hD i q1).2.2
      have h' := Or.resolve_left h q2
      exact ⟨h'.1, h'.2, (hD i q1).2.1⟩
    by_cases h0 : D2.card = 0
    · omega
    · obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      have e := st2 ⟨i, (hu2 i hi).2⟩
      have hsub : D2 ⊆ (ein g).toFinset := fun j hj => List.mem_toFinset.2 (hu2 j hj).2.1
      have hle : (ein g).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (ein_len g gop glen)
      by_cases h1 : D2.card ≤ 1
      · omega
      · have heq : D2 = (ein g).toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hall : ∀ j ∈ ein g, cst (2 ^ N - 1) (W.getD j 0) := fun j hj =>
          (hu2 j (heq ▸ List.mem_toFinset.2 hj)).2.2
        have hx : cst (2 ^ N - 1) (gw (2 ^ N - 1) W g) := by
          rcases hcase with h | ⟨h, _⟩
          · rcases h with h | ⟨j, hj, h⟩
            · exact h
            · rw [h]; exact hall j hj
          · exact absurd ⟨i, (hu2 i hi).2⟩ h
        have hn : W.length ∉ D1 := fun q => by have := (hu1 _ q).1; omega
        have ih2 := ns_card (out := out) gs (W ++ [gw (2 ^ N - 1) W g]) (insert W.length D1) hg' hW' hc fun j hj => by
          rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [len_app, getD_last]
            exact ⟨by omega, hx, (hu2 i hi).1⟩
          · exact up j (hu1 j hj).1 (hu1 j hj).2.1 (hu1 j hj).2.2
        rw [Finset.card_insert_of_notMem hn] at ih2
        have := Finset.card_le_card hsub
        omega
def okg (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

theorem goal_run {N G : ℕ} {C : Circuit} {BX : List ℕ} (hg : ∀ g ∈ C.gates, okg g)
    (hBX : ∀ w ∈ BX, w < 2 ^ N) (hG : G < 2 ^ N) (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p) :
    G = (run (2 ^ N - 1) C.gates BX).getD C.output 0 := by
  have hrl : ∀ gs W, (∀ w ∈ W, w < 2 ^ N) → ∀ w ∈ run (2 ^ N - 1) gs W, w < 2 ^ N := by
    intro gs
    induction gs with
    | nil => intro W h; exact h
    | cons g gs ih => intro W h; exact ih _ (app_lt h g)
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < N
  · rw [← hev t ht]
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
    rw [run_bit ht C.gates BX (fun g h => (hg g h).1), gd]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_lt _ (hrl C.gates BX hBX) _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem fld_cat {N : ℕ} {S : List ℕ} (h : ∀ w ∈ S, w < 2 ^ N) (r : ℕ) : fld N (cat N S) r = S.getD r 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [fld_bit]
  by_cases hb : b < N
  · rw [decide_eq_true hb, Bool.true_and, Nat.mul_comm, cat_bit hb]
  · rw [decide_eq_false hb, Bool.false_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_lt S h r) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem St_cat {N : ℕ} {S : List ℕ} (h : ∀ w ∈ S, w < 2 ^ N) : St N S.length (cat N S) = S.toFinset := by
  ext w
  rw [mem_St, List.mem_toFinset]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [fld_cat h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    exact List.getElem_mem hr
  · intro hw
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem hw
    refine ⟨r, hr, ?_⟩
    rw [fld_cat h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    exact e

noncomputable def rok (N : ℕ) (W : List (ℕ × ℕ)) (TT : List (List (ℕ × BinaryTree ℕ))) (S : List ℕ) : Bool :=
  (W.any fun p => S.all fun w => w.testBit p.1 == w.testBit p.2) || look (TT.getD S.length []) (cat N S)

theorem root_use {N K G m : ℕ} {W : List (ℕ × ℕ)} {TT : List (List (ℕ × BinaryTree ℕ))} {L : List ℕ} {T : Finset ℕ}
    (hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ N) (hW : ∀ p ∈ W, p.1 < N ∧ p.2 < N ∧ G.testBit p.2 = !G.testBit p.1)
    (hD : ∀ l, ∀ p ∈ TT.getD l [], Dead N G K l p.2) (hr : ∀ S ∈ L.sublists, rok N W TT S = true)
    (hT : ∀ w ∈ T, w ∈ L) (hlive : Live N G K m T) : False := by
  have hf : (L.filter fun w => decide (w ∈ T)).toFinset = T := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hT w h, h⟩⟩
  have h := hr _ (List.mem_sublists.2 (List.filter_sublist (p := fun w => decide (w ∈ T)) (l := L)))
  set S := L.filter fun w => decide (w ∈ T) with hS
  have hlt : ∀ w ∈ S, w < 2 ^ N := fun w hw => hL.2 w (List.mem_filter.1 hw).1
  unfold rok at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    rw [List.all_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := hW p hp
    obtain ⟨w, hw, hg⟩ := Live.sep _ _ _ hlive true (by simp) p.1 h1 p.2 h2 h3
    have h4 := h w (List.mem_toFinset.1 (by rw [hf]; exact hw))
    have h5 := (good_true _ _ _ _).1 hg
    rw [beq_iff_eq] at h4
    rw [h4, Bool.xor_self] at h5
    exact Bool.false_ne_true h5
  · obtain ⟨p, hp, h⟩ := look_use _ _ h
    have hc : (St N S.length (cat N S)).card = S.length := by
      rw [St_cat hlt, List.toFinset_card_of_nodup (hL.1.filter _)]
    refine hD _ p hp _ h hc m ?_
    rw [St_cat hlt, hf]
    exact hlive

theorem member {N K G K0 : ℕ} {C : Circuit} {BX L a d : List ℕ} {W : List (ℕ × ℕ)} {TT : List (List (ℕ × BinaryTree ℕ))}
    (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ K0)
    (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p)
    (hBX : ∀ w ∈ BX, w < 2 ^ N) (hG : G < 2 ^ N ∧ ¬ (G = 0 ∨ G = 2 ^ N - 1)) (hK : K0 = K + d.length) (hdn : d.Nodup)
    (hdc : ∀ i ∈ d, i < BX.length ∧ (BX.getD i 0 = 0 ∨ BX.getD i 0 = 2 ^ N - 1))
    (hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ N) (hLB : ∀ i < BX.length, i ∈ a ∨ BX.getD i 0 = 0 ∨ BX.getD i 0 = 2 ^ N - 1 ∨ BX.getD i 0 ∈ L)
    (hW : ∀ p ∈ W, p.1 < N ∧ p.2 < N ∧ G.testBit p.2 = !G.testBit p.1)
    (hD : ∀ l, ∀ p ∈ TT.getD l [], Dead N G K l p.2) (hr : ∀ S ∈ L.sublists, rok N W TT S = true)
    (hdu : ∀ i ∈ d, Us C.output C.gates BX.length i) (hau : ∀ i ∈ a, ¬ Us C.output C.gates BX.length i) : False := by
  have hrun := goal_run hg hBX hG.1 hev
  obtain ⟨m, T, hT, hL'⟩ := live_of_use (out := C.output) C.gates BX hg hBX hrun hG.2
  have hc := ns_card (out := C.output) C.gates BX d.toFinset hg hBX (hrun ▸ hG.2) fun i hi =>
    ⟨(hdc i (List.mem_toFinset.1 hi)).1, (hdc i (List.mem_toFinset.1 hi)).2, hdu i (List.mem_toFinset.1 hi)⟩
  rw [List.toFinset_card_of_nodup hdn] at hc
  refine root_use hL hW hD hr (fun w hw => ?_) (hL'.le (show _ ≤ K by omega))
  obtain ⟨hcw, i, hi, hu, rfl⟩ := hT w hw
  rcases hLB i hi with q | q | q | q
  · exact absurd hu (hau i q)
  · exact absurd (Or.inl q) hcw
  · exact absurd (Or.inr q) hcw
  · exact q

theorem sep_use {N G : ℕ} {C : Circuit} {BX l : List ℕ} {x y : ℕ} (hg : ∀ g ∈ C.gates, okg g)
    (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p)
    (hBX : ∀ w ∈ BX, w < 2 ^ N) (hG : G < 2 ^ N ∧ ¬ (G = 0 ∨ G = 2 ^ N - 1)) (hx : x < N) (hy : y < N)
    (hxy : G.testBit y = !G.testBit x) (hl : ∀ i < BX.length, i ∈ l ∨ (BX.getD i 0).testBit x = (BX.getD i 0).testBit y)
    (hn : ∀ i ∈ l, ¬ Us C.output C.gates BX.length i) : False := by
  obtain ⟨m, T, hT, hL⟩ := live_of_use (out := C.output) C.gates BX hg hBX (goal_run hg hBX hG.1 hev) hG.2
  obtain ⟨w, hw, hgd⟩ := Live.sep _ _ _ hL true (by simp) x hx y hy hxy
  obtain ⟨_, i, hi, hu, rfl⟩ := hT w hw
  have h5 := (good_true _ _ _ _).1 hgd
  rcases hl i hi with q | q
  · exact hn i q hu
  · rw [q, Bool.xor_self] at h5; exact Bool.false_ne_true h5

def allb : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, s, f => f s
  | n + 1, s, f => bif allb n (Nat.mul 2 s) f then allb n (Nat.succ (Nat.mul 2 s)) f else false

theorem allb_use {f : ℕ → Bool} : ∀ n s, allb n s f = true → ∀ r, r < 2 ^ n → f (s * 2 ^ n + r) = true
  | 0, s, h, r, hr => by
    have : r = 0 := by simpa using hr
    rw [this, pow_zero, Nat.mul_one, Nat.add_zero]; exact h
  | n + 1, s, h, r, hr => by
    have h' : (bif allb n (Nat.mul 2 s) f then allb n (Nat.succ (Nat.mul 2 s)) f else false) = true := h
    cases h1 : allb n (Nat.mul 2 s) f with
    | false => rw [h1, cond_false] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [h1, cond_true] at h'
      rw [pow_succ] at hr ⊢
      by_cases hr2 : r < 2 ^ n
      · have := allb_use n _ h1 r hr2
        rw [show s * (2 ^ n * 2) + r = Nat.mul 2 s * 2 ^ n + r by show _ = 2 * s * 2 ^ n + r; ring]
        exact this
      · have := allb_use n _ h' (r - 2 ^ n) (by omega)
        rw [show s * (2 ^ n * 2) + r = Nat.succ (Nat.mul 2 s) * 2 ^ n + (r - 2 ^ n) by
          show _ = (2 * s + 1) * 2 ^ n + (r - 2 ^ n)
          have : (2 * s + 1) * 2 ^ n = s * (2 ^ n * 2) + 2 ^ n := by ring
          omega]
        exact this

theorem bits_of (p : ℕ → Bool) : ∀ n, ∃ s < 2 ^ n, ∀ i < n, s.testBit i = p i
  | 0 => ⟨0, by norm_num, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨s, hs, h⟩ := bits_of p n
    have hb : ∀ j, (2 ^ n * (p n).toNat + s).testBit j = if j < n then s.testBit j else (p n).toNat.testBit (j - n) :=
      Nat.testBit_two_pow_mul_add _ hs
    refine ⟨2 ^ n * (p n).toNat + s, ?_, fun i hi => ?_⟩
    · rw [pow_succ]
      have : (p n).toNat ≤ 1 := Bool.toNat_le _
      nlinarith
    · rw [hb]
      by_cases hin : i < n
      · rw [if_pos hin]; exact h i hin
      · have e : i = n := by omega
        rw [if_neg hin, e, Nat.sub_self]
        cases p n <;> rfl

def cov (MB : List (List ℕ × List ℕ)) (DP : List (ℕ × ℕ × List ℕ)) (s : ℕ) : Bool :=
  (MB.any fun m => (m.2.all fun i => s.testBit i) && m.1.all fun i => !s.testBit i) ||
    DP.any fun q => q.2.2.all fun i => !s.testBit i

theorem cover {N G n : ℕ} {C : Circuit} {BX : List ℕ} {MB : List (List ℕ × List ℕ)} {DP : List (ℕ × ℕ × List ℕ)}
    (hg : ∀ g ∈ C.gates, okg g) (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p)
    (hBX : ∀ w ∈ BX, w < 2 ^ N) (hG : G < 2 ^ N ∧ ¬ (G = 0 ∨ G = 2 ^ N - 1)) (hn : BX.length = n)
    (hDP : ∀ q ∈ DP, q.1 < N ∧ q.2.1 < N ∧ G.testBit q.2.1 = !G.testBit q.1 ∧ (∀ i ∈ q.2.2, i < n) ∧
      ∀ i < n, i ∈ q.2.2 ∨ (BX.getD i 0).testBit q.1 = (BX.getD i 0).testBit q.2.1)
    (hMB : ∀ m ∈ MB, (∀ i ∈ m.2, i < n) ∧ ∀ i ∈ m.1, i < n) (hc : allb n 0 (cov MB DP) = true)
    (hM : ∀ m ∈ MB, (∀ i ∈ m.2, Us C.output C.gates n i) → (∀ i ∈ m.1, ¬ Us C.output C.gates n i) → False) : False := by
  classical
  obtain ⟨s, hs, hb⟩ := bits_of (fun i => decide (Us C.output C.gates n i)) n
  have h := allb_use n 0 hc s hs
  rw [Nat.zero_mul, Nat.zero_add] at h
  have hno : ∀ l : List ℕ, (∀ i ∈ l, i < n) → (l.all fun i => !s.testBit i) = true → ∀ i ∈ l, ¬ Us C.output C.gates n i := by
    intro l hl h i hi
    have := List.all_eq_true.1 h i hi
    rw [hb i (hl i hi)] at this
    simpa using this
  unfold cov at h
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨m, hm, h⟩ | ⟨q, hq, h⟩
  · rw [Bool.and_eq_true] at h
    refine hM m hm (fun i hi => ?_) (hno _ (hMB m hm).2 h.2)
    have := List.all_eq_true.1 h.1 i hi
    rw [hb i ((hMB m hm).1 i hi)] at this
    simpa using this
  · obtain ⟨q1, q2, q3, q4, q5⟩ := hDP q hq
    exact sep_use hg hev hBX hG q1 q2 q3 (hn ▸ q5) (hn ▸ hno _ q4 h)

theorem mnil {p : List ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (List ℕ × List ℕ)), p m := fun _ h => absurd h List.not_mem_nil

theorem mcons {p : List ℕ × List ℕ → Prop} {x : List ℕ × List ℕ} {M : List (List ℕ × List ℕ)} (h : p x) (hM : ∀ m ∈ M, p m) :
    ∀ m ∈ x :: M, p m := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | q
  · exact h
  · exact hM m q

theorem dnil {N G k l : ℕ} : ∀ p ∈ ([] : List (ℕ × BinaryTree ℕ)), Dead N G k l p.2 := fun _ h => absurd h List.not_mem_nil

theorem dcons {N G k l x : ℕ} {t : BinaryTree ℕ} {L : List (ℕ × BinaryTree ℕ)} (h : Dead N G k l t)
    (hL : ∀ p ∈ L, Dead N G k l p.2) : ∀ p ∈ (x, t) :: L, Dead N G k l p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | q
  · exact h
  · exact hL p q

theorem qnil {N G k n : ℕ} : ∀ q ∈ ([] : List (ℕ × List (ℕ × BinaryTree ℕ))), ∀ p ∈ q.2, Dead N G k (lv n q.1) p.2 :=
  fun _ h => absurd h List.not_mem_nil

theorem qcons {N G k n ty : ℕ} {a : List (ℕ × BinaryTree ℕ)} {L : List (ℕ × List (ℕ × BinaryTree ℕ))}
    (h : ∀ p ∈ a, Dead N G k (lv n ty) p.2) (hL : ∀ q ∈ L, ∀ p ∈ q.2, Dead N G k (lv n q.1) p.2) :
    ∀ q ∈ (ty, a) :: L, ∀ p ∈ q.2, Dead N G k (lv n q.1) p.2 := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | q'
  · exact h
  · exact hL q q'

theorem tnil {N G K i : ℕ} : ∀ l, ∀ p ∈ ([] : List (List (ℕ × BinaryTree ℕ))).getD l [], Dead N G K (i + l) p.2 :=
  fun _ _ h => absurd h List.not_mem_nil

theorem tcons {N G K i : ℕ} {a : List (ℕ × BinaryTree ℕ)} {L : List (List (ℕ × BinaryTree ℕ))}
    (h : ∀ p ∈ a, Dead N G K i p.2) (hL : ∀ l, ∀ p ∈ L.getD l [], Dead N G K (i + 1 + l) p.2) :
    ∀ l, ∀ p ∈ (a :: L).getD l [], Dead N G K (i + l) p.2 := by
  rintro (_ | l) p hp
  · exact h p hp
  · rw [show i + (l + 1) = i + 1 + l by omega]
    exact hL l p hp

theorem t0 {N G K : ℕ} {L : List (List (ℕ × BinaryTree ℕ))} (h : ∀ l, ∀ p ∈ L.getD l [], Dead N G K (0 + l) p.2) :
    ∀ l, ∀ p ∈ L.getD l [], Dead N G K l p.2 := fun l p hp => by
  have := h l p hp
  rwa [Nat.zero_add] at this

namespace c0

def WT : List ℕ := [0x22F22A22322220F2001FF1F11F015113111F11511110F1000FF0F00EE0DD0BB08007704002001000F008004002001000, 0x70066F66660F6005F555F5555445114FF4F44F045444F44C44544440F4003F33F133F33332F3223113002FF2F22F02A2, 0xC88C4FC44C00BBBBB0BAAB0BB00AFAAAFAAAA88A229F99F09999008FF8F88F08C88A888F88A88880F800777770755707, 0xFF4FF2FF0FAAF8FF88F80F55F44F22F1FF11F10F0FF04F02F00EEEEE0EAAE0EE00DDDDD0D55D0DD00CFCCF8CCFCCC]

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih q => bif Nat.beq q 0 then x else ih (Nat.sub q 1)) l

noncomputable def wt (r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (nth WT (Nat.div r 32)) (Nat.mul 12 (Nat.mod r 32))) 4096

noncomputable def cd (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x => bif Nat.beq x 0 then 0 else
    fc (Nat.mod x 128) fun r => fc (Nat.div x 128) fun y => Nat.add (Nat.mul (ih y) 4096) (wt r)) f

noncomputable def bt (d : ℕ) : (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ :=
  Nat.rec (motive := fun _ => (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ)
    (fun k x y => k .nil x y) (fun _ ih k => ih fun l x y =>
      fc (Nat.mul 4 (Nat.mod x 32)) fun a => fc (Nat.shiftRight x 5) fun x =>
        fc (Nat.add y (Nat.mod x (Nat.pow 2 a))) fun y => fc (Nat.shiftRight x a) fun x =>
          ih (fun r x z => k (.node (cd 7 y) l r) x z) x y) d

noncomputable def b (d x : ℕ) : BinaryTree ℕ := bt d (fun t _ _ => t) x 0

def z : BinaryTree ℕ := .nil

noncomputable def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node (cd 7 c) l r

def G : ℕ := 858

def PX : List ℕ := [1, 3, 4, 6, 8, 9]

def PY : List ℕ := [0, 2, 5, 7, 10, 11]

theorem hPX : ∀ x ∈ PX, x < 12 ∧ G.testBit x = true := by decide +kernel

theorem hPY : ∀ x ∈ PY, x < 12 ∧ G.testBit x = false := by decide +kernel

theorem hcov : ∀ x < 12, x ∈ PX ∨ x ∈ PY := by decide +kernel

theorem hG : G < 2 ^ 12 ∧ ¬ (G = 0 ∨ G = 2 ^ 12 - 1) := by decide +kernel

def PR2 : List (ℕ × ℕ) := [(0, 1)]

def PN2 : List (ℕ × ℕ) := [(0, 1), (1, 0)]

def SN2 : List ℕ := [0, 1]

theorem hSN2 : SN2 = List.range 2 := by decide +kernel

theorem hPR2 : ∀ v < 2, ∀ u < v, ∃ p < PR2.length, PR2.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN2 : ∀ u < 2, ∃ p < PN2.length, ∃ v < 2, u ≠ v ∧ PN2.getD p (0, 0) = (u, v) := by decide +kernel

def PR3 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

def PN3 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

def SN3 : List ℕ := [0, 1, 2]

theorem hSN3 : SN3 = List.range 3 := by decide +kernel

theorem hPR3 : ∀ v < 3, ∀ u < v, ∃ p < PR3.length, PR3.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN3 : ∀ u < 3, ∃ p < PN3.length, ∃ v < 3, u ≠ v ∧ PN3.getD p (0, 0) = (u, v) := by decide +kernel

def PR4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def PN4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

def SN4 : List ℕ := [0, 1, 2, 3]

theorem hSN4 : SN4 = List.range 4 := by decide +kernel

theorem hPR4 : ∀ v < 4, ∀ u < v, ∃ p < PR4.length, PR4.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN4 : ∀ u < 4, ∃ p < PN4.length, ∃ v < 4, u ≠ v ∧ PN4.getD p (0, 0) = (u, v) := by decide +kernel

def PR5 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def PN5 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

def SN5 : List ℕ := [0, 1, 2, 3, 4]

theorem hSN5 : SN5 = List.range 5 := by decide +kernel

theorem hPR5 : ∀ v < 5, ∀ u < v, ∃ p < PR5.length, PR5.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN5 : ∀ u < 5, ∃ p < PN5.length, ∃ v < 5, u ≠ v ∧ PN5.getD p (0, 0) = (u, v) := by decide +kernel

def PR6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def PN6 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

def SN6 : List ℕ := [0, 1, 2, 3, 4, 5]

theorem hSN6 : SN6 = List.range 6 := by decide +kernel

theorem hPR6 : ∀ v < 6, ∀ u < v, ∃ p < PR6.length, PR6.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN6 : ∀ u < 6, ∃ p < PN6.length, ∃ v < 6, u ≠ v ∧ PN6.getD p (0, 0) = (u, v) := by decide +kernel

def PR7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def PN7 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

def SN7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

theorem hSN7 : SN7 = List.range 7 := by decide +kernel

theorem hPR7 : ∀ v < 7, ∀ u < v, ∃ p < PR7.length, PR7.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN7 : ∀ u < 7, ∃ p < PN7.length, ∃ v < 7, u ≠ v ∧ PN7.getD p (0, 0) = (u, v) := by decide +kernel

noncomputable def a_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, []), (3, [])]

noncomputable def b_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, []), (3, [])]

theorem u_3_2 (t : BinaryTree ℕ) (h1 : chunk 12 2 24 3 1 PR2 [0, 1] SN2 PX PY a_3_2 t = true)
    (h2 : chunk 12 2 24 3 0 PN2 [2] SN2 PX PY b_3_2 t = true) : Dead 12 G 3 2 t :=
  dead_of (n := 0) (k := 2) (PN := PN2) (S' := 24) (Ln := b_3_2) h1 (.inr h2) rfl rfl hSN2 hPX hPY hcov hPR2 hPN2 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil (qcons dnil qnil)))) (qcons dnil (qcons dnil qnil))

noncomputable def t_3_2_0 : BinaryTree ℕ := (n 0x2854 (b 2 0x1020C50438784) z)

def d_3_2_0 : Dead 12 G 3 2 t_3_2_0 := u_3_2 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_2 : List (ℕ × BinaryTree ℕ) := [(0x9F0AAA, t_3_2_0)]

theorem D_3_2 : ∀ p ∈ T_3_2, Dead 12 G 3 2 p.2 := (dcons d_3_2_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_2), (1, []), (2, []), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, []), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 12 3 36 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 12 3 36 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 12 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 36) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons D_3_2 (qcons dnil (qcons dnil (qcons dnil qnil)))) (qcons dnil (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (n 0x3A754 (b 3 0x1830C404466D45B0018C18C5842B8765) (n 0x72350 (b 2 0x1437B1450492E785) z))

def d_4_3_0 : Dead 12 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0x2228889F0, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 12 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 130 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 12 4 130 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 12 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 130) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x1C7D8D4 (n 0xA628D4 (b 5 0x5018D435F031C10B20C7042823402320E0846D08A42FE4811703D9103042A0FC0B429143E001BF08D03FC22013188D44DA21C13BF911449094592446) (b 5 0x511F9049A94A382DB3F212529070427A35F9D20F719089C63823F3F2105B989A0034B0CE0C290617C5F29C31217FFF485B231861AD48CE35C8FA424A081DAE8929C531232471D2CF1C1061C50B4E5FC46)) (n 0x28BA675 (b 5 0x2008CEB4A44D01A090682078702417FFF28AEA71483C2064B41F26CD0C42C48AE7BF7665C79F29000F74484633081A06836F8E418418C00CF87C8E1C31C88028DA3914C58638FB87C7) (n 0x691BAFD (b 5 0x2F48471941000AB7D8F4610118C2EAC01D830024CBE79FA6D0E066207002F90020A54015F9D594C771F2570E1A85C2C1C3D81140939876110888AC25E4318157DC108052C0C5CE1F8C7) z)))

def d_4_4_0 : Dead 12 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0x4F4888F22FF2, t_4_4_0)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 12 G 4 4 p.2 := (dcons d_4_4_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 120 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 12 4 120 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 12 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 120) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0x1C48FDB (n 0xA60E54 (b 5 0x584FFC897F9A45F8B24498DC341034FB1A04836110A057147CE2C42801E063D078127418888484FD2350890943E429812278D40874712BA6) (b 5 0xE08828621EBA807146002A4000144E800B10039001FDBC905CC08B40C31910F08E09C62E3BC5E001A7D8DD014898004226F52C58B2106211812C58E53478C6642ADE20A09C3874C388C6)) (n 0x1CC6368 (b 5 0x3870EDF4C82F40A56F91B838DE4008980041800128C887054E944C94198642810348018F90C445611F219042695780C83103178721845842022C819640CE0438922EC7) (n 0x2E7236E (b 4 0x470B4886782B65BEA5220AF131F008E1BE80614600291CFC949181CA2740058801C800FEDE4839A46EA7) (n 0x38B636E (b 2 0x59E5104ED8860E1F8C7) (n 0x38C6371 (b 1 0x718C6987) z)))))

def d_5_4_0 : Dead 12 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0x22244F888F0F, t_5_4_0)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 12 G 5 4 p.2 := (dcons d_5_4_0 dnil)

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 12 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 12 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0x51C4AA60 (n 0x51C49176 (b 5 0xE085086362708E0A28500233120460441908868222210C060447022210E09FAFC84A21C10E7B7918E0000A4000006200E2A31F7D771841448AA24712388) (b 5 0x3867B07011412728CC22120884424110F84822110C8442322310019A88C2362708E0A822003801400A004A389235C8)) (n 0x51C714C6 (b 5 0x184885C130D87C85002801620010AB78828270E1EE68C944222B09FF910DC0092003400021FE69094438259BF2184FF466118818870CDE06A38954D08) (b 5 0xE08FFC88C09A430B3E8CC31025811E85BD86216090442212088482611771AB98F4233431F21888AC2E428010800C4006A38E2B8C8)))

def d_5_5_0 : Dead 12 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x51E48FAE (n 0x51CBA273 (b 5 0x2F88823E257418A09024120887F44EFA242113870FC7608DF2320D84504DCC32812688C82C11910E09CF28985033FD8214085FF64AA38FAEDA8) (b 5 0x1BFFC9483612731904E4C6A1379ED2E870D43FFCC42113870EE3449A11413870EAF4484160B068CFB46C11910F08C7C5B2240918882A39746A48)) (n 0x52471C79 (b 5 0x128874C635A31541F047C5615CA18BE8CE22C9800C480F854233C318019800C600626A3308D89C238210A19F80117ACFA0C300310A8028BB7D158786A3C9225C8) (b 5 0xAFEB16620670036F81B840D3E06612711FEF11000083FF0498819C00F80069EA3609049447FBC45A7320846046500330D7E8CE007013F818F09C2A48E4CA88)))

def d_5_5_1 : Dead 12 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x530BA354 (n 0x52E7236E (b 5 0xFF9EC18FFAFD4DA163E001A910CCFA578C70035040028817C945BBF0B162100193E8E7E0681209064301A0904C2815F10800D2006844320018C00C6056CAA4942EE28) (b 5 0x1E280167F349A1636F51984C241111285C261508AF0D2A07B022811000C60062A6360E87038150D84BC863022E818C00F06008A60C9C8C8)) (n 0x538C6373 (b 5 0x12885786B00379002163A932006C13FA1E0743812E21C047C42B032710C30CF346C12711C6F1100889FFB642516000DE18B78D400338700293FFD96C2A61746D08) (b 5 0x104945FFAE4C00220C056429F2006DF637051AFF2C01B2007C00359E700327E8C9F870A21001B058CC2A1A0A3DF195BD46812910AF0D600672004400021C8011BD46A718C6F28)))

def d_5_5_2 : Dead 12 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0xE2472A7C (n 0xE1E4974C (b 5 0x3CD0C807FE1A102000120085B32D6D141838E800670E0055C6BF931838E800670E0055AEBFB3428B2007E5F64D051B83B908221FF110520074003209FE0C83611411BFF3148006AB9C48DC8) (b 5 0x3000C418721D08B20D5E86C13801910A0321B08F90DB34661221088AC2709442814800EFA6082703FEC8209A8C77AC2CC40275061FF7003085401440000BC3CA1C8C8)) (n 0xE247EDEE (b 5 0x37C8F430150B85B98650220019650CC261108A8AC22180A0542A160B84BAC630228019D201169C882FC32098483C48E76EE8) (b 5 0x304430E21001BC08C30A27F140742D82F9143884006F1A3108A09028110A8505E0827D00514A1A58857EECBA103E0019D40E85409C48FEEEC8)))

def d_5_5_3 : Dead 12 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_4 : BinaryTree ℕ := (n 0xE38C5CC6 (n 0xE28E236E (b 5 0x235FE1742C6DEA3408C38D6006750314D1BD98C7FB160C27EB0063801FE4010E006EBF0468119BF8C427080E52001FC084237FFE5E0C0542E170E1D42C10DC87C49760F88) (b 5 0x14086006EEB043EFB22082904FFC8B56C3235592E850686D0034001C009D87F60D4003387002B2614167F349A1636F21B044230E358019D40E40063FD8B0620000031AB7801A8007C52354DC8)) (n 0xE5CE246E (b 5 0x38470000A41608C89C3863C14AB07C801B7C8E023226E619409679540D1021001A790CC386A860056F21B04424160E870301408AD0CAA07C718BE8C8) (b 5 0xA50D2C4ED631813DB4A018F3C00A77EC3FF28D0719C3801571AFE4C60E3A0019C380156BAFECD0A2C801F97D9214590036F71208443FE2709800F1E46E140019010CDF814BCB9C4CDC8)))

def d_5_5_4 : Dead 12 G 5 5 t_5_5_4 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_5 : BinaryTree ℕ := (n 0x125D23771 (b 5 0x2494397000085FA32510BFFFEF1EAFC88221C4D801AF3AC0185AFC8B61130327E889451BC359E178324A4416F80085FA32515328105A009B6033B55B2928B0006F865BC6BA819E0AC14A042460FAE8C9) (n 0x18391B771 (b 4 0x24080145FC00BE42AB6197AAC170000985033F3C33D845CF5FE98440C8A86005BD0020EDC377922C224BA66EE29) (n 0x1C5D1B9FC (b 3 0x2A198145FFFF78EBE800061802229FFFFFEF2167AFC8C307236EF89) (n 0x1C631B77C (b 2 0x88190800638C6348DC9) (b 1 0x38D236EF89)))))

def d_5_5_5 : Dead 12 G 5 5 t_5_5_5 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0xF0F022F444AAA, t_5_5_0), (0xF1113334448F8, t_5_5_1), (0xF444555888F11, t_5_5_2), (0xF01114448F8FF0, t_5_5_3), (0x1111F122244F888, t_5_5_4), (0x2224F4888F00FF0, t_5_5_5)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 12 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 (dcons d_5_5_4 (dcons d_5_5_5 dnil))))))

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 48 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 12 4 48 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 12 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 48) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x1CBA375 (b 3 0x1448C144E06231D60675952D28BB7D1634C7491CF26) z)

def d_6_4_0 : Dead 12 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0xF0444888F22, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 12 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 97 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 12 5 97 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 12 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 97) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0x51C71646 (b 5 0xC08417A0A2000056ADE240542E170E1A6F0E0222230A0502216097B8C6046003180189A8CC236270A8702C1508850DFBA08A3881C8C8) (n 0x52471773 (b 5 0x1289FF7890050490018C08FBAB00C4018506280002C800C60431D572620B054228250A448CA0068F1B25D0A8702912348018C00C5647A1C0888AC2A38E2E708) (b 5 0x1C380149BC00A800388018C00C8007EA260904945BC28011800C5EE00B8003180002E000127FD486198819C00CA0068EA3609049442BC330019400D3D46A48E2EF28)))

def d_6_5_0 : Dead 12 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x55D1B773 (b 5 0x1400E800650032448028A000148F1B200ED0032801B000C91200A480005C0002564011A006C0036F51B04824A215E1AC00DE4008200005C001C17A001B0A06FFE7B06356F0032000CA006A4A35BDC8) (n 0xE24B9EEE (b 5 0xBAAC170006300005C0002140A7F3486198819C00CA0068E436088461C6600328019D40C5286C110A209DAC6302784021FBA00188030A0C50000590018C0A304B5AE50ABA36EEA8) (b 5 0x564011A006C0036F21B044230E358019D40DD5608200005C001920141602CF60D0000006356F0032000CA006700338700293780150007100318019000FC84C1108838E005C49743DC8)))

def d_6_5_1 : Dead 12 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0x1238BB77C (b 4 0x1EDCFFFE20830A22801D000CA00648900514000291E36401DA00650036001922401490000BC71A46DC8) (n 0x125D1B77C (b 2 0x11FFFFA9EC2247236EE29) (n 0x1C5D1B77C (b 1 0x38BA36EE29) z)))

def d_6_5_2 : Dead 12 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0xF111888AAAF00, t_6_5_0), (0xF022244F888F00, t_6_5_1), (0x222444888F00FF0, t_6_5_2)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 12 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 dnil)))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 12 6 97 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 12 6 97 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 12 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 97) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0x28E246976E (b 5 0x4800DDC00920031810800014F7AB00D85032891828EBB7418A0000B20031811FCEBB60207FFFD001105185069001FBC756C1E1C30A0D2003E38EAD83BC0A24600264000000110000506289182BB7BEB56025FFFEE00012FFD80000099000000040E246141CA2460B0A3891C5C9) (n 0x28E2472371 (b 5 0x40542E1808AF0CC00650032811000C6006294330984424160E87030140A04436170F58880063022E818C00C60451C48E1F5CA) (b 5 0x104832180A85C301DE14008C006550320018C00E06009E7B04C00194085FF60A502BFD82140A7F3486198819C00CA0068EA3308848251C48E46E6A)))

def d_6_6_0 : Dead 12 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x28E38BA36D (b 5 0x60602811021AC08A04AB032811C00DD5608200005C001940890000B0167B06C281BFF9EC1B0A066AC5B0640019400CE00670E00526F002A000E200630032001FA88C251C49746ECA) (n 0x292388976E (b 5 0x6000DF0D000C900005C0019409FFFF60C608000508C755FD139061445003A0019400C91200A28000523C6C803B400CA006C003244802920001700009590046801B000DBC8661308848251C71746E6A) (b 5 0x5000D0006706005100002E000106030000EC00000659EBF8328660C6700340019C1801440000B80004ABF2218603A06340019000FD44C12092885786B00320018C00CBD600A52471146DCA)))

def d_6_6_1 : Dead 12 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x71238B9C6E (b 5 0x1408BD560B80004C0019409F0CF60C900005C001BDBA001920000B80033040002841807FFF9EC29FFFEE00013E38F3D7E49909060C5900340019000CE0400A200005C00020C060001D800000C80C0000084000000040EDCF5FCA102524BA36EE2A) (n 0x71438BA36E (b 5 0x385026063A001A000C8006702005100002E000106030000EC00000659EBF233054330633801A000C8006702005100002E00012AFC8861D0B1A000C8007E426088461C6E2471743DCA) (n 0x71C5D1B6EE (b 3 0x2000C80067020051C00028F060001D018000010E3071746DCA) (n 0x91C5D1B77C (b 2 0xFFFFFFFFAAA42E38BA36EE6A) z))))

def d_6_6_2 : Dead 12 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0xF0F0111444888F22, t_6_6_0), (0xF111444888DDDF00, t_6_6_1), (0x111222444888F00FF0, t_6_6_2)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 12 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 dnil)))

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 60 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 12 5 60 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 12 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 60) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0x538BA36E (b 3 0x240001700070000506280002C800C604A3891C5C8) (n 0xE38BA36E (b 2 0x24000170007C48E2EDC8) z))

def d_7_5_0 : Dead 12 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0xF0222444888F00, t_7_5_0)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 12 G 7 5 p.2 := (dcons d_7_5_0 dnil)

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 12 6 72 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 12 6 72 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 12 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 72) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (b 3 0x24000000002900000001028000007480002E000CA0451C48E2E8CA)

def d_7_6_0 : Dead 12 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0xF0111222444888F00, t_7_6_0)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 12 G 7 6 p.2 := (dcons d_7_6_0 dnil)

noncomputable def a_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_6), (1, []), (2, [])]

noncomputable def b_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_7_7 (t : BinaryTree ℕ) (h1 : chunk 12 7 84 2 1 PR7 [0, 1] SN7 PX PY a_7_7 t = true)
    (h2 : chunk 12 7 84 2 0 PN7 [2] SN7 PX PY b_7_7 t = true) : Dead 12 G 7 7 t :=
  dead_of (n := 5) (k := 6) (PN := PN7) (S' := 84) (Ln := b_7_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_6_6 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_7_7_0 : BinaryTree ℕ := (b 1 0x28E2471746DCC)

def d_7_7_0 : Dead 12 G 7 7 t_7_7_0 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_7 : List (ℕ × BinaryTree ℕ) := [(0xF0F0111222444888F00, t_7_7_0)]

theorem D_7_7 : ∀ p ∈ T_7_7, Dead 12 G 7 7 p.2 := (dcons d_7_7_0 dnil)

def L : List ℕ := [3840, 2184, 1092, 546, 273, 240, 15]

def W : List (ℕ × ℕ) := [(1, 0), (1, 5), (3, 2), (3, 11), (6, 10), (1, 2), (3, 0), (8, 10), (9, 11)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], T_7_5, T_7_6, T_7_7]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 12 G 7 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_7_5 (tcons D_7_6 (tcons D_7_7 tnil))))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 12 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 12 ∧ p.2 < 12 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

def hr : ∀ S ∈ L.sublists, rok 12 W TT S = true := by decide +kernel

end c0

namespace c1

def WT : List ℕ := [0x3C0003BF003BD003A00037F0037B00360000BF000A2000A00009F000840008200080000600005F00042000400003F0002200021000200001F0001E0001D0001B000060000400003000020000100000, 0x13FF013E4013E00109F01084010800101F010040100000BFF00BE200BE000842008220081F0080200800007FF007E00043F0041F00400003FF003FE003FD003FB003E4003E2003E1003E0003DF003DE, 0x7C4207C4007C3F07C2207C2007C1F07C0607C0407C0307C0207C0107C0007BDE07BC007800077BD0740006F7F06F7B06F6006C0006B5A01C1F01C00018260181F01800017E0014BF014A20141F01400, 0x8C21087FF087E1087E0084BF084A5084A3084A10847F084610843F0843D0843B08427084250842308421084200841F08400083FF083E00803F080200801F080040800007FFF07FE007CA007C8207C80, 0x10800103FF103E2103E010042100401001F10002100000FFFF0FFE10FCBF0FC7F0FC3F0FC3D0FC3B0FC230FC210FC200FC1F0FC040FC000EF7F0EF7B09C3F09C21094BF094A5094A10943F0942108C3F, 0x17C4017C0217C001784216F7B16F6216C4211C4211BE2118C21184611842113E01101F1100010FE210C4210BFF10BE610BE210BE010BC210B62108E2108C2108621085F1084610843108421084010802, 0x1FC421FC211FC001942118FFF18FE318C7F18C6318C6218C6118C6018C4218C2318C2118BE2188621884618842184611843F18423184211800017FFF17FE217FE017CC217C6217C5F17C4617C4317C42, 0x2189F21886218842149F21484213FF213E4213E0210E4210DF210C4210BF210A6210A5210A42109F2109E2109D210872108621085210842108021000203FF203E02001F200001FFFF1FFE31FC7F1FC63, 0x3109F3108430BE230842303FF303E0300002FCBF2FCA529CBF297FF297E5294FF294BF294BD294A7294A52949F29484290BF290A42909F290842843F284212800027FFF27FE427C9F27C8627C8427C00, 0xD837BD8360D8000D6B5AD6B42D6B40CE73FCE739CE720CE419C8339C63183FCE739FFF39FE739CFF39CE7394A5390843884237FE637CDF37CC637C8437C4237C0031BFF31BE6318DF318C6318C2318C0, 0xEF7BDEF7A0EF49DEF43DEF41FEF41DEF400E93BDE909DE9084E87BDE83FFE83FDE83BFE83BDE83A0E801DE8002E8000E7BDEE739FE739CE7380E039CDFC00DEF7FDEF7BDEF62DEF61DEF60DEC1BDEC00, 0xF8040F8021F8020F801FF8004F8002F8001F8000F7FC0F7C00F7BE0F7BDFF7BDEF7BDCF7BC4F7BC2F7BC0F781EF7800F1084F1080F03E0F03DEF03C0F0000EFFFFEFFBDEFC1FEFC1DEFC00EF7FDEF7BF, 0xF9400F93FFF93E4F90C4F90A4F909FF9085F9084F9080F9000F8C63F8BFFF8BE2F885FF8842F8800F87FFF87E1F84A1F843FF8421F8400F83FFF83FDF83E0F83BDF80A0F8084F8082F8080F8060F8042, 0xFFC9FFFC84FFC80FFC63FFC5FFFC42FFC40FFC3FFFC21FFC20FFC1FFFC04FFC02FFC01FFC00FFBC0FF800FF7BDFF400FEF7BFEF60FEC00FEB40F9CE7F98DFF98C6F9884F94BFF94A5F94A1F9484F9421, 0xFFFFDFFFE4FFFE2FFFE1FFFE0FFCC6FFCA5]

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih q => bif Nat.beq q 0 then x else ih (Nat.sub q 1)) l

noncomputable def wt (r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (nth WT (Nat.div r 32)) (Nat.mul 20 (Nat.mod r 32))) 1048576

noncomputable def cd (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x => bif Nat.beq x 0 then 0 else
    fc (Nat.mod x 512) fun r => fc (Nat.div x 512) fun y => Nat.add (Nat.mul (ih y) 1048576) (wt r)) f

noncomputable def bt (d : ℕ) : (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ :=
  Nat.rec (motive := fun _ => (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ)
    (fun k x y => k .nil x y) (fun _ ih k => ih fun l x y =>
      fc (Nat.mul 4 (Nat.mod x 32)) fun a => fc (Nat.shiftRight x 5) fun x =>
        fc (Nat.add y (Nat.mod x (Nat.pow 2 a))) fun y => fc (Nat.shiftRight x a) fun x =>
          ih (fun r x z => k (.node (cd 8 y) l r) x z) x y) d

noncomputable def b (d x : ℕ) : BinaryTree ℕ := bt d (fun t _ _ => t) x 0

def z : BinaryTree ℕ := .nil

noncomputable def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node (cd 8 c) l r

def G : ℕ := 104285

def PX : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 15, 16]

def PY : List ℕ := [1, 5, 7, 11, 13, 14, 17, 18, 19]

theorem hPX : ∀ x ∈ PX, x < 20 ∧ G.testBit x = true := by decide +kernel

theorem hPY : ∀ x ∈ PY, x < 20 ∧ G.testBit x = false := by decide +kernel

theorem hcov : ∀ x < 20, x ∈ PX ∨ x ∈ PY := by decide +kernel

theorem hG : G < 2 ^ 20 ∧ ¬ (G = 0 ∨ G = 2 ^ 20 - 1) := by decide +kernel

def PR3 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

def PN3 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

def SN3 : List ℕ := [0, 1, 2]

theorem hSN3 : SN3 = List.range 3 := by decide +kernel

theorem hPR3 : ∀ v < 3, ∀ u < v, ∃ p < PR3.length, PR3.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN3 : ∀ u < 3, ∃ p < PN3.length, ∃ v < 3, u ≠ v ∧ PN3.getD p (0, 0) = (u, v) := by decide +kernel

def PR4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def PN4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

def SN4 : List ℕ := [0, 1, 2, 3]

theorem hSN4 : SN4 = List.range 4 := by decide +kernel

theorem hPR4 : ∀ v < 4, ∀ u < v, ∃ p < PR4.length, PR4.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN4 : ∀ u < 4, ∃ p < PN4.length, ∃ v < 4, u ≠ v ∧ PN4.getD p (0, 0) = (u, v) := by decide +kernel

def PR5 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def PN5 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

def SN5 : List ℕ := [0, 1, 2, 3, 4]

theorem hSN5 : SN5 = List.range 5 := by decide +kernel

theorem hPR5 : ∀ v < 5, ∀ u < v, ∃ p < PR5.length, PR5.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN5 : ∀ u < 5, ∃ p < PN5.length, ∃ v < 5, u ≠ v ∧ PN5.getD p (0, 0) = (u, v) := by decide +kernel

def PR6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def PN6 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

def SN6 : List ℕ := [0, 1, 2, 3, 4, 5]

theorem hSN6 : SN6 = List.range 6 := by decide +kernel

theorem hPR6 : ∀ v < 6, ∀ u < v, ∃ p < PR6.length, PR6.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN6 : ∀ u < 6, ∃ p < PN6.length, ∃ v < 6, u ≠ v ∧ PN6.getD p (0, 0) = (u, v) := by decide +kernel

def PR7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def PN7 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

def SN7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

theorem hSN7 : SN7 = List.range 7 := by decide +kernel

theorem hPR7 : ∀ v < 7, ∀ u < v, ∃ p < PR7.length, PR7.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN7 : ∀ u < 7, ∃ p < PN7.length, ∃ v < 7, u ≠ v ∧ PN7.getD p (0, 0) = (u, v) := by decide +kernel

def PR8 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def PN8 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0)]

def SN8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

theorem hSN8 : SN8 = List.range 8 := by decide +kernel

theorem hPR8 : ∀ v < 8, ∀ u < v, ∃ p < PR8.length, PR8.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN8 : ∀ u < 8, ∃ p < PN8.length, ∃ v < 8, u ≠ v ∧ PN8.getD p (0, 0) = (u, v) := by decide +kernel

noncomputable def a_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_3_3 (t : BinaryTree ℕ) (h1 : chunk 20 3 60 2 1 PR3 [0, 1] SN3 PX PY a_3_3 t = true)
    (h2 : chunk 20 3 60 2 0 PN3 [2] SN3 PX PY b_3_3 t = true) : Dead 20 G 3 3 t :=
  dead_of (n := 1) (k := 2) (PN := PN3) (S' := 60) (Ln := b_3_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_3_3_0 : BinaryTree ℕ := (n 0x44A311D (b 2 0x4183516F3E50A412B2307) (b 1 0x8946A3A7))

def d_3_3_0 : Dead 20 G 3 3 t_3_3_0 := u_3_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_3 : List (ℕ × BinaryTree ℕ) := [(0x294BF303E030BE2, t_3_3_0)]

theorem D_3_3 : ∀ p ∈ T_3_3, Dead 20 G 3 3 p.2 := (dcons d_3_3_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_3_3), (2, T_3_3), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_3_3), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 20 3 60 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 20 3 60 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 20 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 60) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_3_3 (qcons D_3_3 (qcons dnil qnil)))) (qcons D_3_3 (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (n 0x28A3530 (b 3 0x3627FB19F0E8827FFD26B733E4308D2B146C42A215587) z)

def d_4_3_0 : Dead 20 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0x10842303E039CFF, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 20 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_3), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 20 4 156 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 20 4 156 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 20 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 156) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_3_3 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x2D2498F0F (n 0x229D55912 (b 5 0x40000001FDEE4650E500068D8880000003FFFE5CA1E0000000E4F18000C848000000408000018D7BC9FD90779F1668B43EE37000DD53800D7FC005EE40B2A05D3F989FFFFCC80C6EE640002161E469A071D0B7C714532998030990014DFDFD4C6780006572068914370591FAA0ED1D5E8E91137F468) (b 5 0x160025984FFED4C5E8E674A850885284BC164586E003799DC16592086BB042811A00259AFFED4AFFFF8540B99DC1730808502C000028B99D79982802CB74234B8C6000860CC45FFFB19A440000141DC8CE718E465643E489)) (n 0x43AB1D524 (b 5 0x4341B3A9CA04200000008F9667463E60A91824158CC75308000018400000C2FD000508800002974F91E6A3E31870C7692F062C50263305004F6E246671AD886000857C400613FFE93172391F22165E3702D100000007460B33EE40C5FFFF9C425A5644A489) (n 0x492B22530 (b 5 0x10682440C4220325E30FC301208F0A83BEC3203188E5105443C2308F89823B0322110EF10C2506AD6630009230FD399B0A0984812C0F20BF7107FFEF04908A5644AF09) (n 0x5139A2518 (b 4 0x50480F18D84889F946B2E3B633E16113F1C9A118108483A14099884C4925644A649) (n 0x5644AD178 (b 3 0x1000E80907CC3000A062C4FB032793D026A040048A287C4A349) (n 0x87C4A4987 (b 1 0x10F8946A449) z))))))

def d_4_4_0 : Dead 20 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0x294A5294BF31BE6F83E0, t_4_4_0)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 20 G 4 4 p.2 := (dcons d_4_4_0 dnil)

noncomputable def a_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_4_3), (2, T_4_3), (3, T_4_4)]

noncomputable def b_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_3), (3, T_4_4)]

theorem u_5_3 (t : BinaryTree ℕ) (h1 : chunk 20 3 60 4 1 PR3 [0, 1] SN3 PX PY a_5_3 t = true)
    (h2 : chunk 20 3 60 4 0 PN3 [2] SN3 PX PY b_5_3 t = true) : Dead 20 G 5 3 t :=
  dead_of (n := 1) (k := 4) (PN := PN3) (S' := 60) (Ln := b_5_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_4_3 (qcons D_4_3 (qcons D_4_4 qnil)))) (qcons D_4_3 (qcons D_4_4 qnil))

noncomputable def t_5_3_0 : BinaryTree ℕ := (b 1 0x492B2247)

def d_5_3_0 : Dead 20 G 5 3 t_5_3_0 := u_5_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_3 : List (ℕ × BinaryTree ℕ) := [(0xFC3F10BE2294BF, t_5_3_0)]

theorem D_5_3 : ∀ p ∈ T_5_3, Dead 20 G 5 3 p.2 := (dcons d_5_3_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 20 4 161 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 20 4 161 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 20 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 161) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0x11389D58B (n 0x1121D4522 (b 5 0x3FFB916FFF80B2E233C35E3484600888751126B66D220000148D264CC2F37E6611A7A29A4DC14D03F20D89B6CF368146520D9FFF99C58548C18C166136C27B83F95F0E8827FFD269B39DD30C00039A05E8929EE41E518D8B1D1424C911383468) (b 5 0x58497D48CC304121322CF69103E149ED21DB099450F7B4CD93E25D00F214110998410F9CC4F8454677EC3736E40C429C230A40A31DFE93C7ECCAC8A044000213FE904DB88D42A08F08ADBFC0C2243BAA449)) (n 0x2A1D558EC (b 5 0x8442B4835B10C00105D6734D0EE4420009C309B61040EC04C2DB66A668DC7C8532C0BC1E321F0E88FCF078C77C3A224423D11A06C4FFFE80077FFFFE538D89E4E46ACFFD0000076E73397A40EA8C729C8D564CC6A3EEF2E8BA8002C9FFF69881C84CC227143EF09) (n 0x2A1D68B5A (b 5 0x11F59180067C004BF71B04C3611910909C28BB043311847C4C1D5018958138006C00313E1B30902C120940A438120C0482543AAB1E29) (b 5 0x1B09EF7C8662308F89822F4EA06228B27F41B129C4000000110000000762AA37B3B6001231D000CD694006660023000CF800980032001D2E8C48008800327E6003203A0018C280004A6800002BFFEC17000A0A543DAB1D49))))

def d_5_4_0 : Dead 20 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_4_1 : BinaryTree ℕ := (n 0x3ABAAB589 (n 0x3AA4958F0 (b 5 0x7C1C814D84F7BE43311847C420000C62E66917242FDBEF1913C04CCD8401E627CA5532A04904BBE00C2204453FFE7293F3DE0CA0E1F37F1D0306FD98E820000000440000001D65C15C8F78680061FFFC73581F4F9AE8C6BA227E00031847F465A513E6249) (b 5 0x35FF108228CA48C5F99335A5001882CBFC420AFF0C82481E419EF2106FE0621509047842127A04633004104FFE38C61D0A04B00078C6C27BDF21988C275492B21E9)) (n 0x703AB17B5 (b 5 0xB018751CA600000A380000640000291FFF8985D17F8C41BA00227E000002180067F40054C000F340740000213FB083A25D10F141100064F1A6A6CCA320FEB99CD2140248D0F8C066F97839743FFFA001DFFEF000E9FD84687CA233CB99B91CFC1D78010757558EF09) (b 2 0xBC33FFE924B84E087DE30E9)))

def d_5_4_1 : Dead 20 G 5 4 t_5_4_1 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0x7C1F0843F21084EF41D, t_5_4_0), (0x294A537CC6F8000F83E0, t_5_4_1)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 20 G 5 4 p.2 := (dcons d_5_4_0 (dcons d_5_4_1 dnil))

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 20 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 20 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 20 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0x911249810F (n 0x9111BEA398 (b 5 0x1058CF7D484180884427FE340019FC00148FFFD4C8F1C6514113AB84985C7000DA8004C001A000C50008317DC6635D4D2CB5992DBC7222BC21E29EF110D7A088ED64E80888A2D830FDBBB1D942848800AE2237B0330A) (b 5 0x1844DAC821E86002FF0010400086000491113B79244426DE4800942BFFB6164442F873462800209EA90F10ACA5000413D623E20517FFFD4A3DBC166121F428864220000466D6002A000CFD4722237D4746A)) (n 0x9149BD81A3 (b 5 0x106228B60C3EEEBA50880000003E3B4D001C502201CF068FDC6F80020C090004CA93DA412BDE833FD00168006800360260B30FA8E02C623BEA580B1BFA8C702C9D5C00540C831327089D2DD8D687245011863059BF5FF4B2224930224A) (b 5 0x18884442170950590C23FA32E032140011611000DFFFFA530FFFFE949FFE68C800005B1109FFDA98C27FFFA564506631BE9C37BA1027E16C51A8DFAF378C464B34498A000826D84100094329E1BB985B7800D22937D4730A)))

def d_5_5_0 : Dead 20 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x9472B1B0F0 (n 0x937B0335B1 (b 5 0x5050227C5E525EA234DF194B6C074C38252E6276B4F89418866334A1394CE7AD0268000072C152344D0018400000C88000062DB70FB54121B115F1604C74FE46805AC309FFF399B44DAEDE5F08AA01946F50ACD8F8D258759D33120B90432545644A48A) (b 5 0x7000C98E568C81127F32E30D907C2CE8AD0F800006500000313FFE39B838D2841FD783EB413FFE8D6207D2080010CDE3AA610E2B2A778EA9B48548E1283BF9313C3F80B205FFB06E91214096DDFFFE2102339F9287A6ED68320447CC926F6066B7CA)) (n 0x94743EB578 (b 5 0x3FFE514D84BF6AD4690C851113A75B0CF0564540022E38F8224260A0558441B09049EA882CCC430DC28D004322208E88400C8244A41A518B0880528E563621EA) (b 5 0x2D88421CFFD4930C238845A7040FE3BDC8C828A05C1E9666E491F0B4CC66488C80BEBBD28B59DD0A2B94210E7FFB09219017D77A5180000000028E515FCE045530001C1E812E6F09C34A047A44838F3F4E9856889EF210560A800D08943C64FC7B5C644073FD15A1800694CC430911290800729256361D4A)))

def d_5_5_1 : Dead 20 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x2229B01B0EA (n 0x221E1BD5978 (b 5 0x3DDDD051E0000000FFFFBF14780000003980BE1C020DFA000010CE4D3EA739421231376FC99E320C4C9C230DA0A37FFFE94C3FFED8591113FFCD1900000A6F87C0616DE00308A00177D47612C78F632E14F11880D74C24D547AD2300058A90752084398FC5A78134838543AA8A24B) (b 5 0x73CA001BB1B482CF74524B4DFD73430BFFA15E8E2F40058845AF63BBDD28C9F244403C480018BCD7018445DC29603235D2A899684093E21415045C5E945D1CF28006C6E923639CB99E2D1B074E30000000810845A7046F765951E6336980E44403AA8A30B)) (n 0x222A1D5456C (b 5 0xA886C421241184422130904829E23231C30A5E870C257A1C30879C084003600192585145E800A26E09468903C288000019FFDBCB222C3A70293AC7F9981F6FB0E44536C3AB6EB) (b 5 0xDE8DC6F08241642001D40B56070C2D6F1B488A042000477A1C30A8006ADE3691140A0006400317A1C308DE867DE3609054221208844244543AA8B2EB)))

def d_5_5_2 : Dead 20 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0x222A36347C2 (n 0x222A2594512 (b 5 0x522690A000826DE46911408CFFE68D7FFC058613FFFE1502E3F665A44D21400104DBC8D222816000014400000CCF2F4580019FA8E82C707239C71971C913FE888120A864244543AC4AA2B) (b 5 0x150A1180070003281E0030888091B05C64DEBC46BA29227A2EB9AE8A4838E7986AD00B28FA8EC22162819000DF306B46844FF8210582415088589549EDE31A0B24308C14DBCC44544B28B46B)) (n 0x222D1D55912 (b 5 0xF884D309415E1104A0461608BC1B898FFD484079286FC7FF773C3099CC9668F00000007384A0030AA48331C5DBF14C88C64455223F403001E1848ACCAF4753C7F53702C1A1A217778C40033A6521F86C498600000C44546D62F46B) (b 5 0x2CB8FF81EF016A8C93DA41BFFFA31FA001582F822DED22FF9099840008EF174066001B5EB91A04211D11845D46D421E120180198EFF49FFEDE591120000018C2463F6066001B72810C0008445A3AB021EB)))

def d_5_5_3 : Dead 20 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_4 : BinaryTree ℕ := (n 0x2237B0347B7 (n 0x2235A8A1F78 (b 5 0x3010FE20003CE93DA44FB613313FFF8996369E0CE786EE6157F5C7640FA70081CDFFD84DE223A1E20BE2C818C2478800627FD21847C4F1827BC7500000311E1BD1A1844EF448614000A001FFFFFDE8F0C2FFFFF7A3C3085FFFFDE90445B3AA8B30B) (b 5 0xAF6908361608F78C487C961DF51980590F8009BC0043BF52584E01800C2D1FDA642332130012280083CBE43A11B400109E5178C27FF4463FFE72940FFC9900008E5BC006E20021FFA91B493F84E446E6066384B)) (n 0x223AA394512 (b 5 0x1FFA91500000B0C222160003144FFFA4C2786D2664ACC203FC700019A00064D20EA47FFFFA53AD885E5D8DC90AD55F6C711109C75101D2E0064D0240053783C13110F918F7778D21FFFF02B8638888A00049200219001291F58A446F6068F84B) (b 5 0x30502214088442213FF1D000D80066B7165907521FFD2956C4D0AA459A3922200107F1C90C22217EF0CBDE890C222113AC12184442134D2308A0244754728A74B)))

def d_5_5_4 : Dead 20 G 5 5 t_5_5_4 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_5 : BinaryTree ℕ := (n 0x223AA8A2582 (n 0x223AA49D561 (b 5 0x284F84A81A4162521000FD486A623311847C4C1A0019000D000667C3808864241521084C2C1208E0B026160D8442447549289FAB) (b 5 0x857686E1508D0977C640434001990F10437FC320A7084608840033A0022FA0C42C1631A6800377079053327CD028005400002942A914D0E48CC00460019F0012FE864475493AACAB)) (n 0x223AAB22578 (b 5 0x20703C6580045ED1A0603C6820310A7094E0483800006A580029000E00077EA3B09FA0E8278044200197001060C0823C243FE19053FE0821509048244755144B0AB) (b 5 0x5058CA00088C40433E0210079342BB23B0E850237DE48615CD0C5780820184063EB1E035000D8006340047F41D05B0889800340019C00105FB082120906C244755644AF8B)))

def d_5_5_5 : Dead 20 G 5 5 t_5_5_5 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_6 : BinaryTree ℕ := (n 0x2241AB18F78 (n 0x223F2394512 (b 5 0x58497D4820F19856860019C6D471A00000BF2EC6E4710689C8E466518A91C4D1503CE41A0F1DFAF89683C6240047BEE0030BFB08184FC089117E265EEDC53207436130C8780877EA3B0A000C680084475605F330B) (b 5 0xB81C95D0F000CF164000760018E001102F998C5021000000046FF42B91F00000A3193400760019396EA19E0B0880034FE92184424120D8502BD4330A07C261B4CC630FFFFE94C2447E4928A1EB)) (n 0x22492898112 (b 5 0x180A00187368B5BD03F80000720000033000001AC24BEA4CC2B22786EA98980099856426DDB630888A8388C0038001980592E79C84C2408C08AFDC82FDC41B1204DE6187EF950011985642FFF33C740B81C95D0F000C448442A8AF0B) (b 5 0x2B08D828425D10E001040008230E41C1300AE7862110930BC3411B11868233231FD722988545C11011847C4C11D81910860188449251331D4B)))

def d_5_5_6 : Dead 20 G 5 5 t_5_5_6 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_7 : BinaryTree ℕ := (n 0x225140E2591 (n 0x22493AA255F (b 5 0x1402D51927B4838005863D131DAD51927B489F60266500922E8888A084D028C6180C213FA1048308A852415F720A0010EF1C9A1C0E04424120D8503212A10A8B8244925144A44B) (b 5 0x803001AEF800A4883DC6174A1B32000EB01C83000A06BFFA02986EA9453C8ACCC0033FA00298AF016B844840033A0023000D287C858B9C5AE1321E001151C7BCD5A8005C031235E79181DE4F9D13E29E0320F1F60CBA2800024C44927557EDEB)) (n 0x225644A4578 (b 5 0x1C5D00190D1800C2FFC006120921E54FB9980067F4005400002B000CFE800A60A00067F4002A6B566F0205FEFD4C2B87034720A078E8006F8004A0019000ED7000BBE2340F1DE38CEC5378A4E4A1A708BF0E84C44A281CC2F0B) (b 5 0x27F41307A07F4BEF1D070520872849ED20AD951E4A0444320A47278A0027000F80072747DA614761330800001927B4876C0851C000F324F690AF7A0B618C0D2360011027BF8427C2133159BF0187D9020810FEC000008940021000C800644AC8948EF0B)))

def d_5_5_7 : Dead 20 G 5 5 t_5_5_7 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_8 : BinaryTree ℕ := (n 0x292A19D450F (n 0x226CC3E4578 (b 5 0x2BDE3E89E42C1D08AF69206850A879FC661C16617F69AE09850C2800006AC2B20B0012FA000A6E5FAA644000030A89FF46C1F00420BFB105BA768CBFA330BA1611400098003272FE83690C109800844D87043F16B) (b 5 0x7FFCBB7B925A24238C5F2EC6E48D8DC2E8E42D00104D4890C21A0D4ACB9A5161A001B00000A2F8FA0008182600313EF00187800940033ED1A07C3800365618938F8DB5A543B0985103829E0F2499DE0985042A28031DE0010BFFCEF51044DA7562F6EB)) (n 0x2937BC2B578 (b 5 0x68488748A03BFC66C2223000110FB484120F85E22220C4F5E72F0830CCC68843E209F09C8FB094C8E96CBB6850AE00331F612984F6C82F86EE628A821785BBBEA1845B910006308F885DDE58CA4D4435AE21808884525437AB1E0B) (b 5 0x80000000028421CFFF6123DEF182850A1000000000508439FFA9261843DEF17D850A10874000048F7BC600002840000000014210E7FFB09200000140050F1791B7CD2BFFFFFD0013E1DDDF4009C200227EE02F8A28570000110000001687D8000439FFFFD002180067C004BEC1A86C24F6BEA640C69D309FD13FB018A5275472B1D4B)))

def d_5_5_8 : Dead 20 G 5 5 t_5_5_8 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_9 : BinaryTree ℕ := (n 0x5437AB1E11D (n 0x54319D58198 (b 5 0x13BD12184700000508E72354439482171A200150CD42A4685C00339FFFE98C22FFFFA6702FE8135D50848C7C9C8AFCD15480045000000C5457E800000024442372404947FFFFFD800A1EF78C14285080000000028421CFFD4930C2100017EB9A55888B1E86CC3E4DBE9E4AAA8F436C0417F4000023C9C8D553D2726F56406F0B) (b 5 0x3D7BC14D00000C7FFCE51888A137FFEF148849FFFBC62213A369BC1E9000904F77867604197C4001CA1400000C4FFF8E6E0E34A13705000DDF63F2E780044053B08B722000C611F10BBBCB1A206086022213BA09EF1D400000CA8633F28A24B)) (n 0x5437D0AB578 (b 5 0x43F7001B800678E33910D0F11F2E788C4FFF8E66452C1334EA295AFE887221000227E3907850140F844000838004100023E38C6C4C160B8502C1108888684A86F563C29AB) (b 5 0x20000144D4890C217EC2837C1C814D848C74435A521988C23E26089A813FB220A44230000634000015E0E40A8CE04355222988CC4611F130700067E7B058002828F9DBBB9220000000EA870563C2F0B)))

def d_5_5_9 : Dead 20 G 5 5 t_5_5_9 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_10 : BinaryTree ℕ := (n 0x543AAB1D531 (n 0x543AAB18EEA (b 5 0x430848A0982B4A55B16000014FFD48B0C2A115D2890910F907417C1D21FF1913FD8881608D89004F4A3501D24309CDB084110C85805411E1313AE9443000AA8755044B6AB) (b 5 0x58442E150984C3411515F08C8A0640032001FA90D4C42A2E08808C23E2608A90DD84202308F888018834A33311847C4A8755631DE0B)) (n 0x543AAB21F91 (b 5 0x2B0B42411015CD0D99873DC31217BD0E18573435C718C89C2D82108908C22C2B8C1A84428160F048281F0A0502A875563AA64B) (b 5 0x504C808874404C001A000CB0CC979A317C32207438150905422120906C2811910D0AC30120E04834130AB20C644A8755643F30B)))

def d_5_5_10 : Dead 20 G 5 5 t_5_5_10 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_11 : BinaryTree ℕ := (n 0x54563622578 (n 0x543F2895912 (b 5 0x3CB99B91C800110011000000071532AFC3409A39001E8F478000057C000030C000A99823406452002120010D8480A00063FFCA29B087FFEB0C50003C64810D51AE986C470044D3E321C8A59A88900050665D3528C0E9080008A875565F330B) (b 5 0x18060C99FD000B81812563F45D36000FBDBB668E7C076B86817452003E051E958386317DFA47BA2923FFFFFFBA18006941245D10F141080064003278D3531C8B31A883FAE673481028060042BEC1F00205FFEF0010A01245D113D7AE98E44A87E5144AF8B)) (n 0x545650AE778 (b 5 0x4000D680087400420019000C80076CC00595B621D88C0903CC96780061C71C1C8C40148B3F644FC721008644BCE3127F20B9ED19A18008480043BFFF73283310EBE68ABE233FA0F2A80491744A8AC6CBAA24B) (b 5 0x1000106AC66C21F130776C63850006A23512A0D0C43028A412FFE2104A18732F048811FE5141925409FD9545587C000043BA09F09DCFB094C2FFFF461F9F0B7778518000000002AFD51BE801224064007BE1B6DC34081207994780C87D0A8CE87DE30EB)))

def d_5_5_11 : Dead 20 G 5 5 t_5_5_11 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_12 : BinaryTree ℕ := (n 0x5A3F28A2578 (n 0x5A37BC2B578 (b 5 0x200EC9987FD260C88167E66010D51D49844864AE19082223DCBF191A9C8D3AA056C22230001199867AC24171484544815310845442C2B3F1B588A84262102822000F8006B46F56365D4B) (b 5 0x3C400001DDFE800C7F100C0084FFA0033000CF800978E32010A8960424230911290800640004200193B49A98744BC6340964F90C332EE4861185000094C26A44FECAE289A910FFB2B8CB4753F2B1D4B)) (n 0x6437AB1E1B1 (b 5 0x106104F110266FCF87833F49509A1F274CA0000062F47776341000000007A9ABF94E7001428000061B89F21BE48AFF41E212708008300CCC68C499F33209900000C9D9F5F2E8405C72CF88A80C901C7AB2E877FA0032FE0C7E2000110A00000627FFC730C88800000810B48A5143EF0B) (b 5 0x803110007C003240027000C70A000D6CBB051219243F3908843D8D46F0811030003B000110F048C11E140502D1112E61F97777842FFFDE0021100088F5D5F868181274B621FF6285A3E470E5328000065027B60042FD820634729400000CC8753F2B1D4B)))

def d_5_5_12 : Dead 20 G 5 5 t_5_5_12 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_13 : BinaryTree ℕ := (n 0x6F5640E2578 (n 0x6F56361E187 (b 5 0x360010F80097F2370A0000145ED800D87C1E53843C1F140A4974E4A106863A84414720AFFFFF18829D4225300521DE0339BDC9604DD426426EF33FE408888089DE502FC4E37FFEC64FF40A3784E02F9CC9EF08D4E84F697232200131986DE92563AA24B) (b 5 0x7511109BBF1CC800340018B8A422C1447D618988544411E0F26000D2800863E2420018C079047C482FEC41913000F7C462DC79A6703322A00109800820881E6100BF134000014700000CDEAC6CBAB0EB)) (n 0x6F7840EB578 (b 5 0x28120707A0C05CAF9D07FD2381488816E3CD42D1990D51D271510003D0A21902187808864EE1120F00A3F76E9144F874B1EC5C80E88D3A0A369D4FEB1C985C9B03BD26281106FFFF58C50220E0079302FC4A5E67DA66C2221D00110006DEAC81C8EF0B) (b 5 0x1847C480000C6FBF83353FEC001E9D7C1C80011EF87C066620233001180067C004BE91984424120D8502B0F91C6100000308000019E1CCDC8EC0033E0025F68DA1F284CB8C9BCCE72A281104A83C8DEF0AD58EF0B)))

def d_5_5_13 : Dead 20 G 5 5 t_5_5_13 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_14 : BinaryTree ℕ := (n 0x75492B1C8EA (n 0x75492895922 (b 5 0x1847C4C1783352884865985FB000C3F4E66E4860019F0012F1C63C280A058C4242221080310480084003220027000C993CD4C3022205274F190C874823C64BB10861D848EA8E512B330B) (b 5 0x2000C400084003220027000C70A000D44E6A51811102920F8C8CC0046001960E914C446221108A611036E210D9D0D02C15B10C8874456280F1B9A9114C4EA92512B28AB)) (n 0x75493AAB578 (b 5 0x1D8883EE031466620233001180067C004BC019850232250905422120906C28110148468442220D058261E0C0642EA92563A9E0B) (b 5 0x3000D1127F8C41400002A1FFFF18830C227FF893266751E1A07707800E80031D15FFF19502B1D454660019DA6E91B793494D83666501E1D32000FA83C8416001A50F909FFFFF7D02227FFFFF13F853C1C570D0EA927557F6AB)))

def d_5_5_14 : Dead 20 G 5 5 t_5_5_14 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_15 : BinaryTree ℕ := (n 0x8E5143F0FB1 (n 0x755644AF1B1 (b 5 0x107003C967F86540940883841E437E60032000C80008C003201C0031188E1990250220F5079100062DD38E6A0019008578085421E0F25000E8006FBDE4208C0792FBC6EAAC7544B12B) (b 5 0x40C678102127B484142440019FBF395FB1AAC6D3483D17DFDBE5BD8A121425D00113D7CCF0D05C2BFFD22970A0634703D1D1CE5C7E299FFFFFD643E00131B484C89EEE5BE2864CC0F3101E0018FD7B4B4220242687FFFC2004141E00193B7A8FB80145B7CF65C00A1512BD5C34970A7FCFFF490EAAC895E36AB)) (n 0xA27339E1F78 (b 5 0x80003199F62C48509740043C5000340000153C6B8F0D05C2A011D235D0010C9188BA2441D5D35E0ACEBE04C9FD841D12E8888A087E1CE582C6A9FFFFFC541D8B303C8F667DA6A131E100118006B07C006800002DDB0D34CA383511CA2C5E8F6AB) (b 5 0x13FFFFE920B846E27CB70BA0B1047FD30C0493A0602AC4FADDB3C8F570CDE678E828110460FFF58E50220E0079300800A5E90006C20023000DFE800AC0032FBBEE004605F8944624CF801390004C8000000437B7E20007A8B8BE6CB7C55017C3AC7EA2A22A03001A5EAFE83D144E687C4AF0B)))

def d_5_5_15 : Dead 20 G 5 5 t_5_5_15 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0x1F07C0010BE2294A5F0000, t_5_5_0), (0x3600843F0FC3F10842DEF7B, t_5_5_1), (0x3E007C000843F294BF30842, t_5_5_2), (0x3E007C200843F10842294BF, t_5_5_3), (0x3E00843F0FC3F1084221484, t_5_5_4), (0x3E00843F17C42F8000F94A5, t_5_5_5), (0x3E00FC3F10842294BF2FCBF, t_5_5_6), (0x3E018C6318C7F318C6F83E0, t_5_5_7), (0x10040843F0FC3F10BE221084, t_5_5_8), (0x7C000843F103E210BE221084, t_5_5_9), (0x7C000843F10BE2F8000F94BF, t_5_5_10), (0x7C1F0842110BE218C632109F, t_5_5_11), (0x84210FC3F10BE2210842109F, t_5_5_12), (0x843F0FC211084210BE2294BF, t_5_5_13), (0x843F10BE221084294BFF83E0, t_5_5_14), (0x294A52FCA5318C6F8000F83E0, t_5_5_15)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 20 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 (dcons d_5_5_4 (dcons d_5_5_5 (dcons d_5_5_6 (dcons d_5_5_7 (dcons d_5_5_8 (dcons d_5_5_9 (dcons d_5_5_10 (dcons d_5_5_11 (dcons d_5_5_12 (dcons d_5_5_13 (dcons d_5_5_14 (dcons d_5_5_15 dnil))))))))))))))))

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_3), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 20 4 80 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 20 4 80 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 20 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 80) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_5_3 (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x3AAB1D589 (b 5 0x1362F79906DAB8C20000062F1B836340D62F79944B844C4DA3DA6A8B5B6B0409A9105EDAB8DAA4328A8209AB10BC2DC0AD1B8002A6361231D10D6948662308F884D58831B2DE4449BC3400324F6907FD000C23138F27C80FEC034739CF599B5F8892A3634C8) z)

def d_6_4_0 : Dead 20 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0x843F10BE221084F83FF, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 20 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 20 5 100 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 20 5 100 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 20 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 100) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0x9111BD81A3 (b 5 0x3E085E1885694EC66E132543690D5E4CB54DA422E78033700104C42ED78A626002170978349800336919859C481142924A369080066AB70518D22A30F96CF1B9B98F6EBD3E8F91263FFFE800005100000000028400000000142543AAB1D4A) (n 0x91128A332F (b 5 0x10538461B4146400002DFFFE94C3E4B605301685784C9FDA3131180010A000826D846716847442000066F6FED2C80010E04FFEE45400002BFFF0165C45F86D2616DE003710010C800922237B1F30A) (b 5 0x25F20018900083C004A0019F68D0381E36561C9CECB98A1D84CC93DA417B613324F691AF7A0B6125F52330C10484C867DA42090497F084120D84F7C484F842661049E731376FC9854AB8B22260329D4A)))

def d_6_5_0 : Dead 20 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x92A1BD58F1 (b 5 0x8442215A41AD88600087C400523FFDB309B610C9A04ADC264A86D21ABC996A9B482DB6625E8F47C89310363D0920FE4C26D10F8744506C7A3E43FFFFF29C6C42F270B5686D7F138946E13001927B4825120F877BC377335B13B19B84C92292A3621EA) (n 0x92A1BE9598 (b 5 0x210A90A7AC86C23DCA25FB8D8261B08C88484E12377260450089CA633610F8983AA0312B027000D800627C36612058254290E048325437AB1F6A) (b 5 0x1988A858063140021F68C4C44F23A46142E20AFE90C23FA326032283A0018A04E5CC8000057EC8E2C000015FFF6CA283C413EC0735C1C814D848C744D521942990CC4611F10800031900000B254382B1D4A)))

def d_6_5_1 : Dead 20 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0x92A3631798 (b 5 0x5058DB880833CE419DC278782E16D112B79102322708A88B168826227D397324F690700060CC826B499C3360010B84422208E09904000823384611186E6C7254563AAE8A) (n 0x92D1BD8198 (b 5 0x1B087C4C110000000408000000220000000EA65BEE474BE40031200107800940033C71D8782E16D15D60D606924D61209DB4D799B00085432436113FFD618600000CDDBA4530EFE8F832546C64730A) (b 5 0x13D02399068083CD0413FF913685027FFCE554A721414001BE0E40A6C27BDF21B087C420000C61352219E200189DAD88810A1998D1C82800000042BF89B91F709800D60940A664113F1001AD26894C2F0720636111C6108AB8925A37B1DD4A)))

def d_6_5_2 : Dead 20 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_3 : BinaryTree ℕ := (n 0x93AAB1D589 (b 5 0x343E4E98400000C5D1D22E4811EF2105AFF8841146522390C51900068A741E6208D51E49A428114111029043000A200044F680F3105AFF8841240F20CF790837F0310A848326F563AB0EA) (n 0x96C43EF187 (b 5 0x206FE93E0E5040000069FE00000410000018ECDFBCC41C7FE21053F100001098001E6A098000042800001927B4830264110129100064F226A640E351107FFCE65D093DA457D8001347D7DB001D400000C93DA427F2133284547189EBD95C91278513E6F0A) (b 5 0x3BDD2951D216B58C7800006793A50A3CB8BF9FFDA4F2E26D96FF8946E13001927B4825120F877BC377335E844997A9DEF6EC1520EA42FFFFFFFA552D8900005FB00145FFFD00000A4000000000508000C00002BFFFA0000124000000000AA254A67354A04A04411B84BFFD24A04A052D887DE312A)))

def d_6_5_3 : Dead 20 G 6 5 t_6_5_3 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_4 : BinaryTree ℕ := (n 0x222A1D530EA (b 5 0x4DB890800270D728005A86D213ABC0184C4E60D84A764000030BE20018EFE88D7280C677C6C003BA5B7BD9ED24214C3FFFFEE4817C4003364B6B19E4E94A8E5FFEE0AC8900021C09F9DBF20F20004381240BFFB920B19B58C8000053C000033BDCC951D116B58C443B321D544B) (n 0x222A1D55912 (b 5 0xF8A81864003400199F0D824110C855048160904830110E05438190E0482C140A844221109FF8E800644543AA6DD4B) (b 5 0x18700094A2D0AA46343922300106843FCC46001980B427B864BFA1A05C3211910A0A0247F441311112935486A623311847C4300C4A001AA90D4C444543AAB28AB)))

def d_6_5_4 : Dead 20 G 6 5 t_6_5_4 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_5 : BinaryTree ℕ := (n 0x222A36245C2 (b 5 0x20497148222261204F7D884F843261049E7314001119400000C4DEBAE65429223001080008C003809EFC1300064003A5D18ABD12184442306DE137FFFE94C26FFF2E6400002A00471600000A445440289D4B) (n 0x222D1D544F0 (b 5 0xBB1C59881D49FF432F5824488A07C826AC45810F88444442FE80006388000000205FE800CFD00C007596AF723AE00124DE824C53C84501C21412FB9927B482F6C26649ED2358F996FD476125F52330C10484C844546C4F2F0B) (b 5 0x3E47FB98DDC064C8CEA4E0019400104D488A623311847C4C11800000040800000020600000010E96C6EE7611186E806BA2222820FD0D41AF84CC6DF6063D13E1C104D488A622310808C2445A3AA8A1EB)))

def d_6_5_5 : Dead 20 G 6 5 t_6_5_5 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_6 : BinaryTree ℕ := (n 0x2232A8A2578 (b 5 0x3088C374035D11114107E86A0D7C26636FB031E89F0E0826A445311188404611F13045D8E2CC40EA4FFA197AC12244503E4135622C087C422222132D92BC1D27B4844636C3AB16B) (n 0x2237A89F978 (b 5 0x2000DFA868130A84C24130884422224E10D08C8006FF80051400003577EF1444088A7FFCE5460A729DFD13E1018A800043BD821109CF0D60CE95F8407A40021BFFE10023E200000E44656043EF0B) (b 5 0x20450003CC80000545FE02BD01014B2750B4180018EF7910261A0B4111080063DA340F8440008C003E0018CF69103E18001E2A8F660681F088001058008446F513FEF0B)))

def d_6_5_6 : Dead 20 G 6 5 t_6_5_6 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_7 : BinaryTree ℕ := (n 0x2237B624778 (b 5 0x21F6910250001E61AEFE0369101127B48354792680C8786477EA3B0C000C77D48CC304121321E001077B4881C0F18E001087A888123126E793EC880A67E8006AEFDE2B6111180008446F5644AF0B) (n 0x2237D46F198 (b 5 0x3E000019100000D8380053C0020A0011EE2000D00033ED1A0683C6400045C0023BD0014405000CFDA3121321500104FB4840FC2666E3E02B31011B000893DA440F8500000A27E80066EFDE2B6111090008446F6C4C2F0B) (b 5 0x5B7C594F44F87041352229888C4202308F8983EDF1653D10A1C1040008600042800209A9114C44621011847C420000C667E8572389075001DFFD2800F6C004FFFF4003C0000001D42BBF78E446FAFDE334B)))

def d_6_5_7 : Dead 20 G 6 5 t_6_5_7 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_8 : BinaryTree ℕ := (n 0x223AA89E189 (b 5 0x586010640031E91884824110905426120884422110887C22110A7086846A3C047AC20289FFF7984457FFD8510120624238A44754B289D4B) (n 0x223AA8A8B87 (b 5 0x3020F0006800340018800108006300041EC1884824180F1D2B0F65862120906C2815EC18848241B0E020C600088003140020F60C424475513C316B) (b 5 0x33101198008C0033E0025F60C424120D84500010C800005800002B58F0167D07811F51D850006800315FE2105FB06C12088642C84441EC18848244755151712B)))

def d_6_5_8 : Dead 20 G 6 5 t_6_5_8 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_9 : BinaryTree ℕ := (n 0x223AC8A8B78 (b 5 0x600001580008340047B860030BFA001A00067D83109048361A041A20010A00087D83109048381E36561A409D51927B48500026637B60031F0012FB4641D0BD88BFFE24C44755A3AAF0B) (n 0x224728A7978 (b 5 0x1D00116D8761609309027BF84BFD18F89024180C3F7E4B2E840004A0043FFFA001E0003000EFFFE80077FFBC003B000D27B08214090A1308000019CDC95C8E93DA477B013321F6904000304D02FFFE8008150AEFE043419101A300000C44759157EF0B) (b 5 0x120010680084400443ED2204C0303CCFE8005689FC200424F6905FFEC04D09FD841D12E8888A083C95E6E48600020D00124E17B4C514026649ED20FDB099927B48BF6C26649ED227DB099927B484D7BD06B092FA9198608448E5151716B)))

def d_6_5_9 : Dead 20 G 6 5 t_6_5_9 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_10 : BinaryTree ℕ := (n 0x22513AADF8B (b 5 0x106C281BED1A0E0CEFDC83C004140021DF69103E134600288600018FE800BF8C0054000224F6906B8FCCCCC4042A0021000C600084003200023000CF80097DA340F84B8F78A44A26C5E334B) (n 0x225144AE778 (b 5 0x2A001180067C0042001DB3001700069C0043E0021811001A00000A380000660019FD00148CF000C3DA340C078C4014873F641C0022000C50008400339F127857C466701E514040031000C7B0644A2755BF18B) (b 5 0x4A00138006704C00644000030B9BF698606095FD04280013324F6907ED84CC93DA438001330FBF770021FFA0000118400460018BA0001AE80086ED7C0008DC2600324F690564B8FC502000046A8122035FC0015F00000D0C00420019C00015F800844A2914C2F0B)))

def d_6_5_10 : Dead 20 G 6 5 t_6_5_10 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_11 : BinaryTree ℕ := (n 0x226CBAAF191 (b 5 0x3D0011C7FC800F80034B55B630888A05A1C20425000CE01800C865BCE660D098CA0009400041707B63585824A240118D0013D800844004279C13313001127B4837202662600224F692F65B8FCD044C0B9DE330B) (n 0x292D1BD44EA (b 5 0x9FD105FB000DA060F49C83F2FB799B8577BA5B7B924BFFFD0011B169391C81A254A53285088A78E4980032C020030A000019C02F980118003E001C35FAF00204D0A000F800005600020D0010BAFD98011E8000067E0021FD10019E80097BC005509375ED45098F2000844E07543EF0B) (b 5 0x1EFA92C37EA3B0940000197F6000250C82B4902530BB7C59919D49C0032800209D290D843E260A399B7BBA1904484A4B46C0030BB7C598F4448704300021400104D488A6223109887C4525A37A89E0B)))

def d_6_5_11 : Dead 20 G 6 5 t_6_5_11 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_12 : BinaryTree ℕ := (n 0x3137AB1D578 (b 5 0xF7B85C1B928BFFFD0011B1B9111C81F26D3837256C9648472080005FB0015FFFD000009D8E2A71634D871FD49614849F530B4580007A49FFFC4D612EDF15F54585E7D4890E000660000035853FD010D7E23B09362F21857F88DC264B0A2FA9098008526F5143F0EB) (n 0x54319D58EEA (b 5 0x1400104D488A623311847C4C14596FF7246E130019279C960003C66416E3E12984D4882EE07C636111C6108AB886B4A43610F898226A041702FE800B058800243324287E1F3E63C54F060B61E8FFFCF91B848FFFF4000028C000005001468543AA89D4B) (b 5 0x5690DB00083808006A4956288E0C149A4882FEEBE6287CA7339C1C818D848C74435A521988C23E213562391B7EC1C809ED929030000000849ED2663E50984D489FCFD95C7800000038BFFFD1996CE5E0E93DA4D8001C33E47FB98DDC064CA8633ABAABEB)))

def d_6_5_12 : Dead 20 G 6 5 t_6_5_12 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_13 : BinaryTree ℕ := (n 0x543A9F558EA (b 5 0x37790001C5FFED8C7626BC521D8901A03CCD5F6C5222A22297101AED867626AE3ED332EC10EC4C1E3600022DB0CEC47B8A41110F0882C140C078CED4621341384604A86F563AADEB) (n 0x543AA89F301 (b 5 0x2045C4411C1410843674340B046C50116111086443A283A19F0010D5488A622310808C23E27833B28848659BDBDB8A8F9245140000308000019000000CA8753F2B1D4B) (b 5 0x187830190E030C48008400320019000C88009C003240020E02001A89CD4A3023091011057F88416DE321C89171C92221F6F21C8971C67222BE4229888C4A875513E644B)))

def d_6_5_13 : Dead 20 G 6 5 t_6_5_13 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_14 : BinaryTree ℕ := (n 0x543ABA9F35F (b 5 0x1063076A8C37E8006BC319C8A0C48C1E44E9D52333101198008C0033E0025DB0F428119128482A110904836190A04404A1151108882A875563AA44B) (n 0x5487C8AF187 (b 5 0x684B856193D9C734120C581882BF89B4269233800361001180062E6F6C63B14078EE8008B6C33B127FF9FE920E45D81A4FD3F72A000017912824C24FFF6BEE928282C0040B6F99E1A0E4540836C0021E18E444A8757548A48B) (b 5 0xB8882E1151205F8421B3B1A06436E2781021FD0D400018C26A4463ECAE309A911600002B902F880063BFA23F400031C5E5000C44004E0019400104D4891221F11FCF85B7BC286BF89B8ED94A90F915E384B)))

def d_6_5_14 : Dead 20 G 6 5 t_6_5_14 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_15 : BinaryTree ℕ := (n 0x5A37B01D5B1 (b 5 0x38454481468E227D6B91AED86222281685EC4222460627000C900083808006A272C2E845C47000420BFF0D97A48C7233E0020E38C80E48B8E33510DF210878C8B46F513C36AB) (n 0x5A4728A1F78 (b 5 0x3D0013E1C000C4DC7C066620223001080008C0033E0025E18D02322708A8902FE27C0F217634CB9205FFF1CC38724500026E38CA1C0E4C3FE8006BC719A89100010C35C7C066620236001126F88B46F603AB74B) (b 5 0x1408825DBE2BAC848EA2A321FFEB18A8437FFAC62A127FFEB18A844D8BDE683E72360010A847BAC42A15EB0E35DB7BB8E5590004EFA400004219C001B08008C0031737C7341C8EE8008B8E3444A3931FA0016F1C6B4A26C3AB62B)))

def d_6_5_15 : Dead 20 G 6 5 t_6_5_15 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_16 : BinaryTree ℕ := (n 0x6F513AB0FB1 (b 5 0x82151440503CDC017E267F4002F7777E91C606000E511523808777F40030F6F73E3A143E460E5176C33B11362F79906DAB8D0F2EEEE4840000BEF41049B17BCC836D5C6100000327FFD7C1B928BFFFD0010BFA0001786A2E117C4000021DFCF48C5C2E66DEF9D64E400105A48127F12C675513AB6AB) (n 0x6F515F335B1 (b 5 0x107F678CA4C364CBFFE930B001301FF0A5C27BFFD231708F8758A803BF862E15F0EB145800854237E9EF321FBF19A000681171105C22BC042A13E90CB85F800420018B71E49902DEA27561F74B) (b 5 0xC89C22BC042A14000E347000DEE5C81678FE7FFC74204A0441EA0F22000F8006400316DFB632000C44450215D82150BD8008440048C0C0030E000019200000C7010000081492A3C946845C4DEA2C3E6334B)))

def d_6_5_16 : Dead 20 G 6 5 t_6_5_16 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_17 : BinaryTree ℕ := (n 0x754E289D578 (b 5 0x13FFE19AF04F81E41FD78372413FFE19AF04F81E47FD78372440000001D7194CB8F0D45C22FFFE1D640B0010E020A8D40000061BE1D6328700EFE20B847FCFFFA482E10BF0EB1858A8910001000835C7BFD24110E93307844DAFFFA462E149ECE919FEC6DEC07561F74B) (n 0x75563A9F378 (b 5 0x110E9330778CC5C28BFFD231708FFFF48C5C2BFFD229709EFFF48C5C217D7D231000D00068003408C89C22BB8440940882FA432E17EFF1082203C1E6E7FFEF3107C1B8F48EEAA0755E36AB) (b 5 0x170860FFF48E5C2BFFD229708B9BF875902C0041007FC317085CFFF48E5C2BE1D628B001222501FF105C27E7FFD2397085F8758C2835ED83BF8B2E149ECE918636F8B0980165C2F3FFD2317087C37FFF49281281107B83C8EAAC75406F0B)))

def d_6_5_17 : Dead 20 G 6 5 t_6_5_17 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_18 : BinaryTree ℕ := (b 2 0xC800001C77D200000017450187DE30EB)

def d_6_5_18 : Dead 20 G 6 5 t_6_5_18 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0x1F003E0318C6D6B5AF8000, t_6_5_0), (0x1F07C0010BE221084F7BC0, t_6_5_1), (0x1F0842110BE221084F03DE, t_6_5_2), (0x3E00108407C000843F10842, t_6_5_3), (0x3E007C00087FF10842294BF, t_6_5_4), (0x3E007FE01084221084F7BC0, t_6_5_5), (0x3E00842110BE22109FF8421, t_6_5_6), (0x3E00843F0FFE11084221084, t_6_5_7), (0x3E00843F10BE2F8000F9084, t_6_5_8), (0x3E01084218C63DEF60F8000, t_6_5_9), (0x3E017C42294A5F7BDEF8000, t_6_5_10), (0x3FF0842110842294A5F801F, t_6_5_11), (0x7C000842110BE221080FFFE0, t_6_5_12), (0x7C000843F10BE221084294BF, t_6_5_13), (0x7C1F08421108422109FFFC00, t_6_5_14), (0x7FE00843F1084221084FFC00, t_6_5_15), (0x842117C4221084F83E0FFC00, t_6_5_16), (0x108422109FF7BDEF8000FFC1F, t_6_5_17), (0x17C4221084F7BDEF8000F83E0, t_6_5_18)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 20 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 (dcons d_6_5_3 (dcons d_6_5_4 (dcons d_6_5_5 (dcons d_6_5_6 (dcons d_6_5_7 (dcons d_6_5_8 (dcons d_6_5_9 (dcons d_6_5_10 (dcons d_6_5_11 (dcons d_6_5_12 (dcons d_6_5_13 (dcons d_6_5_14 (dcons d_6_5_15 (dcons d_6_5_16 (dcons d_6_5_17 (dcons d_6_5_18 dnil)))))))))))))))))))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 20 6 120 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 20 6 120 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 20 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 120) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0xE2237AB1D578 (b 5 0xBD0014737C9C2AE88196C00431FFFFF4A005DB0010F37FFFFFD001863FA0D1391CB10873FF524C308646405F0DE963CDCDCB6C440C1CDF28B03E00618FE80006002DA24238C5F2EC6E48D74FC20041C2500185508A38EB40041352243085DBF14C88C64455220C8C7FFE5002C6D365C2E8081863FA0D1391CB10873FF524C308646405F0DE964122237B0330C) (n 0x12221D9BD5978 (b 5 0xA09F4D74D0E5000417FFD7E042000000020A00000010F08791277BC377346E75D7B102AD8009B2891FC08386C66F6416AAD35A952A84802801110009400814727B60049F94301600289A511C78128000000000A3D2653AC20534000019DFFFA8C5B198A7EC91E7BAE129A2060F47C890027609BB78119B440061FFF261290206090012A33800DC446F603AAF0C) (b 5 0x3DE20018A0008D750006EC6C9523E6D1001A1AE52B8EF25E2A4717A002C36337B1DE4D7428E4028E113B9104FBC841C71140F1150F800C2F325E69B12D1B12D0C70E21810A0A82300000008EC72D7339F93C8DBA0A6927801024443B37B02F0D)))

def d_6_6_0 : Dead 20 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x12222A1BD59A3 (b 5 0x180A5E864003A811AC0CFD46415088482211095885843822814045847223231D000D800641EC43CB0A28E004499FFDB0B222394032D43691C1CCE4CE244453513AA1ED) (n 0x12222A1D54509 (b 5 0x7FFAC94FB2B8A26A448810849E5DCB00033F51D058E0E4738E3E001B81C91101482021FB22540AD60750234D1B088C0426F44A816AC0EA05A9A39110BBD12800624445437ABF30D) (b 5 0x13FFCD1900000AFFFC05C00862984FFDB0B22213FF7A3543001668E48C0034A05212259050949C003D521C308C24EEE45311988C23E2C061BA30C43215E1104A042444543AA8A24D)))

def d_6_6_1 : Dead 20 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x12222A289C12F (b 5 0x5F00C8042EE3681084744611671904C3215E14050221208D8A422426089F111DDC6D421F10F00C804609C006FFFFD2987FFDB0A2444544728B46D) (n 0x12222A301C10F (b 5 0x2764BB9B21D08413DAF23088C374035D11001910006384A41BE3DB3563BB947D4701636251A1ED90D938873AE440B000E023A2D08C88505482BFA4308F00C744244454513E624D) (b 5 0xCF3918258219C7218502C141112D392C26140B04B04602D09EC891823026415B48CC2450242793AA324F69092849FB6B2524A721FFED948B25DCC244454605CF30D)))

def d_6_6_2 : Dead 20 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_3 : BinaryTree ℕ := (n 0x12222C1BD4598 (b 5 0x40000001D6000826A448913FFFFBB9D0F97800E280A4407705623E02F9985E2678CC135E82090982508026649ED20BDB099927B487FFF452A3EB29877F47C1BF51D8497D494163280021A0391822444546C51716D) (n 0x12222D1D54512 (b 5 0xB42BB9A80E48940A41010A301300066A435311B087C4C1140027000F5487122277722988D843E260E000DD1C72120AE08A8461608C089FFF88C24445A32A8A1ED) (b 5 0xF8982FCFB0007280020BEBA91AA044EB04A810C0009AC2040000001030000000861326693A3FFDB99279C8C1181320ABFFE70CC8226ED773641290B190882EE4691100901B000C200000644000030FF612984D48824445A3AA8B30D)))

def d_6_6_3 : Dead 20 G 6 6 t_6_6_3 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_4 : BinaryTree ℕ := (n 0x122237A294598 (b 5 0x19E1AC18800000CDA75840750000031013DB0023FFFFFC4E2F10001E849ED227DB09989FFFC4D993BDE66BBAC253B2093FFE70CC8227D200308001142B800C88000061FC42531400105E0E40D2153B922988D843E26093A9114C424446437AB28AD) (n 0x122237A897B98 (b 5 0x1FFF394B07E4A2324006428AE2FC1C59451D4820004300021400104D488A623311847C4C1C00002942A91778E483F8E4A817AC0EA045EB04A8113AC12A04269A4611180A000A0A24446F46289D4D) (b 5 0x4000C7D47619F51D84FD4721209E0010C00085422453FE21057E46E120985FEC68003200527FD8C87877B83231105384270443A0022FA8E4224446F5130334D)))

def d_6_6_4 : Dead 20 G 6 6 t_6_6_4 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_5 : BinaryTree ℕ := (n 0x122237AB21F8B (b 5 0x6078C600088003140020F68C8241B0C020C80063D43409854261209044221108889384342351E023D61014D2800B6C004BFFF12A29F79696000A24446F5165330D) (n 0x122237B01D579 (b 5 0x1D88E0431A39E01C000C40008440048001BD9101600000B694005B60021029F01BEB080A563C05BF51D8500068003160023F60E4321642220F68D02C1E3C0019E00106000824446F5644AF0D) (b 5 0x68584C746631CD192F01380070403180022EA8EC3A140E078FF80784033E01C100E00063C03D0F86010640031D51E87030130A044224446F603AAF4D)))

def d_6_6_5 : Dead 20 G 6 6 t_6_6_5 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_6 : BinaryTree ℕ := (n 0x122237B61E189 (b 5 0x5FC8DC238001E63FFF12C000014700000C28001E66A3B62884C28150A06C2616098780877EA3B0A000D00062C0047EC1C86434043280020E00105880824446F6051AF0D) (n 0x122237C3EBF87 (b 5 0x90010E1779CC8720326120020BEE001B000640033ED1A07C280036001A000CF807A11316F88D683C8503800649ED22050003CA276C00649EA218502D83DE54001C20891B000824446F6C43F0ED) (b 5 0x1400104D488A623311847C4C1F6F8B28A3A9040008600042800209A9114C4662308F88400018C3E4EDEE4850000033D800001D400000CE9211C6400002A5D18A91D0006283C0062400003181E10184800824446FA2D46F0D)))

def d_6_6_6 : Dead 20 G 6 6 t_6_6_6 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_7 : BinaryTree ℕ := (n 0x12223C289D58B (b 5 0x900129EC780CCC404660023000CF80097C03C0887C29DC7C866620233001180067C004BEC18848241B09360F2190007D41E420AFF0C82943C410A9E810FEB0E4C244475493AABED) (n 0x122247289590F (b 5 0x24F690928488F0FB6E48500000313DB0018700085BB041510BFFD809A18006C96C0007D4A0003400001527B48BF6C26649ED227DB09989C1F54C4C004782B22A00117A8661409E07909E2038010A00000627B600316001077AC8244478513AB1AD) (b 5 0x2E08D83C1B0B8582815816844044F34415ED20C0984461B6C18C886C44A21B10E8888A082A435310B0B422621F10E03104F6C824448E513021ED)))

def d_6_6_7 : Dead 20 G 6 6 t_6_6_7 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_8 : BinaryTree ℕ := (n 0x122249289D58B (b 5 0x20574461222521000C792BC5C90C00041A00249C2F699E8008504C26649ED20FDB099927B485823D12FDAD51927B489F6C26649ED212509099FD1CC34004B092FA9282C6B81A4121320D001067B4824448E5148B16D) (n 0x1222513E65F78 (b 5 0x2F68D0240001E63F9ED2B000C5D2860C3D032181ABF4106800873FE410B008C400048CFFFAA510002B30C000019C2F80A8003B00F2104FFF88414A1E21C0C3F989B5548C26C00580778C2043000D27B08244492513AB18D) (b 5 0x2A00117B468118000F31400001A00000A7094006F7EEE0039EEDE9F021000632050227A0F1D000D1FB490263400196001280067DA330201333000DE9800A340043A0022F38D00064A28000063FA002B000CE9800A2444A27CCF2F0D)))

def d_6_6_8 : Dead 20 G 6 6 t_6_6_8 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_9 : BinaryTree ℕ := (n 0x1222603AAE978 (b 5 0x68604C6CC004540022EA8EC3A118001330800001927B483F6C26649ED21C0009987DFBB8010FBB7EBC08B80A2036C000019700088400440019C130018800000C4670006C20023000C5CD800C3DA340C078C401482444AC7559EE6D) (n 0x12227543E4978 (b 5 0x47FFA9F42068441AC0F20B0010E04000C40000063B07C130A085447FA3609FD0D8250084A1FC21300110237EC4BDDB11F945C05101B600000CB8004380027000CE09800C4000006233800361001180062444C07843EF0D) (b 5 0x6C7A47F023C9AEDC0812A00000678908E36C3DCA00216000826A448917935DB7CBA5400000D5FC4EB80092C34003600001600000AE0170C008600026000F80067FFF0C008600020B00110006EDA6BC008240000308413F69E84C62400443ED220703C62444EA87CA6F0D)))

def d_6_6_9 : Dead 20 G 6 6 t_6_6_9 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_10 : BinaryTree ℕ := (n 0x12292A1F5450F (b 5 0x9A912184611685773501C9128148489641F10A03138007AA4389113BB914C46C21F13070006E8E39090570454230B045C42127FFE231C223336A0FBB93C24A94244A6F603AAF0D) (n 0x122937A8A1F87 (b 5 0x29E89100F2B8DEDF16514752080010C000850004135222988D843E2608800001961AF10010500047FFD80039400111FFEA0010B0004135224488BC2DBE710C8226ED773641290A990840034200228360019000000C2452543F28A1ED) (b 5 0x121291FFFE45C91000000073F884A00428000019A24238C20000062E8E8F7240900112337C4CBDC7DE666202360010F80097C03D0F85029DC7C0666202360010F80097DA320906C28126C1E032000FC03C824526F5143F12D)))

def d_6_6_10 : Dead 20 G 6 6 t_6_6_10 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_11 : BinaryTree ℕ := (n 0x124D2A1BD8178 (b 5 0x47084CD4881A210B093443E4E157268AB6002300000002A29FFFEBFFEB14A000006D8F48FE040FFFFFF61028B1EB30DFFFA70A689B11179385AAA7A8C363D2F78153C5E16E040AE6F06EE004E400127FFCE0011900044FA4000040E00001900000A77FFDA6A1200013424F69060424528E513AAE6D) (n 0x1254379F55998 (b 5 0xFEBAC19C8EB080E204F6B8E810000039413C4000021400000C4FFF8E6E0E34A11F5E0E70EC8227E200328570019100000C3FD84A6178390329E1122444EEE45311B087C4C17E8000038BEBA918A000950247FFA75842C449100C0000095424A05437AB1D4D) (b 5 0xD88844A621D17B08C5846116002384490DA466190AF0B423A2908C0989CF0BAB87A57C8E21C1AC94929C8B00041352244885FB094C2000006135227F65415000018C24A86F3F2B1D4D)))

def d_6_6_11 : Dead 20 G 6 6 t_6_6_11 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_12 : BinaryTree ℕ := (n 0x125437A8B35A3 (b 5 0x285428190A05F0308640049E718C88680082C00423E322045C4415DA1A06436170C845045023611B98E00063C2E420C308C224A86F513EA1ED) (n 0x125437AB1C4EA (b 5 0x7000C5486A621616844C43E2140626000C69466C21F13075487122122523CCB914D2800B6C0047C3322D8AE0CE4AF98E43FF522C48A84568A81B088F4134224A86F5166B62D) (b 5 0x85E04640031BE1C86C220260B06026140884422111120583C120984504A120D0442E1B08C08608624A86F563A6F0D)))

def d_6_6_12 : Dead 20 G 6 6 t_6_6_12 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_13 : BinaryTree ℕ := (n 0x125437AB23D78 (b 5 0x2E38F83615090582812811708836120880AE687FC037413D60D00067C03102020E18D022E220B84544AE2108908C224A86F563C21ED) (n 0x125437B02F19A (b 5 0x2A00116F872119138706463FC041020229F0122448F72FC646A7232E9A9503C163E0E000C78008FD8390C84C8088644041C718C89C2C323C001981990ED0624A86F5648B22D) (b 5 0x110293280084BCE4191160011A45A1116D2206DC421B3F18A093046C2FFF732E001C96FFF1CA658E41BCD3034855C4354740650A045C5BE83E0950011FD4624A86F605E346D)))

def d_6_6_13 : Dead 20 G 6 6 t_6_6_13 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_14 : BinaryTree ℕ := (n 0x125437C3E5F98 (b 5 0xCFC91C2AF0BF26760022000C8E4080D84A84172BAC36000C800678E31913846442A2608D0190EF2482BF243E16F10CA07000C937C42912000C944ED800C93CE46D1351B797C224A86F6C6634CD) (n 0x12543AA8B31B1 (b 5 0x8442FB8A811912F18D023222C0024308C332EE4861185000094C26A44FECAE289A910FFB2B8C8000051F438372440000001D4CA8F0CE81144019312000018C0F080DAFEB8E61915100C4800824A86F87D46F0D) (b 5 0x1008F064914D2427D78397413DB0018B00082DBE7C008C25425380C61B30808C0034F2DE0333101198008C0033E0025E18D02322708A89604242308B08883C8400322002132E961A4224A875516636AD)))

def d_6_6_14 : Dead 20 G 6 6 t_6_6_14 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_15 : BinaryTree ℕ := (n 0x12544928A1F78 (b 5 0x5E500018800000CC000006500000335471100064D7E8E6782B22A001171C632270E341107FFCE65D08FB09400827B60030BFFFD00218006C96C0007600020D0013509800D00000549E722FDB0C99400000C4E5BAA6782B20D0010E800824A87D5144AF0D) (n 0x1254513E67978 (b 5 0x1D001171C7C1B0B8582F222A0320FEACB98B00000C30000061800003376E194485A3DC44000220464458004691100ABC2DDCD904A44F1160A90F80086EE3691100A009E2E5D024A8925144AF0D) (b 5 0xC89C26E2291106C224217FF9A31400001929A48F6B2E549E720F099046FFF2E6C00052B209900000DE1DDB2E73DDBB5C342046412800E322A201D000D400087400454240033000CCDF80A24A8A27CDCF30D)))

def d_6_6_15 : Dead 20 G 6 6 t_6_6_15 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_16 : BinaryTree ℕ := (n 0x12546C3E61F78 (b 5 0x2870007F04842C002306F76C07CD03201440758C800332000018800000D3B265BC08B80A2036C000019700088400440019C130018800000C4670006C20023000C5CD800C38E31913860646200A455FB21802908FEC824A8AC7544AF0D) (n 0x125A37A8A1FB1 (b 5 0x16001224532EE4891200012984D489FD95C51352221F6571960E000011000000071F9F0B83725100000000028400000000155FC4EB80092C34003600001600000B60170C008600020B00110006EDA6BC00812C32003AAF390586491FFEAF8681215615907000824A8D887C52F0D) (b 5 0x1FEC250020BC1C8001184A84481D6F3206E04BDC6C26D22022796F01998808D80043E0025E18D02322708A8902A821510B08903C8400042001932E9598432140F04447B8A24B46F5143F6AD)))

def d_6_6_16 : Dead 20 G 6 6 t_6_6_16 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_17 : BinaryTree ℕ := (n 0x126F4528958EA (b 5 0x38390001E9F0F80CA00000666202360010F80097D4330A0541BDB0003D528000065FFFAFFFC35206E049FFE886409408830C2787C1732200001BFFBCE0CE52A0000062A11800000007A9785C1BB8015900044FC40000440AE00002080000001024B48E5143EF0D) (n 0x126F4729558EA (b 5 0x204504440A483E72360010706482000476108B691036E210D9D8D03215711B08A84F02043521A9888C42621F10C0A03189FB000C3D9706E487C00003280000189FFF1CC24DE8A513AB62D) (b 5 0x206E04F81E41EDE9939451C8CA37F1CC40000065FFFF734851B1C89D3AA4666202360010F80097823608C89424160A04A0476220990840188800310002110013800624DE8E56301D4D)))

def d_6_6_17 : Dead 20 G 6 6 t_6_6_17 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_18 : BinaryTree ℕ := (n 0x126F5631DD501 (b 5 0x266751E1A102FFFE6590A07823C03BE471911F18D0232257FC0032000FC04487697AC6A7A1FC32044F864A9DC00064001F8079082943C42706E3E047C8E0018444F60000074FFFF1378540000001024DE92563AAF0D) (n 0x126F563AB13B1 (b 5 0x384F70681191384578085427D21A044C421141104503C94003C001A40010D7BC8411A0F27F88C603C87CE32191EF88C40783CC6FFFDE620A1FFFF188224DEAC63BAB0ED) (b 5 0x80F099BFBB8F0CF1B8F80008408F0C910007983BC6640940883AFFFA4640940883841E4373DE03331011080088003260020F96F01BB8808462386640940883D41E440018B75E1990224DEAC7562F62D)))

def d_6_6_18 : Dead 20 G 6 6 t_6_6_18 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_19 : BinaryTree ℕ := (n 0x126F6C3AB0FB1 (b 5 0x5EE360E921022821E0522000F30778CC81D7FFFC3204A044157FFEF3331010E0009C003260020E00108C470CC81FE3920B60E1990233F84408F0011FC874140B71C923F80824DEC0753E730D) (n 0x1275603AAF1B5 (b 5 0x7F1C927FFC070D081281107B83C9A1F05C00827FFC33206E04F81E41FD78372413FFE199037027C0F23FEBC1B9220000000EB92A8DC786A40940882541E423D5C33204500F0E4E402400659F12101E0707A1BFFCAF0D024DED87561F6AD) (b 5 0x1C6907996C1F0CC8130002640010B0988903BAC640DC097ED604CA00000649ED20C09904484A410F0F06BF5F5948E0998800000D3F6DC7DA8A131E400113DACB70D08128110563483CC7857DA6101325054070021400000C24FA8E563AAF0D)))

def d_6_6_19 : Dead 20 G 6 6 t_6_6_19 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_20 : BinaryTree ℕ := (n 0x12C07543EF1B1 (b 5 0x6400104FFF85CB70D68128110463FFF48E81281107083C86E90006C80024FA3E396E1A9027FFFFFF8840940882EFFFB3A48408A82C7C1CA67F800001028000B65BDABA131E40011012800D0000054F22E3C34204A04251CA287DE312D) (n 0x1C222A1D54598 (b 5 0xE6F9391B7CD30A1F238C63CCDBE72E4B129204A004B7C4000021400000C4FFFE2690CC909D40C00000020BCCE5001168D800617FF52352090239BDEE16DEF0C287C8E318FFFEBC1B92C42371F2392280043A4D8E2B6372609090060024A412001F239720280062F476372418FE8344E472C421CFFD4930C2161B4C06535D620463FFFF0E2580EA87DE36AD) (b 5 0x118F4B6FDB00306648000012940043CDE66C7B60060B49BFD0025800663FFFFFF400B60018845A6D3324737C9C8DBE69863FFF600000B500000313DB0018B00083BDA4D8CC8FF341E6F9385B21030C80000000016365CCD97D800C1B199341400598FE813DE002D800681B51C610873FF524C308FFFC9B4DBE698A000006D8F48FE041E6F9385B21030C7F41A27239638447549289D4D)))

def d_6_6_20 : Dead 20 G 6 6 t_6_6_20 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_21 : BinaryTree ℕ := (n 0x442926950DEA2 (b 5 0x16336B19F4E64A8F97C24BC0091992112004FFF6F8B0024483A800FFFFFE94009B60020FE800000028BFFFD0011B169391C8201D8E2A5D7260CC908900247FF99B7BB80183324223DA91310E6F3363770030664E418012463FFDBE4400C120EA0038FFFFF6F8B0030483A800E39BFFD8E2C00C138DE003918FFFFFAB0032D80083FFFFFFDC7C0C662025B0010737F3FFD2801864A87551516F0D) (n 0x44292A289E10F (b 5 0x2E888FC082621F10E0312413F6CC46DF606547521400104D488A623311847C4C11400003142A91778E4860DE42F58254089D609502134D258558460222140000031CBFFFFDC9088524D37A8AF0D) (b 5 0x1400104D488A623610F8982E6728007B46C0030BFFA91AA044000000C827336F77432089094968D8006176F8B3123A90C000850004135222988D843E2609000000023CC97548F90EC42A13209CE11844885254513C224D)))

def d_6_6_21 : Dead 20 G 6 6 t_6_6_21 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_22 : BinaryTree ℕ := (n 0x442937A89D58E (b 5 0x84C261209044221109044221108889384342351E023D61014500000D8000053FFE72A485394400000DFFEA45A813D7B7BC1D1FFED8011000940A76415A4812985DBE2CC88526437BAABED) (n 0x442937A8B1798 (b 5 0x2000C58008FD8390C8482C84041ED1A07C2C003C0019E001060008BDA340F870006300044001E000D800640031ED1904836140C000C800688526F513AEF0D) (b 5 0x90011A800890340063E0025F68D0250001E61C000030D71F01998808D80043E0025F00F4281F098000018500000D5C7C0566202360010F80097DA340F84500000C800005800002B58F016FD4688526F5162F46D)))

def d_6_6_22 : Dead 20 G 6 6 t_6_6_22 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_23 : BinaryTree ℕ := (n 0x442940A89D578 (b 5 0x40000001C60012801020000000816DF1600454750019400000C4DC7C066620233001180067C004BEC18848241B0A05024238C20000061FAF6F72440000001D42B8F80ED064406D8000033E0000185FD000D00033ED1A07C288526F7557EF0D) (n 0x442951516E778 (b 5 0x2E001118008704C0061C0000320000148CE000D8400460018B9B00187B4681F0C000C40148ABF64540022F68D03E1180000317ED0018980087C004BED1A06C27000086A09FB600424F6909284888528E51361D4D) (b 5 0xFFFFFFA0028436331423943E4D7776E4A50000036C7A47F023BDDD002B922000000000A2F97637246C6E4DF022185E4E96DF34920D8B4908E56C71592B926848128011EFB000008D8F48FE046C6FD93102684E0F80118F1018008B8908E308439FFA926185698ACBB34914028003BD00105424D78013900049FFF38004640011376CB78108852A2B9DE330D)))

def d_6_6_23 : Dead 20 G 6 6 t_6_6_23 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_24 : BinaryTree ℕ := (n 0x444137A8A1F78 (b 5 0x73363DB00245A4DFE8012C003108B4DA664F93A5B7CD24C363324001458CDAC6F2705ECF148B81C956330EF1D1E227FE7FF484222D6B1BC9B7D6CA924D3B8E6170392EC5A1E0023C9B4DC0012A00000627B60030E0010B7B49B1991FE68EF77400AE4FFFDF8FB92580063800440BE8E308439FFA926184886E543AA8A24D) (n 0x444E2A1BD4578 (b 5 0x684A05DC22482002281E001B5EB9780116B43C0620147085A15C8C27C0052800209DB104444C240F874C4B40642C0C003140000187BDB794CA956C0042FFEE3E04361012900082219938009FC7FFFFED4898A36384C980148882A27543EF0D) (b 5 0x140012A04269A4B0C30B97CCDBE1D2262F7FFFFC14307044A80C4D727AB5F46C125098C1B000D080000617FF473586A043B17DCA6B0A20C0A2038C0400185A48428013212FFEE3D74088101443633272215DEC250AF09120EA003968571F020BD00000E889E6F515E330D)))

def d_6_6_24 : Dead 20 G 6 6 t_6_6_24 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_25 : BinaryTree ℕ := (n 0x4454321D544F0 (b 5 0xA000018A1548BBC724306F217AC12A044EB04A8109A692C2AC23011109F9FFD60F0C24673259A424F39183ADDBE66136002B48880480D800673EC25309A9121846116857730870016A0488A85A37B61E0D) (n 0x4454339BD4598 (b 5 0xD09F9FFD60EE94A7EA7CC2B25A6FF01A18444274A5D583E43B10504C853384611186E806BA223F0209887C4380C4304FDB323FFCB98EDC064C7A2543821400104D488A622310808C288A8643AA8A1ED) (b 5 0x13FFBC189FFF80D0C22211142AC1A68E48880042FC7243088845EB0486111089D6090C222109A691845012813A509A81D00A88D8404A400245A4E471C800000011E964AE4749ED2125092D1B000C88A8673AA89D4D)))

def d_6_6_25 : Dead 20 G 6 6 t_6_6_25 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_26 : BinaryTree ℕ := (n 0x445437A89E17D (b 5 0x844321808D08754640033FE192F1108AA092B03102025000C875486EC2452E3F928881014402F9CC5C7F25110202A05F39523FE4A4A80051102029FFF39705C691FC45A817FFAC1618488A86F4928A24D) (n 0x445437A8ACF6C (b 5 0x810109000840031C71900982262100021000CC000840031BB620888804C140F8643FEE3160023000C40008F823608D8842A160C04C288A86F513C2FED) (b 5 0xF78E0A86C0033F51D857D46404390AFA8EC340035FC1A04FF466160018FF8C423DA36090482A110904422111FF23100E780688A86F5159F30D)))

def d_6_6_26 : Dead 20 G 6 6 t_6_6_26 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_27 : BinaryTree ℕ := (n 0x445437AB317A3 (b 5 0x4000C77D48D85646000221DB104443C220B050225DFDE6110202977F01444080A55FA45E0E1B20011E8008C80E42FF92180010A00084D00057A9D62D85822BDA410886C288A86F516636ED) (n 0x445437B62F1A3 (b 5 0x3000110ED882221C1205828126EFEF308810146BBF80C2204051AAFB630888683896180018EFA91B0AC8C000443C72100982B3E642E9600308810144BBF80C220405AAFB62888B864688A86F5664730D) (b 5 0xD0712C300031DF520A00059840C880C279BC063C322036000001A1FD000D00033C7190098342631200240C8D79C69BCE42001E0C8DDE800BFFBCE525E32145D1B18600000CD5F6C51A1F2586000688A86F6C61F30D)))

def d_6_6_27 : Dead 20 G 6 6 t_6_6_27 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_28 : BinaryTree ℕ := (n 0x44543A3AABF78 (b 5 0x5A000C9A41D48E9572E47B60025A4819996C4C55FEE4712000003B80011FFB8F80F584046400236F91001DE800950E000650000031371F019988088C004240021000CF800900033C7193084C569211C643E5352388000019EFF58A88A86FAFE6384D) (n 0x44543AA5D4512 (b 5 0x7B7C594F44A87042800209A9114C44621011847C4C1FFF522C30888460000C6800002BB7C59551D4850004135222988CC4611F1304FFD48B0C22214000314400000C88A8753BA89D4D) (b 5 0xA90D4C42C2D08808C23E2180622000D00064003D521C30890A086A435311188404611F16030C54870C230BBACB94424238C6DEE45C00002A3E47144D48888A8754BA8B30D)))

def d_6_6_28 : Dead 20 G 6 6 t_6_6_28 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_29 : BinaryTree ℕ := (n 0x44543AA89D568 (b 5 0x687426110E04C34110D87026130D04C3611821C8675C70C262819000E800640031521A988545C11011847C488A87551365E0D) (n 0x44543AA89E378 (b 5 0xC89C2C1181205744611613C08C8006374370B0443A1D0B058301309048241108848281108848288A875513AADAD) (b 5 0x20542811010D0AC341E0D04C2AA63111706C2E160A046049A21015CD0D99872F438613CD0D00067C037610809E68688A875513D6F0D)))

def d_6_6_29 : Dead 20 G 6 6 t_6_6_29 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_30 : BinaryTree ℕ := (n 0x44543AA8AF1A3 (b 5 0x5010E000640004322020E38C645A11C12FB8E8CC639A34001A000C400084003180020F00DC2C181318BDB134281D0E05C2A1109048288A8755144B0ED) (n 0x44543AAB1D512 (b 5 0xF0310800640032001910013800648004138772320000151F238A706E456A3B62A064281B090442C130F010E80063EA3B0A000D00062C0047EC1B048288A875515E348D) (b 5 0x1E889FFEA8C38000061AE3E0333101198008C0033E0025E38C645A11C12E88BFFE68C2800006AE3E02B3101198008C0033E0025DB0C444322D0A04604202509B088288A875563AA44D)))

def d_6_6_30 : Dead 20 G 6 6 t_6_6_30 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_31 : BinaryTree ℕ := (n 0x44543C28AF198 (b 5 0xA8577F021A0C880D1800006340021FE6001B00000AC00041A0023DC300185FD000D00033C718C8B423829F71890012064653CE41E0025000CF807A1C1318A0C90F44889F8663D11DAD51527B4888A8756C3AB16D) (n 0x445451295B198 (b 5 0x2010000020428ED801093DA41FFFB01343000D27B483825D111141080063FFD328E8B092FA9330AC887DA460000C1343FF71F01C44080A2FFF780086001A4F690704BA240902833DF16A39EC24BEA4CC2B221F6904000304D088A87B513AAF0D) (b 5 0xE08CD844120A06827FFEE5400002A00001600000A7FF8E53917DB001512800A800005400002971F015988085C004200020F0010F800978E32610988F23886F2E45744A0930D76EB984D000A88A8A252B6730D)))

def d_6_6_31 : Dead 20 G 6 6 t_6_6_31 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_32 : BinaryTree ℕ := (n 0x44545136331C2 (b 5 0x58600063BE4430C85983C8C263C001C000C46D886E2408C079071C64C21311000116D86222261204C03C8800380018E38C7048160B098C800688A8A26C3B2F0D) (n 0x4454513AADF78 (b 5 0x1050221FE518E08D7DC840031ED190099057B48426337C7213084C5213F719A10014430000C7F4005100600324F6905ED84CC7B0005200190001180067C004BED18E0974488A8A26CBAA24D) (b 5 0xE00001980067800053A002119E001871C640260C098C4014873F641C0022000C50008400339C721008644B8E3201093F90C9668B99000573A0029000C800638E3108C0B4288A8A2755BF16D)))

def d_6_6_32 : Dead 20 G 6 6 t_6_6_32 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_33 : BinaryTree ℕ := (n 0x4454515BEF198 (b 5 0x9FFF01B89470FF3F66BF8002C004001928008380043F920034000D50008C0033E0021000ED9800A200043A002080012800740031E0025000C800638E32614098D0006C00328140033FD0015800688A8A281C3EF0D) (n 0x44546043E5378 (b 5 0x3DAF001B08008C00317400035D0010A01800C93DA41FB613324F690E0004CD3AB5C7C08190A8203A000DED7800D8400460018BA0001AE8008800C0068000029C250018DF1ED801093DA4158EE3F341DFEB14444341C4B0C000C77D4888A8A2B9DE346D) (b 5 0x190C912F36D8C3E212130502641E47A002100011ECCF9CCC1A131940012800082DF76C6C001D8450424230BFE8D82A00047A00231FD113FFBC01903FFFFFF48321922474F699364B8FCD088A8C0B9DE330D)))

def d_6_6_33 : Dead 20 G 6 6 t_6_6_33 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_34 : BinaryTree ℕ := (n 0x445637A8AF198 (b 5 0x230010980087C00480019E28C8240260888882580000688908E32C0C0000238396DBDC922D1B0000092FFEE3E0408810161F2EBBF8125028864409407A0037B65AF00204D0A000F80000560002175FC00023D00000C80400067A002473390E92300C688A8D8BC62F46D) (n 0x445A379D54598 (b 5 0x1988C23E260A00C000023FA00000F02FFFF4773394063DA3600185FFD48D502F9E12FF78489000001DC0009FA000000092FFEE3E0456101190009CCE50180091980000004EC00001B99B7BB801390004484A0030CBDB8B0025E800890E0006600000328000018700000C88AC6F52BAAF0D) (b 5 0x78502D2216159D8D026160A109744302141027000C7E86440C4D521C488909487F43D581C488FF2894C77F44FFF582D409000018C46DF16624752180010A000888B46F3AAB1D4D)))

def d_6_6_34 : Dead 20 G 6 6 t_6_6_34 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_35 : BinaryTree ℕ := (n 0x445A37B01D58B (b 5 0x800113F3DC8D76C3111608918189C003240020DC3AC98929C8B0004A27282A07422E21E0220D0011FF86CBD2463919F001088008B6C31114F886DE8843CE4171105C288B46F513C322D) (n 0x445A47289B0EA (b 5 0x10001180067C004BC7190094220290A0574461222521000D60008802800610000032000001900000A5C650AE4817FFC7314751C987FD000D76C3111608850189C0035F9372324DF124288B46F603AB62D) (b 5 0x2777F01844080A4D5F8E622192096F394A845FA000181EA2FFEE3E04088101440000030014B199211C8F77336F72497FF71F02044080A5FA0001800A2FFEE3E04088101799B1BE801384004173DC736400127C488933463F4002DE38CD4429244E001D06BC9B92127B4888B48E513AB16D)))

def d_6_6_35 : Dead 20 G 6 6 t_6_6_35 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_36 : BinaryTree ℕ := (n 0x446437A89D5B1 (b 5 0x14085C4302141021FA9114C44621310F8982C0031E0021FD0D404D60D502400006311E20018A0009CCCE7067292A10B4300007A5400000C4FFF8E62A13A8950A0850004401400328000018BBD94D49088C66F605E330D) (n 0x446437B01D55F (b 5 0x190890188540044FA57235DB0C445822460627000C9000837B8006280025139617423C32487E723600127C436F4476110B890A04417816048301B3B1A04C288C86F513AB6ED) (b 5 0x13FFF899624274C3CCBE4A672ACC39209E03001C5A141280124FFFE2640909D374B4F2E9CA7200093E2A8499F332089094940EFB6BE824A1263FFED9CA0A04EE230F05505C850004401400308000019000000C8000052E4A853945474F79844488C86F603AB62D)))

def d_6_6_36 : Dead 20 G 6 6 t_6_6_36 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_37 : BinaryTree ℕ := (n 0x446F3AA8A1F87 (b 5 0x106FE46E1508D094F4087F5872624752180010A000826A445311988C23E260FFFA916184442DA68E532E4D00000002140000045152387261FFEC2E3C7508CCDA8E1CABF400000013FFFFFFFDE93000000247E80000002440BE20003D488CE6F603AAF0D) (n 0x446F3F289D587 (b 5 0x18484718400000CE8CA6A4710791C204176F8AF8A283C62400428CE0030C000019FFFC4ABDC7DE66620233001180067C004BE01E85029DC7DE66620233001180067C004BED1A049B07BCC80038411232FF108288DE755144B0ED) (b 5 0x1357DB1AC2C11A0E258600063BEA46C2B23000110ED8961609009828195EF22003001AA043F7CA6B08110202A0000600207B7C58011F1D400626E3E0333101198008C0033E0025F50CC288DE7E513AB16D)))

def d_6_6_37 : Dead 20 G 6 6 t_6_6_37 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_38 : BinaryTree ℕ := (n 0x446F4CAB1D578 (b 5 0x588E1C99D3AC71CF529C4064FF419341405E39D531C83E0F56E4880000033BD800191000976C3B0B05084BA22210A0313800664004360020BFFBAB92142B8F80E378644073FCDE0308810147BBF80C2204055EEFE0308810153BBF80C88DE8E565E330D) (n 0x446F512E68B78 (b 5 0x1571F01998808D80043E0025F68D03E16E3DE2B61110F80084400443ED22046B37BCC8003F01124BF7918006F2758407756E3C73D88E1C9841C000011F100000777F400325366F01C880883CE2FFFB06A91C39340000001E0000000E88DE99603AAF0D) (b 5 0xC00117B4681C0F18C00110007800380018F68E04C640031EE1C04C241408844443DE34BE021D9101500000A5C7C0566202270010780087C004BED1898900000A88DEA25E3AAF0D)))

def d_6_6_38 : Dead 20 G 6 6 t_6_6_38 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_39 : BinaryTree ℕ := (n 0x446F51381D578 (b 5 0x200001500000B0000053F4002A05F894FD000A88180068000F2A000014E3800ACC00440C002A000014A8ED8A2221A0E258600063BD846098642C84441ED1B098F00070003120020C00107B4688DEA26048B16D) (n 0x446F513AA6778 (b 5 0x6F68C4C4400320019000C80067DA313DA241C8D7B4681F090001300067DA340F870006FDC32EFD92C8E1C94FD000A2DDFC0666202160010680084C0043E0025F68D0288DEA2703AB0ED) (b 5 0x8482211088482413091088281C3DF11A078EF1C67629FE18900108006C00320019000C80063DA313109001080073DA34131E000E800688DEA2754D6F0D)))

def d_6_6_39 : Dead 20 G 6 6 t_6_6_39 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_40 : BinaryTree ℕ := (n 0x446F513B20378 (b 5 0x1E9FD1582BE23209048261609000D7CC68130B067D07815F81C04FEC6A140019000C7FC6211F018848221109044288DEA2755E372D) (n 0x446F513C2D378 (b 5 0x900105FB49026340019000D0006300042001D000C8007000320018F68C8006282642001B000E7B468117F623044C47CE3609098E80067DA340880793BC71CA88DEA2765E362D) (b 5 0x841C94B4704AC1D08864241A09EE8C804C13DA18B8882E1608AED10A84F92370B07422150886828110A848288DEA2785E30ED)))

def d_6_6_40 : Dead 20 G 6 6 t_6_6_40 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_41 : BinaryTree ℕ := (n 0x446F5143E2587 (b 5 0x399E394400000C30002E66C2221F001088008E1BAA5B0C000C77D48D85641400209001067B49026318002199F016FFF9CB000005F8392183EF1482CC4046C0020C001100066FC0053E002110013CCF1CA88DEA27ADE362D) (n 0x446F5144AF1A3 (b 5 0x107C241660F2090010600084003180021000C5000840036001D88E09582FDE31110EF890828130B0538E483C004100027000D8007C003C0018E00117B4688DEA287C4B16D) (b 5 0x30000018AFFF9CC7B3F4560C000C77CC88130B05C29C644140025CEE394A04418660F29CCF016FFF9CA9800326662020BCCF8991383CA48004F8DC728E00071AC3244041A00209A9E39B4288DEA2895E348D)))

def d_6_6_41 : Dead 20 G 6 6 t_6_6_41 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_42 : BinaryTree ℕ := (n 0x446F5162717A3 (b 5 0x3F2EB1503A11710F0110AF879CC44324FB5E7288F89082E160E8447989A1E0B04F7062120A04C2C1D0B0601874003BF51D84FF8688DEA2BC61F34D) (n 0x446F52B61D587 (b 5 0x331011100084003260021F0012F807A14EE3F3333101110008500043E0025F68D02E0DC7AC7A11C39340000160000000E97547747D08BF4F89A42C1D08AF311C2C11713FFEC1444488DEA2C4E6362D) (b 5 0x7846B8F80CCC4046C0021F0012FB4681C000F29D71F01998808D80043E0025F68D03E1270EE3C744A8E1C98500000CEADC78E7991C39308000019B0DD800E340049335E730EEB909C4783641200222001067B4888DEA57548B16D)))

def d_6_6_42 : Dead 20 G 6 6 t_6_6_42 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_43 : BinaryTree ℕ := (n 0x446F563AAF1BE (b 5 0x1858224724220025000C4000880031A002170011000700034001910010C000827DA440977E294447128C7E800580C002C000014500000C7E800540C0029FA00150BBF80CCC4046C0021F0012FB4688DEAC63BAB16D) (n 0x446F56406F198 (b 5 0x21A9DB184442E220A8482C120906C264084A00195001100008400320019000C980083000440018800105B6ED8D6160BF78C4443BD84108844288DEAC755E384D) (b 5 0x140007986B8F80DA440449ED2771F99598808D800449E026844C42EC62C00847FFCDC7414000000220000078E41321925000E338000C3800006D1EA3B63A07422E21E0220D0013301F58C222D7FFEF3088B30E4888DEAC87C4AF0D)))

def d_6_6_43 : Dead 20 G 6 6 t_6_6_43 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_44 : BinaryTree ℕ := (n 0x446F603AADF78 (b 5 0x5000C7B462622001C000C500098003100020A001280070003A0018F68F04C63DA3C1318A00110FB485DF925111C4A308000018FFFC4A38001E62E3E02B31010B000834004260021F0012FB4688DEC06C3AB16D) (n 0x446F603C2F1C2 (b 5 0xC89C301D0990210D0008D80041C0020800105B06D8C22219EF258583C1B098502617D41C849843B8E420A05C2C1E0F05C288DEC0755E31CD) (b 5 0x3200001854EA8ED9081D0F06423C0441A002320400199FFF58C2223239245E6F019C2643243400225CCDB18445C1B0B8682641E4580024000F0007C003200021B99F01882B080C88DEC07CC8AF0D)))

def d_6_6_44 : Dead 20 G 6 6 t_6_6_44 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_45 : BinaryTree ℕ := (n 0x446F6C3C24778 (b 5 0x130010600088003100020B6DE09982FDE31110EFB90C29C7E4500026000C8800887DA44093CE07989800893DA4408E0000187EEB8F5906000000082D1C3931BE971DF2242787241FFFC3BE42721114000888DEC3754A6F0D) (n 0x446F75566BF78 (b 5 0x88898E498003A0000030E0E00185EC71CD44724279000330001068008BF0C00627FFED35098C48008A0004A0019F68D405D4F5104C2A0990791B0009C0033800000043B5A9E39F30E486FC00064353C7314088288DED8785E30ED) (b 5 0xD0011BB2D4F811B0000061C322034385E6E3A0A0441140320F3B00010680085F0C006800002B6001380063F0C006760022000CB93D4F1D020000067D9FA2B0600063BE644098582812C35209E9DB1844488DEEAAD5E362D)))

def d_6_6_45 : Dead 20 G 6 6 t_6_6_45 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_46 : BinaryTree ℕ := (n 0x44753F24944EA (b 5 0x34742B91D03A800D0000056000003280000189B8F80CCC404660023000CF80097D4330A05024274DF7EDEE471800000041F576F71E3AAA470E4DFFEADC78E9281770892A0B800D30F00000880000003CBA5351DD27423C324D06421E740D8000000244D0C8E4E88DF0F8957EF0D) (n 0x447547289D5B1 (b 5 0x38582811812E88884440C42001980010A0009C00340060030FDFB7B9210000000110000000716DF160047C7500189B8F80CCC404660023000CF80097D23308848241B0A04C24238C88EA7E4B289D4D) (b 5 0x118A82C130F060321C061B000C400084003300021400138006580C0064000028F5742B921E800850E0006200000330000019400000C4DC7C066620223001080008C0033E0025DB0EC288EA8E513AB6ED)))

def d_6_6_46 : Dead 20 G 6 6 t_6_6_46 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_47 : BinaryTree ℕ := (n 0x4475512B1D58B (b 5 0x106C26050000886DEE3EF3907C8E08A09C1C58010F4004F8700031371F019988088C004200023000CF800976C3A09850232270A84424120D8502A140B864288EA92513AABED) (n 0x4475513AA0178 (b 5 0x9F6104248182664000028A00001900000A7FFDE5209FFFF1482A8001E6AE3E02B31011180084000460019F0012F8078110F8700010A78000066E3E02B31011180084000460019F0012FB0688EAA2563AB18D) (b 5 0x5010DFF864120F19000E000640031C00209001090008C00340018A001080078003A0019F60C50508400340019000CFB062120906C2815ED1A046FF0888EAA27540716D)))

def d_6_6_47 : Dead 20 G 6 6 t_6_6_47 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_48 : BinaryTree ℕ := (n 0x4475513E61F78 (b 5 0x1188E1990250220E607918006300044001F000C80062DB38E61910F08D828003191684F686402508AED90A84F92370B0742C1A08850288EAA2755E31ED) (n 0x44755144AF1B5 (b 5 0x68703E120B3079058008280041C0020A0011800767386540F06C3E120B3079048008340041A0020B0011800680033733E03331011180084000460018FED00188000888EAA27CC4AF0D) (b 5 0x284C3A1A041C000C8000940036C0022000C80008C0031C002110010F03000C800005400002A000015100000C380000648000031BDC000021400000C299D47748D0E84783099843CE6281460000188288EAA2915E30ED)))

def d_6_6_48 : Dead 20 G 6 6 t_6_6_48 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_49 : BinaryTree ℕ := (n 0x447851301D578 (b 5 0xF63C400002B6F60B8F1D2502F40000320190899E800970C005600020D0010DE1800CD8004E001C42E0000220000000E4C004BFFF2DB640888804C120E868106500047A00213001070008440049FFEEFB64088878488EAAC755E326D) (n 0x448A513AAF18B (b 5 0x548E1C98401E0000123DFF100000AFFF56E3EC4D0A0E0007740046001C090250020800000011CDDBDC7DA9291C1331000001BBC8B8ED90222CC3923D99F69B484C82E0F826383F25D00110FB4888182663F4002AFE1001927B48D76C266A00C3E0043FFFE100213B7B7CB71D488F0A2755E362D) (b 5 0x58583C1E0B8600C63BD04E0890E91280086C0043A0022399F01998808580041A002130010F800976C3B0B049848138000F313DB001927B48D76C266800C0000424F69092848891C9251361D4D)))

def d_6_6_49 : Dead 20 G 6 6 t_6_6_49 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_50 : BinaryTree ℕ := (n 0x44A252BE61F78 (b 5 0x800BFF96FFAC485097400444500031EDEF371F6A94750000107FFFFFF4860990991E80097FFEA7DA8A00000004248E099935FA8F55034004B08A13001AE00034DAFFF926111706C3A140D6079080008F667DA6A131E100118006891CA27843EF0D) (n 0x44A2603AADF78 (b 5 0x1CFD9070008340043A0022F68C60004CC200000649ED20E000998B8F80ACC4042C0020D0010980087C004BED19C0009985DFBB801190004804A0033BF77001DC0000001190004FE738003E100105D1800D7400444500031FA0014DD6F080108944A580C3EF0D) (b 5 0x120012800643DA42200213CE09989800893DA4408E000018BEEB8F590800000008281770890C0B800C7028000081596E3E045C05101A300000D100044B780032E0010E0009C0033826003100000188CE000D8400460018B9B00187B468944C0755CF16D)))

def d_6_6_50 : Dead 20 G 6 6 t_6_6_50 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_51 : BinaryTree ℕ := (n 0x44A26CBAA2578 (b 5 0x160011C7C071CE5029E11225B0E398A0584224A0019BF0001898008865B86640940883981E460018C00110007C00320018B6DE0998284C33DA18B0010A84F9A3308F1F90C00088944D875546F0D) (n 0x44A27543F0FB1 (b 5 0x105026160891C90F00085C004E001B000F8006500045ED1A07C26E8C006BA0020D9F001B08008C0032737ED36100118007F065BB47200000004661C90824CCFB514263C80021BFF96E1A0B848944D9755E30ED) (b 5 0x7FDE394A05014225FF5ED2C04ED14EC4AFFFFC653F5C7326051C9A200088EDBAA61814909904DB71CDA118118684470003660022000C5000840032E0021000D00064003B11B62D85828944EA87E2F62D)))

def d_6_6_51 : Dead 20 G 6 6 t_6_6_51 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_52 : BinaryTree ℕ := (n 0x44A27844AF187 (b 5 0x180012CFF1CBC11811068446DC0041A002180011800680032F3E0036100118006E70005C20023000C700000C670005C20023000CB84CB71D07B3F4560C000C77CC88130B04828944EAB9DE35ED) (n 0x44A2B9DE331B1 (b 5 0xB80A10F3A46C0000001370000068C00003140A78448581C006135E0032E001118008DCF6A7C081440A203C400112DB6D8C222E0D6159080008600C0063FCF2DB64088B30E48A80C006461B2DC74140882307FFAC7D08C88828944F0895E312D) (b 5 0x5098CA0008F40042600253FF9C00232000827D8BB65B6CB1110C7FFF79C445987247B3E00361001180062302E70009C80021BFF9C0023200091FFE70008C8002370FB5E0002A4251000117FFE70008C80022225001900000B3F6DDC008C800222250018A7160A8EE94894573BC6637CD)))

def d_6_6_52 : Dead 20 G 6 6 t_6_6_52 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_53 : BinaryTree ℕ := (n 0x485437A89D978 (b 5 0x1B4C3E03299CB0A014000013E8000069E3921FCA00198000834004121266721BE5E018C56310FCE985C00617FFE6F33B6588894028E4DE8000068800225B6DB18445C11811909916000900031A002100011ECF800D840046001A80C000020FFFCB79D08980D8755E322D) (n 0x52543AA89D57C (b 5 0x17EBBBB922ED867629711351971B42443A4160026CEB10EC47BA44391444610605018D37D800613FA2200C0003207FA0000102FFEA46A8123FFF603204D48912216F57336F975C80000000029C00000000153AE000000000C1FD000000051400000021FFFD000E90A86F513C2F0D) (b 5 0x170BFFE20003D2A00000627FFC73150A424274D1CCC9CBAE4AC80020B490250024BB7C5801151D400650000031371F01998808D80043E0025E18C744E160F8502FE27C0F2280A0019100000C400000658180000440000001D7DBCCDBCD54A4A875513AB6AD)))

def d_6_6_53 : Dead 20 G 6 6 t_6_6_53 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_54 : BinaryTree ℕ := (n 0x526F563A9E178 (b 5 0x110E9330778CC5C2D7FFD231709EFFF48C5C217D9D234000C744E1608AED10A84FA432E17F001040783CDCFE8006BF11F8371E91C848470F50DFFFFF6C83B140000005A1F600010E4FFFE263FD8000F413FFF89940C000003D4A4D46F513AAF0D) (n 0x6E5437AB1E178 (b 5 0xD8B4908E1CACBFFB8F8102204055FFFFFD80C0061FFFFFFFFA0030F9399C1BBF1D952387261B168780000597FF71F02044080A7FFFFFB01800C1FFFFFFFF40060D8E127177E1B0B8431FFFA472E11692049FFE92CB85F2381E65DBD32E3C3517085474FFF153A12E15867FFFFEE91A12E1587F8108A4DEAC753E6F0D) (b 5 0x2A001171C6322708C8B00063FC041020244F01224480004A61352239F657184D4889E964C4088CCC68E389A912244FFFFEEE7E05F9F3253E36170AA336B03D02FFFEAE664C00D7E4E66DF2DC76548E1C986C5A1E0000165FFDC7C08110202BFFFFFEC0600309ED800CE4A86F5143EF0D)))

def d_6_6_54 : Dead 20 G 6 6 t_6_6_54 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_55 : BinaryTree ℕ := (n 0xA85A37B61E178 (b 5 0x14000C98700000C35C7C06D22022796F01998808D80043E0025E38C644E11910F08D844074440019000108006640041787723751DC9682811716FA0F82540047F51C848350B46F515E330D) (n 0xA864379D558EA (b 5 0x280000189FFF1CD3E27C282200A0019400000C5DECA6A48110202A777F01844080A4D5F8E622192096F396385B7BE8E55900044DDB2DE040C805101D632000D080000680D80000410000000222000000107FB09400826E3E0366101180065A165BC0814032203CA050019225800D50B46F6C43EF0D) (b 5 0xC0A03189FB000CA000006E464E6728488DC908E06A8C000001105FA0000072A2FFEE3E04088101479992BBFC5423327A381EA500000313FFE399F31C84198280081E457E536350B4C68E07A4BFFFD0011FA050178697CCB217EBBBB922ED8676297113519D9888749E02243DD22446290605018D50C86F4E289D4D)))

def d_6_6_55 : Dead 20 G 6 6 t_6_6_55 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_56 : BinaryTree ℕ := (n 0xA86F3AAB1D587 (b 5 0x1D8882202221110310800644004E0018E14001A89CD4A30230910113A78C8643A47610808457488117110678421B9F19B09EE308A622310808C350DE75512B21ED) (n 0xA86F4E28A3D78 (b 5 0x1F0012F1C6402608988424238C2F8EDEE4883C00003BE1FA001CA000300104FE8006888E20FEBBBB92040A030010EE4FE8008AEEFE030881014FC1CB001151A8006528E2274EA91998808CC00460019F0012F1C6322509058350DE75563AB16D) (b 5 0x2F90C4800904004F43E0288810179ABED8C445441DFE236111180008B6C33B11EEB10804C1C0C18808FFEF8A72216A3C3309F0E972CB078CE440800071111C3D38F838B0022A3A800C9FFFE26F09371F0199880950DE9C51516F0D)))

def d_6_6_56 : Dead 20 G 6 6 t_6_6_56 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_57 : BinaryTree ℕ := (n 0xA86F5160B0F98 (b 5 0x110C93F1F8CA2C0042212248483B03BC6618002E353FFE918B8571B8A532002110890644E11E0A20800001A00000A7F7F8A6222A2100F0898E3748A80004C0018F0211FD8661309E1E905F8000D50DEA2755AAF0D) (n 0xA86F563AA2578 (b 5 0x12E3908045DF9E5111C4A31FA0014A00000D7E237F40F2DDB0CEC487E81E6BB619D886FD03CC9000006BF11CB88BC3B8DA50F89581E7134640038A273ADB220007A1341C0030B0010400000C811716FA0F8350DEA2C3E4730D) (b 5 0x14001280065400460019D00108006400320019000118006300044001F000C80062D1F6C6320027000C50448322708EE610C24A216109079070009BE23300F21DDB10EC550DEAC754930ED)))

def d_6_6_57 : Dead 20 G 6 6 t_6_6_57 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_58 : BinaryTree ℕ := (n 0xA86F683AAF187 (b 5 0x1C00000020D71EFF151A1221D20B00106901F58E7627BFFD231C8A777EFEE91A1221D20B0013301F58C762D7FFC531D8B303C8AE67C0623FFD63685022E220A8482C120906C350DEAC785E2F8D) (n 0xA875512B18EEA (b 5 0x783359A9C848470F504FB00000828000000413FA001AF0C67228313E07907F5E0DC9050F91C67FD78372413FFE198E44F92447D783723943E47193B5B799CD5542B8F80009221D2140320F08A7DFFFFF4906027FFE683B11707906A03800F1F0787E287BFFD2317085F87D8D50DED87561F22D) (b 5 0x2E88407668C67FF866BC11FFA216F055DC6C266620223001080008C0033E0025E18D0232270A8443E190A045446C21211845843C1E420019000C800750EAA256361D4D)))

def d_6_6_58 : Dead 20 G 6 6 t_6_6_58 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_59 : BinaryTree ℕ := (n 0xA875563A9E178 (b 5 0x200001500000A80000544000030E000019200000C70100000814CEA3C34110E9330778CD18000064000003170AFFF48A5C27BFFD23661E9180062D77866320020D001078108FE43A0890010A8F491F86439118F2134350EAA2753E716D) (n 0xA8A2563AA2578 (b 5 0x1BBDE100207A40ECB70D4831000147AAC80024025001B7FFBAB8ED9476210FE8DD1C0F58B9171DB20EC4FB7D7FFFA4AF40000352561E98540ED4F0D27229FFFFFBA4684884E150D8681070003200025000DB00088003200023000CB000950EAAC753E6F0D) (b 5 0xC7FFE29CEC5981E47B3E0036100118007376BBDDB86A221D21900A0F08A450FFF48F6097FFE683B12337FFE9206100000F8000052E80000040A051E9B04814A2A7C77C78FC00000426000018B84F7FFA4617DA0031400130021200000011DFD0147A8C20023000C5D0000D5144AC755BEF0D)))

def d_6_6_59 : Dead 20 G 6 6 t_6_6_59 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_60 : BinaryTree ℕ := (n 0xB46F4728AF198 (b 5 0x360010F800978E3191384644F91C41FFF837243000000021E200000EEFE8006BC719FC4001CA1400000C4FFF866408C8A7C4F81E4B02FFF833952848639BFFCDDBDC92A00000627FFC733E6391005000CFFFF7EDEE4A7EBE66DEE3C367C8E1E98F0B6F38B8ED995158EAB9DE384D) (n 0xB46F513AB31B1 (b 5 0x48700063C0047F31A04C2C11E3925200128006600041C71DB88A07608CFDC7C06D220224250019FD000B78E3351234910C8008FF5F0EE4877F40035FE0C7B7C5811051D4006200000330000019400000D68DE8E563AAF0D) (b 5 0x24250019100000D3EE5C76C8111140B43DC0842200246060018700000C90000063808000040A6751DD23423C324CC21E736C000018A0584224A0019B99F01B48808865B86640E61C9180065400420018B47E198C7DC968DEA2756637CD)))

def d_6_6_60 : Dead 20 G 6 6 t_6_6_60 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_61 : BinaryTree ℕ := (n 0xD46B37A89D578 (b 5 0x2A0212A4E7F0D40F0005C81FFE6EDEE3D66150A7FFFFF5905424FFF8DD042A0313E4E8A8DFFFFFE0DC800C1CCDBDDBFFD660C800001F08E494003142409333ED5D098F20008909400618FFFB6E3C75E61C918007F0940068028000041000000022000000011000000075C950AE3C750A8EA000024D4568DEC0755E2F8D) (n 0xDE7D562B9D578 (b 5 0xB7771F8A3A83C82800416E3C737C971C984800030013DBE0DC78E96F0FFFFFFC5170BF83C93FFE0386840940883DC1E44FFEF3C34204644238225F81DFE31060000003D04FFF866BC13E07907F5E0DC9050F91C67FD78372440000001E817B5C1B8F1D9A8DEA2755E362D) (b 5 0x26E357E1A088749983C226D8000033DFFE918B842F1B8A6541120C89C23C144F9100F35DB0CEC46050001E84FD800004143E471BDFB799D8D26000000000AB1211C0F45FA76F71E1A8B85E2000000098D1C0F30800001A7D8B8ED90222110392C6060018700000DBCFAAC603AAF0D)))

def d_6_6_61 : Dead 20 G 6 6 t_6_6_61 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_62 : BinaryTree ℕ := (n 0xDEA260399D578 (b 5 0x40000001DE000000105C2FE7FFD23A04A0441EA0F22000F8006400316E3C730B1512349000CC80000670EE3D638F02E3C6FE28588E1C801281C0000008A281770892A0B800D800005206C000046ECE8571F8A9475000010800000008C000000044FFFFFE2A0EC5BD1CAC755E30ED) (n 0xDEA2755E36BBA (b 5 0x4010D4FDC88130B04F078A8CBFFFA46A000003240017184FFF48C5C25FFFD231708F8758A234545303D628FECFE18806098111A387252FF2E3C34170BF71EFF490443A4CC1DE3346000019300000C5C27BFFD230BED001898009BD44C0755E36AD) (b 5 0xC20F011C4FFF48C5C26E67BFD24110E90560778CE98005C6865B8DD242800110006811981E2A3DFFE914B845FFFA468000028E001718FFF48A5C22DB785D044010C400000C63EE4D0EFB8E4380032BB3FA32A0313E8FCCBBD44EABC6D77CD)))

def d_6_6_62 : Dead 20 G 6 6 t_6_6_62 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_63 : BinaryTree ℕ := (n 0xDEAC75406F187 (b 5 0xF8AE3988FFFF0C81281107A83C880031181711C34970BF83C86FFE038682E17F07923FFC070D05C2FE0F237B7FF80E1ABF8F493FFE038682E114CEA3C2E4AA024678640067FFF72E8478648330775FC69540420D7FFD5FE2550109BD450FBC61F62D) (n 0xEA7D513AAF1B5 (b 5 0x7F0793E07800D7254299CE386C54042151D3FFD1F7AE0007A1540420B0010A84C80FA46F400003260017195FFF14C48001A6901800004170A2000000103FFFFFA48FE3D209F62E343DB2E0007A14FF322000C44450215D8215087701F14FBD58EA80DE384D) (b 5 0xA0F02186400000F2127FFA482E118FFFB6E3C6E9354000880831981DFC3970AFFF48A5C237FFD230A82E00002680000001081281107B83C8200041004FFF01C35970BF83C9F03C0063FFF06E3C35170BF83C9F03C006FFFF06E3C35170BE4703CDD4FCA2563AAF0D)))

def d_6_6_63 : Dead 20 G 6 6 t_6_6_63 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_64 : BinaryTree ℕ := (n 0x144EA87DE30FB1 (b 3 0x9FFE918B845424CF7FFA4B19000003C84A000020A077DB71F6801A23944EABC62F6AE) (b 2 0x2A0210C7FFEAFF12289D50FBC6C76AE))

def d_6_6_64 : Dead 20 G 6 6 t_6_6_64 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007BDE0FC211084221084, t_6_6_0), (0x1F003E007C000FC2110842294BF, t_6_6_1), (0x1F003E007C0018C63D6B5AF8000, t_6_6_2), (0x1F003E007FFF0842110BE2294A5, t_6_6_3), (0x1F003E00842110842F8BE2F9084, t_6_6_4), (0x1F003E00842117C42DEF7BF9084, t_6_6_5), (0x1F003E00843F0FC3F17C4221084, t_6_6_6), (0x1F003E00FC2110842294BFF8000, t_6_6_7), (0x1F003E010BE221084D6B5AF8000, t_6_6_8), (0x1F003E40842110BE221084F8000, t_6_6_9), (0x1F003FF0FC211084221084294A5, t_6_6_10), (0x1F07C000842110842213E4FFC84, t_6_6_11), (0x1F07C000842110BE22109F213FF, t_6_6_12), (0x1F07C000842118C63F9084F93E4, t_6_6_13), (0x1F07C00087E110842294A5FFC00, t_6_6_14), (0x1F07C0010BE221084294A5FFC00, t_6_6_15), (0x1F07C1F087E110842294A5F8000, t_6_6_16), (0x1F084210FC3F1084221084FFC1F, t_6_6_17), (0x1F0842117C4221084213E4F8421, t_6_6_18), (0x1F0FC2110842294A5F8000F83E0, t_6_6_19), (0x36007C000843F1084221084F8000, t_6_6_20), (0x3E0003FF07FFF0842117C4221084, t_6_6_21), (0x3E0003FF0842121084EF41DF8000, t_6_6_22), (0x3E000BFF084211084221084F8000, t_6_6_23), (0x3E007C0007C1F0842117C42F9084, t_6_6_24), (0x3E007C00084210FC3F108422109F, t_6_6_25), (0x3E007C000842110842F9084FFC00, t_6_6_26), (0x3E007C0008421EF7BDF9084FFC00, t_6_6_27), (0x3E007C000843F1084218C7F21084, t_6_6_28), (0x3E007C000843F10842294BFF801F, t_6_6_29), (0x3E007C000843F18C6321084EF7BD, t_6_6_30), (0x3E007C001084218C6321085F8000, t_6_6_31), (0x3E007C001084227C84294BFF8000, t_6_6_32), (0x3E007C0018C63318C6F8000F8842, t_6_6_33), (0x3E007C1F08421108422109FF8421, t_6_6_34), (0x3E007FE00842117C422109FF8000, t_6_6_35), (0x3E00801F0842110BE221084F8000, t_6_6_36), (0x3E0084210FC2110BE22109FF8000, t_6_6_37), (0x3E0084211084217C4231084F8000, t_6_6_38), (0x3E0084211084221084F8000FFC21, t_6_6_39), (0x3E00842110842210A4F8000FFC00, t_6_6_40), (0x3E00842110842F03DEF8000F9084, t_6_6_41), (0x3E00842110BE217FE221084F83E0, t_6_6_42), (0x3E00842117C4218C6321084F83E0, t_6_6_43), (0x3E00842117C5F1FC6321084F8000, t_6_6_44), (0x3E008421294A5294BF39CE7F8000, t_6_6_45), (0x3E00843F0FC3F1084221084DEF7B, t_6_6_46), (0x3E00843F1084221084F8000F83FF, t_6_6_47), (0x3E00843F10BE221084F8000F8842, t_6_6_48), (0x3E00FC211084221084F8421FFFE0, t_6_6_49), (0x3E01084218C632108437CC6F8000, t_6_6_50), (0x3E01084221084F7BDEF7C00F8000, t_6_6_51), (0x3E017C4218C6321084F8000F8421, t_6_6_52), (0x3FF07FFF084211084221084FFC1F, t_6_6_53), (0x7C0007C1F0842110842D6B5AF8000, t_6_6_54), (0x7C00084210843F1084210BE22109F, t_6_6_55), (0x7C00084211084221084F0000F03E0, t_6_6_56), (0x7C000842110BE22109FF7BDEF8000, t_6_6_57), (0x7C000843F1084221084213E4F7BC0, t_6_6_58), (0x7C0010BE221084F7BDEF8000F83E0, t_6_6_59), (0x7C1F0842117C4221084294A5F8000, t_6_6_60), (0x84210FC2110BE2210842109FF8000, t_6_6_61), (0x842110842294A5F8000F83E0F83FF, t_6_6_62), (0xFC211084221084F8000F83E0F8421, t_6_6_63), (0x1084221084F7BDEF8000FFC00FFC1F, t_6_6_64)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 20 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 (dcons d_6_6_3 (dcons d_6_6_4 (dcons d_6_6_5 (dcons d_6_6_6 (dcons d_6_6_7 (dcons d_6_6_8 (dcons d_6_6_9 (dcons d_6_6_10 (dcons d_6_6_11 (dcons d_6_6_12 (dcons d_6_6_13 (dcons d_6_6_14 (dcons d_6_6_15 (dcons d_6_6_16 (dcons d_6_6_17 (dcons d_6_6_18 (dcons d_6_6_19 (dcons d_6_6_20 (dcons d_6_6_21 (dcons d_6_6_22 (dcons d_6_6_23 (dcons d_6_6_24 (dcons d_6_6_25 (dcons d_6_6_26 (dcons d_6_6_27 (dcons d_6_6_28 (dcons d_6_6_29 (dcons d_6_6_30 (dcons d_6_6_31 (dcons d_6_6_32 (dcons d_6_6_33 (dcons d_6_6_34 (dcons d_6_6_35 (dcons d_6_6_36 (dcons d_6_6_37 (dcons d_6_6_38 (dcons d_6_6_39 (dcons d_6_6_40 (dcons d_6_6_41 (dcons d_6_6_42 (dcons d_6_6_43 (dcons d_6_6_44 (dcons d_6_6_45 (dcons d_6_6_46 (dcons d_6_6_47 (dcons d_6_6_48 (dcons d_6_6_49 (dcons d_6_6_50 (dcons d_6_6_51 (dcons d_6_6_52 (dcons d_6_6_53 (dcons d_6_6_54 (dcons d_6_6_55 (dcons d_6_6_56 (dcons d_6_6_57 (dcons d_6_6_58 (dcons d_6_6_59 (dcons d_6_6_60 (dcons d_6_6_61 (dcons d_6_6_62 (dcons d_6_6_63 (dcons d_6_6_64 dnil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def a_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_6_4), (2, T_6_4), (3, T_6_5)]

noncomputable def b_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_4), (3, T_6_5)]

theorem u_7_4 (t : BinaryTree ℕ) (h1 : chunk 20 4 80 5 1 PR4 [0, 1] SN4 PX PY a_7_4 t = true)
    (h2 : chunk 20 4 80 5 0 PN4 [2] SN4 PX PY b_7_4 t = true) : Dead 20 G 7 4 t :=
  dead_of (n := 2) (k := 6) (PN := PN4) (S' := 80) (Ln := b_7_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons D_6_4 (qcons D_6_4 (qcons D_6_5 qnil)))) (qcons D_6_4 (qcons D_6_5 qnil))

noncomputable def t_7_4_0 : BinaryTree ℕ := (b 1 0x543AAB1D49)

def d_7_4_0 : Dead 20 G 7 4 t_7_4_0 := u_7_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_4 : List (ℕ × BinaryTree ℕ) := [(0x7C000843F10BE221084, t_7_4_0)]

theorem D_7_4 : ∀ p ∈ T_7_4, Dead 20 G 7 4 p.2 := (dcons d_7_4_0 dnil)

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 20 5 100 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 20 5 100 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 20 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 100) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0x92A43E4578 (b 5 0x130011279C960003C66411376BB9BD224882EE4B458AE309A9105A1800DD47C436111C6108AB89AA43285321B087C426944C09C36337C205544A64A93B8000062600224F6904A241F0EF786EE66B627633700104C52222A3621EA) (n 0x2237A8A2578 (b 5 0x20562D2727502F880063BFA23F400031D2000000102F880063BFA216BF7FBC23700000C4C00449ED26C000E1AD00040C7A2543821400104D488A622310808C23E218F27236F6759049B07BCC800351B6AE3543E0000204D48925A37A8B30A) (b 5 0x3D0013E1C000C4DC7C066620223001080008C0033E0025F60C424120D85024248C20000062E76857240C0E00194000850FC0061FF4003220600186B8F80CCC4046C00224F691029FE81E626EFDE3361110F8008446F5148EF0B)))

def d_7_5_0 : Dead 20 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_5_1 : BinaryTree ℕ := (n 0x5A319BD44EA (b 5 0x13FA001AF0C67228313E0790BF5DDDC9176C33B11351E29888A896B6D5C6600014004240BF600204D48855EAE66E022BB0B066484921200000010D99C24BAE4AC800277D20000210CE000D8400460018BA0001AE800888A00063F4002D06BE1002127B48448E513AB16B) (n 0x75513AAF1B5 (b 4 0x2F87FFFFE928B85DFCFFFA482E10BF0EB1858008542C1992123D65150A3F4000003D45F100000877F40035E38CD44B46F513AAF8B) z))

def d_7_5_1 : Dead 20 G 7 5 t_7_5_1 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0x3E00843F21084EF7BDF8000, t_7_5_0), (0x843F1084221084F8000FFC1F, t_7_5_1)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 20 G 7 5 p.2 := (dcons d_7_5_0 (dcons d_7_5_1 dnil))

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 20 6 120 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 20 6 120 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 20 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 120) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (n 0x121C2A1BDD55F (b 5 0x17FFFFFFD2A96C4DE4E66A2E4AD8CC9A8E4200000000028FADCCE0DC9429129211C937EC0030F3EC70938B9306648448013B000000A8CC908930FFF930942B930483A800E3FFFFFFE9400CB60021FFFE800000030BFFFD0011B169391C81900017EC0059DA79385C1B930C7F40A0000165FFFE8008D8B49C8E40BFD001863FFFFFC80163CDDEE6706E4C2FFFF40046C5A4E4720640005FB00164125437AB1D4C) (b 5 0x487024160A05422110884FFC7400360019F600148FFF6CCFB0004A7F336F773E64844987FFFFDC90D8CDAC63F9309804480010E049FFFFEE482C66D6320000019E4E64A8E60CDAC63C000030BC9CC85225C424443737A8A02D))

def d_7_6_0 : Dead 20 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_1 : BinaryTree ℕ := (n 0x12222A1BDB198 (b 5 0xB0B422621F10A03138007AA435311B087C4300C4A001AA90D4C46C21F15030C8006800333E1B04C321541205828190E054224445437A8A3CD) (b 5 0x2A1C10A000826A445311188404611F10800031900000A50AA45343922300106844BCC4301684F70C97F4340B8642E112148582A1808A1913000624445437B69D4D))

def d_7_6_1 : Dead 20 G 7 6 t_7_6_1 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_2 : BinaryTree ℕ := (n 0x12222A28A8B73 (b 5 0x220896F085C22310E09904000823384611186E6C6A1251707423A2C0318B12905486A621616844C43E21C0622827ED98D00094D0000057FFDB28A00129ADBE2CA2444543ABAABED) (b 5 0x1400104D488A6223109887C4C110000000408000000220000000EAFDFEE4793860533D00111044BA043016851F66A8C4C00449E723046042823D109897FFE70CC824FFF9C332089BB5DCC244454515CF30D))

def d_7_6_2 : Dead 20 G 7 6 t_7_6_2 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_3 : BinaryTree ℕ := (n 0x1222321BD4598 (b 5 0x11884C43E260B99B7BB9D904484A4B46C0030BB7C598F4448704220027000CA000826A4453111884C43E2608C000000204000000103000000087336F773B2089094968D8006176F8B31E8890E0824445A37B61D4D) (b 5 0x5FFFE15027FFCE554A7221E001500000B800005F6F8B29E8850E0820004300021400104D488A6223109887C420000C679F6F723A3FFDB00220012814EC82242525A3600185DBE2CC7A224382180010A000824446437AB1D4D))

def d_7_6_3 : Dead 20 G 7 6 t_7_6_3 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_4 : BinaryTree ℕ := (n 0x122237A8A1378 (b 5 0x2000F000700031ED1904836180419000C7A4621209044241509848221108844221F0905384342351E023D610144FFFBCC24446F4DBAB12D) (b 5 0x5850006800315FE2105FB06C130C85908883DA320906C2C083C001C000C48008300041ED190483618041D2B0F6A86BDA320906C224446F5143EF8D))

def d_7_6_4 : Dead 20 G 7 6 t_7_6_4 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_5 : BinaryTree ℕ := (n 0x122237B61E178 (b 5 0x104836128000430E0000186B8F80CCC4046C0021F0012F807A120906C2F622FFF8930A00001AB8F80ACC4046C0021F0012FB464120D84500010C800005800002A000014AC780A24446F5164730D) (b 5 0x25E6001980008340047B860030BFA001A00067DA320906C34083120027000C9000824004C001D000CFB464120D870106CAC3285DAA30C000019B8F80ACC4042C0020D00109800824446F6C43EF0D))

def d_7_6_5 : Dead 20 G 7 6 t_7_6_5 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_6 : BinaryTree ℕ := (n 0x122247289D573 (b 5 0x1212919FFF6DC90200000008FFFB6003A4F691424284C4F5EDEE4810000000436F8B001DE800950E000650000031371F019988088C004200023000CF80097D831090483614090923080000187EBDBDC910000000750AE3E03B419101A300000C24446F9157EF0D) (b 5 0xB9B00187B464120D860106200A439FB20E001068008740045ED19048361180004316250018B8F80ACC4042C0020D0010980087C004BED190483613800043504FDB002127B4824448E513AB16D))

def d_7_6_6 : Dead 20 G 7 6 t_7_6_6 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_7 : BinaryTree ℕ := (n 0x12292A1BD44F0 (b 5 0x20000000002BC9CCDBDC93B199211C81B4C3E5D7257A00001A200089740006600020D0012424D4F9D0C1A131940011E80084C004BFFF380046400127FFCE0011900044DDB2DE045C05101A300000D100044B780032E001118008704C0062000003119C001B080082444A27844AF0D) (b 5 0x24380019800000CA00000626E3E03331011180084C0043E0025F68C8241B0A05424238CB0F80000880000003A400000020BCCDBDDD0C82242525A3600185DBE2CC7A224382180010A000826A4453111884C424525437A8A1ED))

def d_7_6_7 : Dead 20 G 7 6 t_7_6_7 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_8 : BinaryTree ℕ := (n 0x1254319BDB0EA (b 5 0x7000CA000826A4453111884C43E260A3FFF600204D488806000015CA2FFFFFFF525100A38420000000000B1FFFFFFF72516336B1BFFF4E64A9260CDAC62FFFCF85B851800000A00293C9C2DBDC95B1E8F91C82000001400517FFFFF6002B63849C5C9390004484A0030B46C000024BB7C5801024526F7557EF0D) (b 5 0x21F657184D4883FD95C6135223A5B8101D1FFED801093DA4CC7CA1309A911CCDC094EC82242525A3600185DBE2CC7A224382180010A000826A4453111884C43E260B99B7BB9D904484A4B46C0030BB7C598F4424A86337BAA44D))

def d_7_6_8 : Dead 20 G 7 6 t_7_6_8 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_9 : BinaryTree ℕ := (n 0x125437A89D57C (b 5 0x8442211E168702811910F8843411821B470C6D488415C42001990010D486A6223109887C4F067653D108484718DBDC8B7FFF8540A3E4714900000C24A86F472B1D4D) (b 5 0x29888C4262E0BC48E00063863408B8882E1151410842F02320018DC8C426110A850361C0A05024160C04C224A86F513AAFED))

def d_7_6_9 : Dead 20 G 7 6 t_7_6_9 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_10 : BinaryTree ℕ := (n 0x125437A8AF19A (b 5 0x2D101070C681191384544C083A3318E68E000624004180020E18D0361E0B84544B027AC18C001170C6811913845458083FE01C100D000624A86F513EEF0D) (b 5 0x4064380C3140022000C88009C0032400209C3B91900000A7FFCE57CA721C1B91500000A54774590A06C261609877D07C1C001C000C57F88417EC1B04C224A86F515E346D))

def d_7_6_10 : Dead 20 G 7 6 t_7_6_10 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_11 : BinaryTree ℕ := (n 0x125437B01E178 (b 5 0x28502322708A8A0C48C1E42FB97230A00001AB8F80ACC4046C0021F0012ED87A1408C894241609048361908A09422A22111044C424A86F563AA1ED) (b 5 0x1E18D0361E0B84544B02BAC1A30C90EC441281DAA30C000019B8F80ACC4042C0020D0010980087C004BC31A04644E115141889FFE04C38000061AE3E03331011B000824A86F6043EF0D))

def d_7_6_11 : Dead 20 G 7 6 t_7_6_11 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_12 : BinaryTree ℕ := (n 0x12543AA89E178 (b 5 0x204644E11514189F03C83FFF06E4880000003A8571F01DA0C880D18000063400225E6001980008340047B860030BFA001A00067863408C89C22A2A0418900120646BCE324002090013000624A86F754A6F0D) (b 5 0x171F01598808580041A002130010F80097863408C89C22A28311BFFC099E00014CC82242525013C8B921A00128010200000008FFFB600394002500205B7C58010F4004A870003280000189B8F80CCC40446002100011800624A8755143EF0D))

def d_7_6_12 : Dead 20 G 7 6 t_7_6_12 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_13 : BinaryTree ℕ := (n 0x1254563AA1F78 (b 5 0x5C05101A300000D100044B780032E001118008704C0062000003119C001B08008C00317360030E18D02322708A8A0106940041C0020D0010E8008B863408C89C22A22C09232085F4E5CC24A8A27243EF0D) (b 5 0x130010F80097863408C89C22A240BF89F03C8B19828008800000038FCF99B7B928800000000142000000000AC250AEE004FA00001A200089740006600020D0012424D4F9D0C1A131940011E80084C004BFFF380046400127FFCE001024A8AC755CEF0D))

def d_7_6_13 : Dead 20 G 7 6 t_7_6_13 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_14 : BinaryTree ℕ := (n 0x126F503AAF1B5 (b 5 0x36F71F79DA2A470450A00000627FFC33206E04F81E41FFF8372433C4000021400000CA0E0500000A5FFFFFFFC35204A0441FFFFFFFD24A04A04418E66DEEE0F5640011212800C2D1B0000092EDF160043D001121C000CC00000650000031371F0199880824B46F51516F0D) (b 5 0x204A04417BFFD23204A044117D9D23204FF0681191384F706811913845770881281105F48681281107F7F8841101E0F373FFF7988224DEA2563AB0ED))

def d_7_6_14 : Dead 20 G 7 6 t_7_6_14 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_15 : BinaryTree ℕ := (n 0x126F7548AF1B5 (b 5 0x14088321BFFFA48409408837FFFFFA4840940883DC1E4100024FFF80E1A10250220F70790400089B8D83868408F0C910007983BC664094088317FFA464094088224DEA2915E30ED) (b 5 0x6C5A4E4720FFFC9D2DBDC987FFFA0000000C2FFFF40046C5A4E47207FFC9D2DBDC99B199211C85FFEF7336F72617FFFA002362D2723902FF6980CA66AC4094088231FFFA47409408832127FFA48409408825A35FFFFFA4B40940882BB7C57FFA4A4094088224DEEAAFDE30ED))

def d_7_6_15 : Dead 20 G 7 6 t_7_6_15 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_16 : BinaryTree ℕ := (n 0x442937A8A8B78 (b 5 0x130010F80097DA320906C28150908E32C3E0000220000000E9000000082F336F77432089094968D8006176F8B31E8890E08600042800209A9114C44621310F8982340DE4E66DEE4DD8CC908E42E6F9399A8B930C7F400078016484475513AAF0D) (b 5 0x806C6648002CB19B58DF0FA73254978000000479399B800276332423903DEE66DEE4A2FFFF40046C5A4E47217C9D2DBDC95B199211C81EF7336F72517FFFA002362D2723907E4E96DEE4AD8CC908E477B99B7B924BE2000010EFE8006D8B49C8E46C7152EB927200089094006168D800004976F8B0021E800890E00066000003280000189B8F80C88526F515E330D))

def d_7_6_16 : Dead 20 G 7 6 t_7_6_16 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_17 : BinaryTree ℕ := (n 0x4454321BDB0EA (b 5 0x1400104D488A6223109887C4C17E800003A3A5B7BBA1904484A4B46C0030BB7C598F4448704300021400104D488A6223109887C4C1103000000050EC7092EB92866484480123FFDBE2C00A120EA003906C664800287C9CCAE801488966F51516F0D) (b 5 0x5409DD5E0A2800006C000029FFF3952429CA2000006500000311B7C598F4448704300021400104D488A622310808C23E274B6F2E3A508E33242391E664AE47B4DA8E33A5B7BB9D904484A4B46C0030BB7C598F4488A86437BAA44D))

def d_7_6_17 : Dead 20 G 7 6 t_7_6_17 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_18 : BinaryTree ℕ := (n 0x445437A8A1F8B (b 5 0x6078C600088003C001C000C6D862222013050301E320018DA8C4361608D8A028130A84C2414088643011A51A50AA20688A86F51391E0D) (b 5 0x200001600000AD476C511170C8EFD476180018EF611826190B211106D8622226120583C7800380018900106000836C311113090301E3180022DB0C44488A86F5143F62D))

def d_7_6_18 : Dead 20 G 7 6 t_7_6_18 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_19 : BinaryTree ℕ := (n 0x445437B81D578 (b 5 0x371F01598808580041A002130010F800976C311113090250001E61C000030D71F01998808D80043E0025DB0C4444C24098000798500000D5C7C0566202360010F800976C311113090288A86F563AB0ED) (b 5 0x2000001900000A3ED6DEE4880000003A8571F01DA0C880D18000063400225E6001980008340047B860030BFA001A000676C311113090341E3120027000C9000824004C001D000CED8622226120703C688A86F75472F0D))

def d_7_6_19 : Dead 20 G 7 6 t_7_6_19 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_20 : BinaryTree ℕ := (n 0x44543AA8A4578 (b 5 0x3000CF800976C3D0A04644E1508848241B0C85022021A1118840461E0C064380C3160021000CC000850004E00196030018500000C88A87549289D4D) (b 5 0x130902201E417F000316250018B8F80ACC4042C0020D0010980087C004BB6188889848138000F3504FDB002127B48D000002681000000047FFDB001D27B4850000026810000000436F8B001DE800950E000650000031371F0199880888A87551516F0D))

def d_7_6_20 : Dead 20 G 7 6 t_7_6_20 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_21 : BinaryTree ℕ := (n 0x44546C3AAE778 (b 5 0x3D0010980097FFE70008C80024FFF9C0023200089BB65BC08B80A2034600001A2000896F00065C002230010E09800C4000006233800361001180062E6C0061B6188889848180F1880290E7EC8380041A0021D00116D8688A8A27543F84D) (b 5 0x5A4847196060000105F4E66DEE4A2000000000518000000002BF4000000125F100000877F40035DB0C444502D0BD88444A80C43600228030019900000CC030000081F9F336F7251000000000284000000001584A15DC009F4000034400112E8000CC00041A0024849A9F3A18288A8D8755E316D))

def d_7_6_21 : Dead 20 G 7 6 t_7_6_21 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_22 : BinaryTree ℕ := (n 0x44643AA89D578 (b 5 0x3BFA001AED86222281685EC4222540621B0011401800CC800006E662A5D724E40011212800C2D1B0000092EDF160043D001121C000C88000061C00003280000189B8F80CCC40446002130010F800976C311113090288C66F513AB0ED) (b 5 0x13090281213A61FBF6F7243000000021E200000EEFE80063EDF220043D001121C000CC00000650000031371F019988088C004200023000CF80097D8310904836140909230800001BA5A394CA12E332423894A1FD0000000517C4000021DFD000C88CA6F513C2F0D))

def d_7_6_22 : Dead 20 G 7 6 t_7_6_22 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_23 : BinaryTree ℕ := (n 0x446F51301D58B (b 5 0x6000794F00000CFE80051AEFE03331011100084003260021F0012FB468136EAE3FE408908E08A1B7B8FF0F1523808777F40030800060020DB7C58010F4004287000310000019800000CA00000626E3E03331011180084C0043E0025DB0EC288DE8E513AB6ED) (b 5 0x684481098003160020D001078008C0032C0026000C6000940031C0022F68D0241E3C00189F691025DF8A5111C4A31FA0014403000C38000063F4002A20600186B8F80CCC40446002130010F800888DEA2603C2F0D))

def d_7_6_23 : Dead 20 G 7 6 t_7_6_23 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_24 : BinaryTree ℕ := (n 0x446F513C20778 (b 5 0x7000C80062DB76C6B0B0494479431111308F2462222810AE3904444C240BE10C422110A05026160898902C120984C288DEA2755E318D) (b 5 0x6000D2D56D8C2222816870810940033733E03331011180084C004201C0031188DB1B4281171105C2C120906C34083280021A001180067C0042001900011800688DEA27843EF0D))

def d_7_6_24 : Dead 20 G 7 6 t_7_6_24 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_25 : BinaryTree ℕ := (n 0x446F6031DD578 (b 5 0x4FB171DB20444502D0F702108800918180061C0000324000018DC3B8F9D0643247A00224380019800000CA00000614CEA3B64207422E21E0220CFF1083980FAC6111140B4317FF746111140B4288DEA2915E2F8D) (b 5 0x7000D0E1800CF4004901753B640888A05A1EE042110010A03000C3800006BFBAE3B644064232270B048241B0D020CA000838004500027000C98008380042200214060018800000C88DEC06C3AAF0D))

def d_7_6_25 : Dead 20 G 7 6 t_7_6_25 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_26 : BinaryTree ℕ := (n 0x4475513AAE778 (b 5 0x100010D00088C004200023000C7000820004120020C060018B00000C800005600000328000018700000CB018000082800000041000000022000000011000000075C950AE3B650888A05A1F3FFBA30888A05A19E0426000E0E2000C88DEEA80D7EF0D) (b 5 0x480B96DB20444502D0F702108800850180061C000035FDD770023200089094006D7B6EE004640011112800C80000514017B6E3ED5D098F200089094006110A0D800005BFAF6F71DB2B4281191385422120906C288EAA2755E2F8D))

def d_7_6_26 : Dead 20 G 7 6 t_7_6_26 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_27 : BinaryTree ℕ := (n 0x7454319BD4578 (b 5 0x500000000000318000000000019000000000000C40000000000061F27336F71DB33425C2B0E0CC908E022A40000000014BFFFFFFF6CAD0970AC2C199212484800000046D8DBDF7299430444502D08C7FFDD1C444502D0E1021280066E7C006C8002219C001B080088944EA7844AF0D) (b 5 0x130903E1B4908E32C0C00002238384975C9590004484A0030B46C000024BB7C58010F4004487000330000019400000C4DC7C0666202230010980087C004BC31A04644E1151205FC4F81E458CC1400440000001CB817E7CCDBDC9AF4A86F513AAF0D))

def d_7_6_27 : Dead 20 G 7 6 t_7_6_27 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_28 : BinaryTree ℕ := (n 0xA86F4C3AAF17C (b 5 0x13FA0018FF60300104FE8006BC319C8A0C4F81E4E96DE67284A0CC908E2528C00000000145FFFFFFF6CAD0970AC3CCDBDDC089C8002242500185A360000125DBE2C0087A00224380019100000C380000650000031371F019988088C004260021F0012ED8750C66F513AB84D) (b 5 0xBC2DD1A0007A131F327000F03470003408C89C22B9E4111130902F8A3D0970AC3FB7443B1180E29747128A800005E3F40035DB0CEC437E81E6EEAEFC3390908E1EA060000001150DE99513AAF0D))

def d_7_6_28 : Dead 20 G 7 6 t_7_6_28 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_29 : BinaryTree ℕ := (n 0xA86F6C3AAF187 (b 5 0x5FFFFFDD23425C2B0CFFFFFDD23425C2B0FF0210480089B8D5F6C8D0910E9057F8841CC07D63684B85618BFFBA3684B85614BFFBA3684B85617BFFBA3684B8550DEA2785E30ED) (b 5 0x5E06125D71DB33425C2B08C7FFDD1F425C2B0C849FFDD23425C2B0968D7FFFFDD2F425C2B0FF021048009F0180061C000032EDE8B71DB2B425C2B0F9FFDD1B425C2B0C86FFFDD234350DED8755E36AD))

def d_7_6_29 : Dead 20 G 7 6 t_7_6_29 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_30 : BinaryTree ℕ := (n 0xDEA2755E30FB1 (b 5 0xAEA1102502208EE03E91CB8487FFA462E10A80BFFE924B85AFFFFFA482E10A00BFFFFE92CB8431FFFFFFFA4B2E10C02FFFFFFFE935025022088FFFFFFFFFE2B4444502D0F702108800950180066C00003500600002320000001168DE75513AAF0D) (n 0xDEA2755E363B5 (b 2 0x684FCC7BD44EABC61F84D) (n 0xDEA2755E36BC2 (b 1 0x1BD44EABC6C784D) z)))

def d_7_6_30 : Dead 20 G 7 6 t_7_6_30 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C000842110842294BF, t_7_6_0), (0x1F003E007C000843F21084318C6, t_7_6_1), (0x1F003E007C1F0842117C4221084, t_7_6_2), (0x1F003E0084211004221084F8000, t_7_6_3), (0x1F003E00842110842F8421F94A5, t_7_6_4), (0x1F003E008421318C6DEF7BF8000, t_7_6_5), (0x1F003E0108422109F294A5F8000, t_7_6_6), (0x1F003FF0842121084318C6F8000, t_7_6_7), (0x1F07C00084210FC2110842F9084, t_7_6_8), (0x1F07C000842110842213E4F9084, t_7_6_9), (0x1F07C000842110BE22108427C84, t_7_6_10), (0x1F07C00084212108431BE6F8000, t_7_6_11), (0x1F07C001084218C7F21084F8000, t_7_6_12), (0x1F07C1F0842110842318C6F8000, t_7_6_13), (0x1F0842110842294A5F8000FFC1F, t_7_6_14), (0x80003E008421108422109FF8000, t_7_6_15), (0x3E006C00084211084221084F8000, t_7_6_16), (0x3E007C0008421108421085FF9084, t_7_6_17), (0x3E007C0008421108C221084F8000, t_7_6_18), (0x3E007C000843F0FC211084221084, t_7_6_19), (0x3E007C001084221084294A5FFC00, t_7_6_20), (0x3E007FE0084211084221084F8000, t_7_6_21), (0x3E0084210FC211084221084FFC00, t_7_6_22), (0x3E0084211084221084F8000F83FF, t_7_6_23), (0x3E00842110842318C637CC6F8000, t_7_6_24), (0x3E0084212108427C8437CC6F8000, t_7_6_25), (0x3E010842210842109F294A5F8000, t_7_6_26), (0x7C0007FE0084211084221084FFC00, t_7_6_27), (0x7C0008421108422109FF8000F801F, t_7_6_28), (0x7C1F07FE0084211084221084F8000, t_7_6_29), (0x84211084221084F8000FFC1FFFFE0, t_7_6_30)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 20 G 7 6 p.2 := (dcons d_7_6_0 (dcons d_7_6_1 (dcons d_7_6_2 (dcons d_7_6_3 (dcons d_7_6_4 (dcons d_7_6_5 (dcons d_7_6_6 (dcons d_7_6_7 (dcons d_7_6_8 (dcons d_7_6_9 (dcons d_7_6_10 (dcons d_7_6_11 (dcons d_7_6_12 (dcons d_7_6_13 (dcons d_7_6_14 (dcons d_7_6_15 (dcons d_7_6_16 (dcons d_7_6_17 (dcons d_7_6_18 (dcons d_7_6_19 (dcons d_7_6_20 (dcons d_7_6_21 (dcons d_7_6_22 (dcons d_7_6_23 (dcons d_7_6_24 (dcons d_7_6_25 (dcons d_7_6_26 (dcons d_7_6_27 (dcons d_7_6_28 (dcons d_7_6_29 (dcons d_7_6_30 dnil)))))))))))))))))))))))))))))))

noncomputable def a_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_6), (1, []), (2, [])]

noncomputable def b_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_7_7 (t : BinaryTree ℕ) (h1 : chunk 20 7 140 2 1 PR7 [0, 1] SN7 PX PY a_7_7 t = true)
    (h2 : chunk 20 7 140 2 0 PN7 [2] SN7 PX PY b_7_7 t = true) : Dead 20 G 7 7 t :=
  dead_of (n := 5) (k := 6) (PN := PN7) (S' := 140) (Ln := b_7_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_6_6 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_7_7_0 : BinaryTree ℕ := (n 0x8445437A8A1F78 (b 5 0x4000CF1C640260888882580000688908E32C0C000020ABE9CCDBDC97B199211C831D4F270B6F72698FFFD800002D400000CF1211C6D87B940042C00104D4891223CDB2D8E12535E7548E1C986BFFE80000162D1B0000092FFEE3E040881014AC000003001663A9FFFB00000D31FFFB000005A800001B63D23F810824445437A8B30E) (b 5 0x18FFFD800002D400000DB1E91FC083CDCDD8E5B702070CC00000027600000C64641B198491CD369B2D8E12BF3577C8E1E99806C660A00001A7C9CCDBDC78EC281770892A0B800D40F000008190F800000058F336F77002B200089094006168D8000049400000021B7C5800EF4004487000330000019400000C3800006AE3E02B3101118009088A86F5148AF0E))

def d_7_7_0 : Dead 20 G 7 7 t_7_7_0 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_1 : BinaryTree ℕ := (n 0x24145437B01D578 (b 5 0x13FFE398644F95C42B0D8CC14005B6C70992B9284A48128012DF1000008500000313FFF89AA332427505E6728008B46C0030BFFA91AA0479F9BB1C24BAF0E19921120049FFFFFFF6F8B0038483A800E7FFFFFFFFE9400EB60021FFFFFFF6FC800384800000EE00043FFE4E66DEE3C77548E1C986C5A1E0000165FFDC7C08AC202320010AC00000300162088526F513AAF0F) (b 5 0x18FFF6F8B002C483A800EB9BFFFFE9400CB600218FFFFFA5002ED8008B9BCCDBF6C00C1992000004A50010C799B7ED801633240000094A0023E6FFFEC0000309ED800C5800431FFF881E005A80000189ED800C580041DED26C6647F9A07FFFFCCE52B98B9BE4FAFB6E4C31FFFB000005A800001B63D23F81040000000015CC3F900000000060EA6C70992B9304A481280124828A87D513AAF0F))

def d_7_7_1 : Dead 20 G 7 7 t_7_7_1 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_2 : BinaryTree ℕ := (n 0x24442937A89E178 (b 5 0x104836140A848471961F000011000000074800000041799B7BBA1904484A4B46C0030BB7C59891D48600042800209A9114C46C21F1304FC9CCDBDC942000000000AD8CC908E479399B7B92573B99B7BB8018332422400931E66DEEE0058CC90890025737FFB7C580184870A86F7557EF0F) (b 5 0x106C66480028B19B58DFFFA7325492F26BB70005280000189ED800C380042DED26C6647F9A0BC9CCDC08149FFF100000A50000036C7A47F0207C9CCDC08145CCDBF6C00AA1204A0047BC4000021400000DB1E91FC08D8E125E204E40011212800C2D1B0000092EDF1600424750019800000CA00000626E3E03331011B00084888526F5143EF0F))

def d_7_7_2 : Dead 20 G 7 7 t_7_7_2 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_3 : BinaryTree ℕ := (n 0x244454321BDD522 (b 5 0x180010A000826A4453111884C43E260B99CA001ED1B000C2FFEA46A8123FFCA03216000826A448910818000012A876384975C94332422400910D8CC908E57930942B924483A800E41B1991FC0A20147087C9CCAE5C956C004AE66DFB60050CC90000025280084888806F513AAF0F) (b 5 0x2001294400000DFFEA45A8120000318FFD48B5021F6F913123A90C000850004135222988CC4611F10A000319CDDBDC8E7199211C8F3325723A4F6909284968D800617FF5235409CCDBDF4EC82242525A3600185DBE2CC4888A86437BAABEF))

def d_7_7_3 : Dead 20 G 7 7 t_7_7_3 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_4 : BinaryTree ℕ := (n 0x24445437A89B4EA (b 5 0xA90D4C42C2D089887C4280C480019000C80064003D521C488909486A4353111884C43E2C0618A90E244EEB2E510908E31B7B91700000A7FFCE524A722C00104D4884888A86F4BA8B30F) (b 5 0x204C2C1B0987422150B06026120904422110C8603A1D098743C1B0890B43611821CF00E2B864888A86F51381D4F))

def d_7_7_4 : Dead 20 G 7 7 t_7_7_4 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_5 : BinaryTree ℕ := (n 0x24445437A8A1FB1 (b 5 0x585C2C1409408C05A11015CD0FF807040340019F00DD84F54380018E18D022E220B8583E190B088C22A210BC08C80064888A86F513AEF0F) (b 5 0x6FA0F837EA3B0A000D00062C0047EC1B04C321A021940010C880838E319138582C263A3318E68E000624004180020F00DC2C181318C00116D864888A86F5143F84F))

def d_7_7_5 : Dead 20 G 7 7 t_7_7_5 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_6 : BinaryTree ℕ := (n 0x24445437AB21F78 (b 5 0x5DB0C444322509058281281284D8441321100311000644004E0019200104E1DC8C8000053FFE7292539160008706E456A3B62A064281B0985824888A86F516633AF) (b 5 0x20582812810A886C5A13210A03130006400327DD7230A124719F6DC8A35C7C0666202360010F800977C3908C89C2C114A12080010880085F72E461400003571F015988084888A86F56516F0F))

def d_7_7_6 : Dead 20 G 7 7 t_7_7_6 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_7 : BinaryTree ℕ := (n 0x24445437C3E5F78 (b 5 0x3DC300185FD000D00033C718C89C2C1A1318900120646BCE324002090013000740033E01B8583826328640030C000019B8F80ACC4042C0020D0010980087C004BB6188886444888A86F6C3AB30F) (b 5 0x23001080008C0033E0025E18D0232270A8443E190A05744611611107908006B0004401400308000019000000C8000051F6B6F72440000001D42B8F80ED0644068C000031A00112F3000C4888A86F87D7EF0F))

def d_7_7_7 : Dead 20 G 7 7 t_7_7_7 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_8 : BinaryTree ℕ := (n 0x24445451361D5B1 (b 5 0x18502C1F0C84A443622010B08503C9800320019BEEB91909238AE7B6EE6641121292809E45C9093DA424A1233FFEDB9207FFED801093DA424A1213FFEDB9205B7C58010F4004A870003280000189B8F80C4888A875515E330F) (b 5 0x119C001B08008C00317360030E38C644E160C098C4014873F641C0020D0010E8008B8E3E0D85C2C15C10E885FFE68C58940062E3E02B31010B000834004260021F0012F0C64888A8A26C3AB6AF))

def d_7_7_8 : Dead 20 G 7 7 t_7_7_8 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_9 : BinaryTree ℕ := (n 0x24445A379F544EA (b 5 0x280C0000220000000F000000071F9F336F7251000000000284000000001584A15DC009F4000034400112E8000CC00041A0024849A9F3A1834263280023D0010980097FFE70008C80024FFF9C0023200089BB65BC08B80A2034600001A2000896F00065C002230010E09800C4888A8A280C3EF0F) (b 5 0x100000000028C0000000015CCDBDDC009C8002242500185A360000125DBE2C0087A00224380019800000CA00000626E3E03331011180084C0043E0025E18D0232270B07C28150B208584481E458002200A0018400000C4888B46F47289D4F))

def d_7_7_9 : Dead 20 G 7 7 t_7_7_9 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_10 : BinaryTree ℕ := (n 0x24446F3EA89D587 (b 5 0xBC4000021400000C4FFFDE620A0484E98400000CA05F5EDEE4A1FFFFFFFF1517FFC40007A9400000C4FFFE26FFF88000F4A80000189FFF0CC81281105E05C180AA0790A0008A02800644000037FF79B7B925400000C4FFF8E62A12A4E90A00084888C66F512B1D4F) (b 5 0x5858232270B05025023D119085018820004300021400138006580C00614000030FDFB7B9212000000103000000086DF16003A075001A00000AC00000650000031371F01998808D80043E0025F50CC24888DE7D513AB16F))

def d_7_7_10 : Dead 20 G 7 7 t_7_7_10 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_11 : BinaryTree ℕ := (n 0x24446F51301E178 (b 5 0x687C38000853C00003371F015988088C004260021F0012FB464120D87C1B8F1CE4242387A86DEE3EF390548E08A1400000C5050000081EDF160043D0010A1C000C40000066000003280000189B8F80CCC40446002130010F80084888DE8E513C2F0F) (b 5 0x3000C680098003A0019F68C584C8C0034001AF68D02301E43E71B0484C7400320018F68D02201E41ED188060998600000C30000067FFEF290550003CD5C7C0566202230010980084888DEA26043EF0F))

def d_7_7_11 : Dead 20 G 7 7 t_7_7_11 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_12 : BinaryTree ℕ := (n 0x24446F513AB138B (b 5 0x204644E1608AED10A84F9031098442411090503C1508864221408854241A001D078E80063C004120020BF69204C64888DEA275506F0F) (b 5 0x3000D00066E67C0666202230010980083E5BC066620223001098008380042311C33204A0441CC0F23000C600088003E0019000C5B6F04C4140F06C3413DD18C89C24888DEA27562722F))

def d_7_7_12 : Dead 20 G 7 7 t_7_7_12 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_13 : BinaryTree ℕ := (n 0x24446F563A9E178 (b 5 0x1400001A00000A88000061C0000324000018DEE000010A00000614CEA3BA448503C1608F02910007983BC664094088317FFFC620A5FFE91903C1B0F8482CC1E4120020D0010680084888DEA287C8AF0F) (b 5 0x1C001380064C0041C002080010480083018006100000310000019100000C20000069F62E3B646850232250905824120D86810650004A001950011080088003260020E0010400084888DEAC753E6F0F))

def d_7_7_13 : Dead 20 G 7 7 t_7_7_13 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_14 : BinaryTree ℕ := (n 0x24446F7548AF189 (b 5 0x261907998000834004378600336001380063F0C006760022000E40ED4F0D081281106B03C84C0041C002080012FFFC06D910150A04644E1609048361A041940010700084888DEC075546F0F) (b 5 0x4FDB7700232000890940061404FB6E3ED5D098F20008909400610FFFB6E3ED5D098F200089094006A0D8000043FAF6F71E1A90250220E6079180063800410002540F0019400000D00500000820000000440000000220000000EB92A15C786A409408824888DEEAAFDE30EF))

def d_7_7_14 : Dead 20 G 7 7 t_7_7_14 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_15 : BinaryTree ℕ := (n 0x244A5437A89D578 (b 5 0x100000000000306C7092EB8F0D88128110463FFF48E81E08C088241A0F1B7001068008600046001A000CDCF800D900041F3800364001240ECB70D081281107483C838004100025FFF86002320008488944C07543EF0F) (b 5 0x6400105A481280125DBE2C008A8EA003280000189B8F80CCC4046C0021F0012F0C68119138583E140A859042A21092079150008800350140032000001900000A400000650180000440000001E0000000E48A4A86337A89D4F))

def d_7_7_15 : Dead 20 G 7 7 t_7_7_15 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_16 : BinaryTree ℕ := (n 0x24A86337B01D578 (b 5 0x13FFE399F31C8FFFFFF06E4AFFF2800004D80000189B8F80DA440428060000000006B0000000250032FFFFFF60000184F6C006600000004A0064FFFFFEC000031000000A000018BFFFFFB00000C1E4E6706E3C36204A0441D20F20E001380064003A81E0032400001A00000B40500000880000000440000001C541C0000001648A4B46F513AAF0F) (b 5 0x230010980087C004BC718C89C2F94E427FF837240BC4000021400000C4FFF866408C8A7C4F81E4302FFF83395100000001CA93FFE2000014A00000627FFC733E6393FFE1E0DC92A00000627FFC332068842C27C0F2280A0019100000C4950C86F3EA89D4F))

def d_7_7_16 : Dead 20 G 7 7 t_7_7_16 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_17 : BinaryTree ℕ := (n 0x24A86F512B1D4F9 (b 5 0x2000C8800864004F066B35390908E1EA09F60000105050000081EDF1600414750018800000CC00000650000031371F01998808D80043E0025E38C644E17CA720FFFC1B9212000000103000000086DF16003BD001101C000D0000056000003280000189B8F80C4950DE7D515E330F) (b 5 0x38582CE22A17C10C403800C300000618000033FFE195023229F12F71B09B4880890940066E3E02B31011180084C0043E0025E18D0232270B07C3211911B085444950DEA2563AA1EF))

def d_7_7_17 : Dead 20 G 7 7 t_7_7_17 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_18 : BinaryTree ℕ := (n 0x24A86F513AB23B5 (b 5 0x5FE0D023221DE723F90C426110904424140F067C86322A201D000C7800864004A0018D001058008340046001A000D71C632270950C9071C64950DEA2753E762F) (b 5 0x105983C8240041A0020D001058008C00340019B99F01B488083E5BC066620223001098008380042311C3320730E48C0032A0021000C5A3EE8C8130904C7DC92140F077A464950DEA27564774F))

def d_7_7_18 : Dead 20 G 7 7 t_7_7_18 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_19 : BinaryTree ℕ := (n 0x24A86F563AAF17C (b 5 0x140012800654004420022000C980083800410002090010603000C5000006800002A2000018700000C90000063808000040A6751DD224281E0B04781488003CC1DE332062FFFF0C980000640F06C24950DEA287DE330F) (b 5 0x2BC30019D80088003903B53C34170AB03C84C0042C0025FFF80DF21428119138583E1A041E40010B0008503C00620000032200001A7DCB8ED91A1408C89424160904824950DEAC755E30EF))

def d_7_7_19 : Dead 20 G 7 7 t_7_7_19 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_20 : BinaryTree ℕ := (n 0x24A8A2753E6E778 (b 5 0x481D96E1A348F485800415FFF0C004E40011212800C2809F6DC7DABA131E40011212800C21FFF6DC7DABA131E40011212800D41B0000087F5EDEE3C3520730E48C0032C0027C0F001A00A00001040000000880000000440000001D72542B8F0D481F3FFFC326191E99800084950DEEA87CBEF0F) (b 5 0x540F0019400000C21FFE0DC786B40940883DC1E410002540F0019400000C541BFFE0DC786D40E91C90B0009F03C006802800004100000002220000001179992975C786C408C7FFFE1D03C11815098DB800834004300023000D0006495144EA87C4AF0F))

def d_7_7_20 : Dead 20 G 7 7 t_7_7_20 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_21 : BinaryTree ℕ := (n 0x24DEA2755E363BE (b 5 0x18482A0004409FE0D023483BF87409408826FFFA46408FFFFE1902502208A81DFFE92503FC7249FFF01C34204A0441EE0F20800105013FFC070D681281107B83C849BD1CA275406F0F) (b 5 0x881014AC00000300167FFA9CCE500000E40000198D8000072000000000000038AC0000000017B199211C839BB9D8F0B6F72731FFFFF8371E3B6A470E4C35FFF400000B168D80000497FF71F02044080A56000001800B3FFD500000000074001580000000038E6EE799B7B8FC5C2A33242381EB63EAE66DEE3C768881C96A03000C35FFF400000B168D80000497FF71F02044080A56000001800B36586C24A669B97204C249BD44EABC6D770F))

def d_7_7_21 : Dead 20 G 7 7 t_7_7_21 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_22 : BinaryTree ℕ := (n 0x88525437A89E178 (b 5 0x888644E160A07C23223D1140A82480C4300021200110007C0032C0600332000018900000CB030000085000000040E7AB99B7B92E00000000014A000000000A9D600000000061A02000000000003D000AC000000001CFFF73CCDBDC78EEA91C3930B43C0000246C00000000169088A875513AAF0F) (b 5 0x2300109800838004E0019000C480083018006300000330000019200000D0000051C000032C0600002120000001100000000880000003A00000002280C000000142000000000A10000000005480000000029799B7BB801590004169204A004976F8B0022A3A800CA00000626E3E03331011B000910A4A86F5143EF0F))

def d_7_7_22 : Dead 20 G 7 7 t_7_7_22 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_23 : BinaryTree ℕ := (n 0x886E6F51301D578 (b 5 0xD8000000002CBFFB8F810220405800000000C0062C66484720FFFE9CCDBDC98400000000000C1E4E66DEE3C76548E1C986C5A1E0000165FFDC7C08110202C000000006003079399B7B8F1D8220725A80C0030D8B43C00002CBFFB8F8102204051E4E66DEEFB666850232270B048241B0D020CA000910A4DEA27557EF0F) (b 5 0x176F8B0021E800890E00066000003280000189B8F80CCC40446002130010F800978E319138582262248E22C0011005000CE8000065818000041FD399B7B928807FFFFFFFB5826260000000000060F27336F8B003106C6647F378182384052400058CC900069FFFD399B80030F9399B7B8F1D910DCDEA2755E362F))

def d_7_7_23 : Dead 20 G 7 7 t_7_7_23 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_24 : BinaryTree ℕ := (n 0x88A86437B01D578 (b 5 0x1371F01998808D80043E0025DB0C44432270B0503E11911E887442A2240621000104000850004E0019603001900000B0800006E66736F7248B46C000024BFFB8F8102204058E66DEFA005640011212800D1150B4A26C3AAF0F) (b 5 0x5DB0C44432270B05023021011E88404442220621000CC000850004E00196030018500000CA000006276F6F7247376F71DB25C66484712943CCDBDC7DAA169211C13497FF71F02044080BCCDBDF4009C80020B490250024BB7C580111150C86F7557EF0F))

def d_7_7_24 : Dead 20 G 7 7 t_7_7_24 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_25 : BinaryTree ℕ := (n 0x88A86F4CA89D578 (b 5 0x36F71F39CC864951D400650000031371F019988089C0041E0021F0012F1C640260898A0000000E4000000081FFEE3E040881016000030010FFDC7C071102029F6F910021E800890E00066000003280000189B8F80CCC4044600210001180071150DE755143EF0F) (b 5 0x2000015B8F80ACC40446002130010F800976C311113090228001E6400002971F01598808880042001930010F800978E31916850004CA80000580400003C0000001DFFFFF1CE72218000000440000001E0000000F1150DE9A513AAF0F))

def d_7_7_25 : Dead 20 G 7 7 t_7_7_25 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_26 : BinaryTree ℕ := (n 0x88A86F513A6F1C2 (b 5 0x171F01444080A201800618000032000014B8F80ACC4042C0020D0010980087C004BB6188889848128000F30800001900000A8000054000028800001AB8F80ACC40446002130010F800978E32616000994900000D1150DEA25A3AAF0F) (b 5 0x4000C800638E3261098880070003120024000D800620004A001D000C480098003A0019000C71C64C28131A000D8007C0031A0022000C48008278E420130604C71150DEA2753B2F0F))

def d_7_7_26 : Dead 20 G 7 7 t_7_7_26 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_27 : BinaryTree ℕ := (n 0x88A86F513AB0F98 (b 5 0x30477148211088442814098582618098582E110904C2414098542612090442211201208001080071150DEA27559AF0F) (b 5 0x5020CA00086800460019F001080064000460018C00110007C00320018B47DB1902813098FA90445BDE31110C8AF5876160F06C26140985F7471150DEA27561F62F))

def d_7_7_27 : Dead 20 G 7 7 t_7_7_27 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_28 : BinaryTree ℕ := (n 0x88A86F51516BF78 (b 5 0x35CCDB18A84E1A0990790D000897336C6111706C2E160A04C83C8C00041A002100010DCCF80D584041F53E035610108D4ED8DA1408B8882E160904831150DEA2785E30EF) (b 5 0x24000018DC3B8F9D0643247A00224380019800000CA00000614CEA3B642064281B09858261DF41F06FD47614001A000C580082810006500000333FFEB1844432270B05031150DEA2A2DE30EF))

def d_7_7_28 : Dead 20 G 7 7 t_7_7_28 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_29 : BinaryTree ℕ := (n 0x88A86F6C3A9E178 (b 5 0x4064232270B0502641E41C0022800138006C8004280C00310000019100000C20000069F62E3B640888644A120B0502641E4A001B600110006C8004400C0034000015100000D1150DEAC63BAAF0F) (b 5 0xE00001960300001050000000820000000440000000220000000EB92A15C76CA111184584E160A04983C900032001A401001AAF36D8C54270D04C83C990000067A002480BA9DB20C44C140990791E80091150DED87548AF0F))

def d_7_7_29 : Dead 20 G 7 7 t_7_7_29 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_30 : BinaryTree ℕ := (n 0x88A8A252B61D578 (b 5 0x640012012800D1FFEFDC7DAA491C133087FFDB71F6AD24704CCFFFF6DC76CAD0A04644E1508848241B0D020E0006400043400223001080008C0031C0020800104800830180062C000032000015800000D1150EAA2603AAF0F) (b 5 0x30502641E4600020D001080008F67C006C20023000E405CB6D91A12413050361A041940011E80084C0042C002090012FFFBE801190004484A0034FDB77002320008909400637B6EE004640011112800D115144A56CBAAF0F))

def d_7_7_30 : Dead 20 G 7 7 t_7_7_30 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_31 : BinaryTree ℕ := (n 0x88C86F513AA0378 (b 5 0x503C0000207FFD7B7B8F1D8542A91C0F32800001847FFFFC1B8ED9A222281687B810844004A80C0033600001A803000011900000008C03000000055E06125D71DB3044432270B050260141E620000037A00001A2000896DB6C6111706C3115144EA87DE330F) (b 5 0x140000002043DFB7B8ED96222110392D4060019B00000C24018000097EDEDEE3C35204645E120B30791180084000460018E00104000824004A80C0032800001A00A00001040000000880000000440000001D817B5B7B8F1D9C00000000000CA91C3930FFFFFAB71E3B0A051190DEA2755E312F))

def d_7_7_31 : Dead 20 G 7 7 t_7_7_31 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_32 : BinaryTree ℕ := (n 0x88DEA252BAAF1B1 (b 5 0x107483C838004100024E0F001B00000A9000006800002980B8371E3A900000000A147FFFFFFFB0A281770892A0B800D8000058FFF4AE3B655858232270B0502641E47A002320010A03000C4000006600000328000018700000D11BD1CA252BAAF0F) (b 5 0x385824120D868106500041C0020C0010E0009C003260020E00104000824004180C00308000018800000C880000610000034FB171DB20444502D0F702108800918180061C0000324000018DC3B8F0D111BD44A5755E36AF))

def d_7_7_32 : Dead 20 G 7 7 t_7_7_32 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_33 : BinaryTree ℕ := (n 0x88DEA275406F18B (b 5 0x190791B0009C0033E0020F8ADB18445F87242303C332049844120D078F08008C003180022000F80064003101701C741000000021800000010502EE112110010A03000D7FADC76C880A850311BD44C0755E362F) (b 5 0x6877DC721BFA1B04FBC62221913858279231111408576085421407D6328000018A04CFFFB068C00003140A7844896C36C6111661C90DCCED8C81D08C89C311BD44EA80DE322F))

def d_7_7_33 : Dead 20 G 7 7 t_7_7_33 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_34 : BinaryTree ℕ := (n 0x150C66F51301D578 (b 5 0x8FFFFF8371E1B50232270B07C34083C8002160011207800D60000068028000041000000022200000010800000008A0300000005080000000028400000000155817E7CCDBDC76CFD0970AC38332423808A900000000050DE4DBE125334DB3E000681409848311BD44EABC6C76AF) (b 5 0x1C8A7FFFFEE91A12E1587F81082400437FEEFC347F1E90805FFC070D52000000000A31211C3D447E76F71DB28EC421FFFFFFF8AB3B10880797E03000C38000067FFEEAE3C35170BF83C824004F80C003702FFF8371F8B180000000000183FFFFFFFFFA4C2E10FFFFFFFFFEB30A842A18CDEA2755E30F0))

def d_7_7_34 : Dead 20 G 7 7 t_7_7_34 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_7_35 : BinaryTree ℕ := (n 0x150DEA2755E30FB1 (b 4 0x385822BB442A10A0400193FFF48DE8000064BFFF331D895FFF14C76223FFD23480C000020B842A1BD44D8755E30F0) (b 3 0x4000F4264004E001E000E00062A1BD44EABC61F6B0))

def d_7_7_35 : Dead 20 G 7 7 t_7_7_35 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_7 : List (ℕ × BinaryTree ℕ) := [(0x40001F07C000842110BE221084F8000, t_7_7_0), (0x1F003A007C00084211084221084F8000, t_7_7_1), (0x1F003E0013E0084211084221084F8000, t_7_7_2), (0x1F003E007C00084211000010842294A5, t_7_7_3), (0x1F003E007C00084211084221084FFC84, t_7_7_4), (0x1F003E007C000842110842F9084F909F, t_7_7_5), (0x1F003E007C000842118C6321084F8C63, t_7_7_6), (0x1F003E007C000843F10842DEF7BF8000, t_7_7_7), (0x1F003E007C0010842213E4294A5F8000, t_7_7_8), (0x1F003E007C80084211084221084F8000, t_7_7_9), (0x1F003E0084210FC211084221084FFFE0, t_7_7_10), (0x1F003E0084211084221084D837BF8000, t_7_7_11), (0x1F003E00842110842294A52FCA5F8000, t_7_7_12), (0x1F003E00842117C4221084DEF7BF8000, t_7_7_13), (0x1F003E01084217C4218C6321084F8000, t_7_7_14), (0x1F003FF07C001084221084F7BDEF8000, t_7_7_15), (0x1F07C0008421087E110842DEF7BF8000, t_7_7_16), (0x1F07C00084211084221084213E4F9084, t_7_7_17), (0x1F07C000842110842294A5F8000F83FF, t_7_7_18), (0x1F07C000842121084294A5318C6F8000, t_7_7_19), (0x1F084210FC211084221084213E4F8000, t_7_7_20), (0x80003E007C000842110842F8000F9084, t_7_7_21), (0x3E0003FF084211084221084DEF7BF8000, t_7_7_22), (0x3E007C0007C1F0843F1084221084F8000, t_7_7_23), (0x3E007C00084210843F108422109FF8000, t_7_7_24), (0x3E007C00084211084210C4221084F8000, t_7_7_25), (0x3E007C00084211084221084EFFBDF8000, t_7_7_26), (0x3E007C0008421108422109FF8000F801F, t_7_7_27), (0x3E007C000842110BE217C4221084F8000, t_7_7_28), (0x3E007C000843F1084210BE221084F8000, t_7_7_29), (0x3E007C001084221084294A5F8000F8842, t_7_7_30), (0x3E0084210FC21100001084221084F8000, t_7_7_31), (0x3E0084211084217C4221084F8000F9084, t_7_7_32), (0x3E0084211084221084F8000F9084FFC84, t_7_7_33), (0x7C00084211084217C4221084F8000FFC1F, t_7_7_34), (0x7C00084211084221084F8000FFC1FFFFE0, t_7_7_35)]

theorem D_7_7 : ∀ p ∈ T_7_7, Dead 20 G 7 7 p.2 := (dcons d_7_7_0 (dcons d_7_7_1 (dcons d_7_7_2 (dcons d_7_7_3 (dcons d_7_7_4 (dcons d_7_7_5 (dcons d_7_7_6 (dcons d_7_7_7 (dcons d_7_7_8 (dcons d_7_7_9 (dcons d_7_7_10 (dcons d_7_7_11 (dcons d_7_7_12 (dcons d_7_7_13 (dcons d_7_7_14 (dcons d_7_7_15 (dcons d_7_7_16 (dcons d_7_7_17 (dcons d_7_7_18 (dcons d_7_7_19 (dcons d_7_7_20 (dcons d_7_7_21 (dcons d_7_7_22 (dcons d_7_7_23 (dcons d_7_7_24 (dcons d_7_7_25 (dcons d_7_7_26 (dcons d_7_7_27 (dcons d_7_7_28 (dcons d_7_7_29 (dcons d_7_7_30 (dcons d_7_7_31 (dcons d_7_7_32 (dcons d_7_7_33 (dcons d_7_7_34 (dcons d_7_7_35 dnil))))))))))))))))))))))))))))))))))))

noncomputable def a_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_4), (1, T_7_5), (2, T_7_5), (3, T_7_6)]

noncomputable def b_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_5), (3, T_7_6)]

theorem u_8_5 (t : BinaryTree ℕ) (h1 : chunk 20 5 100 5 1 PR5 [0, 1] SN5 PX PY a_8_5 t = true)
    (h2 : chunk 20 5 100 5 0 PN5 [2] SN5 PX PY b_8_5 t = true) : Dead 20 G 8 5 t :=
  dead_of (n := 3) (k := 7) (PN := PN5) (S' := 100) (Ln := b_8_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_7_4 (qcons D_7_5 (qcons D_7_5 (qcons D_7_6 qnil)))) (qcons D_7_5 (qcons D_7_6 qnil))

noncomputable def t_8_5_0 : BinaryTree ℕ := (n 0x2237A89E178 (b 2 0xC8000BF6002C4D48925437A8B30A) (n 0x223AA89D578 (b 1 0x446F603AAF0B) z))

def d_8_5_0 : Dead 20 G 8 5 t_8_5_0 := u_8_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_5 : List (ℕ × BinaryTree ℕ) := [(0x3E00843F1084221084F8000, t_8_5_0)]

theorem D_8_5 : ∀ p ∈ T_8_5, Dead 20 G 8 5 p.2 := (dcons d_8_5_0 dnil)

noncomputable def a_8_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_5), (1, T_7_6), (2, T_7_6), (3, T_7_7)]

noncomputable def b_8_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_6), (3, T_7_7)]

theorem u_8_6 (t : BinaryTree ℕ) (h1 : chunk 20 6 120 4 1 PR6 [0, 1] SN6 PX PY a_8_6 t = true)
    (h2 : chunk 20 6 120 4 0 PN6 [2] SN6 PX PY b_8_6 t = true) : Dead 20 G 8 6 t :=
  dead_of (n := 4) (k := 7) (PN := PN6) (S' := 120) (Ln := b_8_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_7_5 (qcons D_7_6 (qcons D_7_6 (qcons D_7_7 qnil)))) (qcons D_7_6 (qcons D_7_7 qnil))

noncomputable def t_8_6_0 : BinaryTree ℕ := (n 0x122237BAABF78 (b 5 0x24380019800000CA00000626E3E03331011180084C0043E0025F68C8241B0A848491961F000011000000074800000041799B7BBA1904484A4B46C0030BB7C598F4448704300021400104D488A6223109887C424445437A89E0D) (b 5 0xA8CC908E07AD799B7BB801590004484A0030B46C000024BB7C58010F4004487000330000019400000C4DC7C0666202230010980087C004BC31A04644E11514189F03C8B1982800880000003957CF99B7B92F633242390DB1C24BAE4AC8002242500185A36000012244475513AAF0D))

def d_8_6_0 : Dead 20 G 8 6 t_8_6_0 := u_8_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_8_6_1 : BinaryTree ℕ := (n 0x446F513A9E178 (b 5 0x3600001A803000011900000008C030000000577336F77002B200089094006168D800004976F8B0021E800890E00066000003280000189B8F80CCC40446002130010F800976C311113090369213A65818000042800000020ABD5CCDBDC97B199211C831B9D8E1253356A04A0424DEA2755E312D) (n 0xA86F513AAF17C (b 3 0x4800000000298FAB99B7B8ED9A222281687B810888DEA275406F0D) (b 2 0x684B8550DEA2755E30ED)))

def d_8_6_1 : Dead 20 G 8 6 t_8_6_1 := u_8_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_6 : List (ℕ × BinaryTree ℕ) := [(0x1F084211084221084F8000F83E0, t_8_6_0), (0x7C00084211084221084F8000FFFE0, t_8_6_1)]

theorem D_8_6 : ∀ p ∈ T_8_6, Dead 20 G 8 6 p.2 := (dcons d_8_6_0 (dcons d_8_6_1 dnil))

noncomputable def a_8_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_6), (1, T_7_7), (2, T_7_7), (3, [])]

noncomputable def b_8_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_7), (3, [])]

theorem u_8_7 (t : BinaryTree ℕ) (h1 : chunk 20 7 140 3 1 PR7 [0, 1] SN7 PX PY a_8_7 t = true)
    (h2 : chunk 20 7 140 3 0 PN7 [2] SN7 PX PY b_8_7 t = true) : Dead 20 G 8 7 t :=
  dead_of (n := 5) (k := 7) (PN := PN7) (S' := 140) (Ln := b_8_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_7_6 (qcons D_7_7 (qcons D_7_7 (qcons dnil qnil)))) (qcons D_7_7 (qcons dnil qnil))

noncomputable def t_8_7_0 : BinaryTree ℕ := (n 0x244454321BD44EA (b 5 0x240000002073D5CCDBDC97B199211C87F27336F7256C664847213C9CCDBDC95B199211C8F27336F724EC664847207F53C9CCDBDC9A64000000000BD8CC908E43E6F9399B7B930C80000000017B199211C87CDF27336F726190000000002F633242390279F9BE4E66DEE4F32000000000006990000000002F633242390F9B9BE4E66DEE4E32000000000006990000000002F63324239079B9BE4E66DEE4E32000000000006990000000002F633242390824445437A89D4E) (b 5 0x230010980087C004BB61E850232270B048241B0C84504342231098B830190E030C6000860004280027000CB01800C48000064400003100000194060000104888A86537A89D4F))

def d_8_7_0 : Dead 20 G 8 7 t_8_7_0 := u_8_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_8_7_1 : BinaryTree ℕ := (n 0x24446F513AAF17C (b 5 0x140010D00088C004260020E00104000824004180C00318000019800000CA0000061C000032C06000021200000011100000008400000004501800000028400000000142000000000A900000000052F336F77002B200089094006168D800004976F8B0021E800890E00066000003280000189B8F80C4888A86F515E330F) (b 5 0x230010980083800410002090010603000C6000006600000328000018700000CB0180000848000000444000000210000000114060000000A1000000000508000000002A40000000014740C000000000D10000000000006D00000000000308000000000019BC9CCDBDC76CCD0A04644E160904824888DEA2755E30EF))

def d_8_7_1 : Dead 20 G 8 7 t_8_7_1 := u_8_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_8_7_2 : BinaryTree ℕ := (n 0x88A86F513A9E178 (b 5 0x18000019800000CA0000061C000032C06000021200000011100000008400000004501800000028400000000142000000000A900000000051D03000000000344000000000001B400000000000C20000000000062007000000000003C400000000000001E200000000000000F39BE4E66DEE3B676850232270B048241B0D020CA00084950DEA27557EF0F) (n 0x88A86F513AAF1C2 (b 4 0x204644E1609048361A041940010D00088C004260020E0010400091150DEA2753E6F0F) z))

def d_8_7_2 : Dead 20 G 8 7 t_8_7_2 := u_8_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_7 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C000842110842DEF7BF8000, t_8_7_0), (0x1F07C00084211084221084DEF7BF8000, t_8_7_1), (0x3E007C00084211084221084F8000FFFE0, t_8_7_2)]

theorem D_8_7 : ∀ p ∈ T_8_7, Dead 20 G 8 7 p.2 := (dcons d_8_7_0 (dcons d_8_7_1 (dcons d_8_7_2 dnil)))

noncomputable def a_8_8 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_7), (1, []), (2, [])]

noncomputable def b_8_8 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_8_8 (t : BinaryTree ℕ) (h1 : chunk 20 8 160 2 1 PR8 [0, 1] SN8 PX PY a_8_8 t = true)
    (h2 : chunk 20 8 160 2 0 PN8 [2] SN8 PX PY b_8_8 t = true) : Dead 20 G 8 8 t :=
  dead_of (n := 6) (k := 7) (PN := PN8) (S' := 160) (Ln := b_8_8) h1 (.inr h2) rfl rfl hSN8 hPX hPY hcov hPR8 hPN8 (by decide) (by decide) (qcons D_7_7 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_8_8_0 : BinaryTree ℕ := (n 0x4888A86F513AAF17C (b 5 0x140010D00088C004260020E00104000824004180C00318000019800000CA0000061C000032C06000021200000011100000008400000004501800000028400000000142000000000A900000000051D03000000000344000000000001B400000000000C20000000000062007000000000003C400000000000001E200000000000000F28040000000000000888000000000000000460000000000000002104888A86F513AAF10) (n 0x4888A86F513AAF1C2 (b 3 0x204644E16090482911150DEA2755E30F1) z))

def d_8_8_0 : Dead 20 G 8 8 t_8_8_0 := u_8_8 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_8 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C00084211084221084F8000FFFE0, t_8_8_0)]

theorem D_8_8 : ∀ p ∈ T_8_8, Dead 20 G 8 8 p.2 := (dcons d_8_8_0 dnil)

noncomputable def a_9_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_8_5), (1, T_8_6), (2, T_8_6), (3, T_8_7)]

noncomputable def b_9_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_8_6), (3, T_8_7)]

theorem u_9_6 (t : BinaryTree ℕ) (h1 : chunk 20 6 120 5 1 PR6 [0, 1] SN6 PX PY a_9_6 t = true)
    (h2 : chunk 20 6 120 5 0 PN6 [2] SN6 PX PY b_9_6 t = true) : Dead 20 G 9 6 t :=
  dead_of (n := 4) (k := 8) (PN := PN6) (S' := 120) (Ln := b_9_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_8_5 (qcons D_8_6 (qcons D_8_6 (qcons D_8_7 qnil)))) (qcons D_8_6 (qcons D_8_7 qnil))

noncomputable def t_9_6_0 : BinaryTree ℕ := (n 0x445437A89D578 (b 2 0x190000000002F63324239024445437A89D4D) z)

def d_9_6_0 : Dead 20 G 9 6 t_9_6_0 := u_9_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_9_6 : List (ℕ × BinaryTree ℕ) := [(0x3E007C00084211084221084F8000, t_9_6_0)]

theorem D_9_6 : ∀ p ∈ T_9_6, Dead 20 G 9 6 p.2 := (dcons d_9_6_0 dnil)

noncomputable def a_9_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_8_6), (1, T_8_7), (2, T_8_7), (3, T_8_8)]

noncomputable def b_9_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_8_7), (3, T_8_8)]

theorem u_9_7 (t : BinaryTree ℕ) (h1 : chunk 20 7 140 4 1 PR7 [0, 1] SN7 PX PY a_9_7 t = true)
    (h2 : chunk 20 7 140 4 0 PN7 [2] SN7 PX PY b_9_7 t = true) : Dead 20 G 9 7 t :=
  dead_of (n := 5) (k := 8) (PN := PN7) (S' := 140) (Ln := b_9_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_8_6 (qcons D_8_7 (qcons D_8_7 (qcons D_8_8 qnil)))) (qcons D_8_7 (qcons D_8_8 qnil))

noncomputable def t_9_7_0 : BinaryTree ℕ := (b 1 0x4888A86F513AAF0F)

def d_9_7_0 : Dead 20 G 9 7 t_9_7_0 := u_9_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_9_7 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C00084211084221084F8000, t_9_7_0)]

theorem D_9_7 : ∀ p ∈ T_9_7, Dead 20 G 9 7 p.2 := (dcons d_9_7_0 dnil)

def L : List ℕ := [1015808, 135300, 67650, 33825, 31744, 992, 31]

def W : List (ℕ × ℕ) := [(3, 1), (8, 5), (8, 7), (0, 5), (12, 17), (2, 17), (3, 13), (6, 11), (8, 18)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], [], T_9_6, T_9_7]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 20 G 9 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_9_6 (tcons D_9_7 tnil))))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 20 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 20 ∧ p.2 < 20 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

def hr : ∀ S ∈ L.sublists, rok 20 W TT S = true := by decide +kernel

end c1

namespace c2

def WT : List ℕ := [0xDDD0DD00333022F022200FF00FE00FD00F200F100F000EF00EE00E000DF00DD00D0003F0030002F002200210020001F00110010000F000E000D000200010000, 0x20F0202F2020200F20001FF11DD111FF11F311F111D1113F1131111F11131111110110FF10F110F01021101F10111010100F100110000FFF0FF00FDF0F0F0F00, 0xDDD0DD0DDD00CCCCCCC033FF33F3333F33333232322F3223322231F13131311130FF30F03030300022FF22F2223F2232222F222E222322222220220F220220FF, 0xF1F1F11FF111F0FFF0F2F0F1F0F0F0E0F0D0F030F02FF022F020F011F010F00FF002F001F000EEFEEEEEEEE0EE2EEE0EEE00E22EE00EDDFDDDF0DDDFDDDDDDD1, 0xFFF2FFF1FFF0FFDFFFD0FF2FFF22FF1FFF11FF0FFF00FDDDFDD0FCCCF33FF333F2FFF2F2F22FF222F1FF]

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih q => bif Nat.beq q 0 then x else ih (Nat.sub q 1)) l

noncomputable def wt (r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (nth WT (Nat.div r 32)) (Nat.mul 16 (Nat.mod r 32))) 65536

noncomputable def cd (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x => bif Nat.beq x 0 then 0 else
    fc (Nat.mod x 256) fun r => fc (Nat.div x 256) fun y => Nat.add (Nat.mul (ih y) 65536) (wt r)) f

noncomputable def bt (d : ℕ) : (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ :=
  Nat.rec (motive := fun _ => (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ)
    (fun k x y => k .nil x y) (fun _ ih k => ih fun l x y =>
      fc (Nat.mul 4 (Nat.mod x 32)) fun a => fc (Nat.shiftRight x 5) fun x =>
        fc (Nat.add y (Nat.mod x (Nat.pow 2 a))) fun y => fc (Nat.shiftRight x a) fun x =>
          ih (fun r x z => k (.node (cd 6 y) l r) x z) x y) d

noncomputable def b (d x : ℕ) : BinaryTree ℕ := bt d (fun t _ _ => t) x 0

def z : BinaryTree ℕ := .nil

noncomputable def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node (cd 6 c) l r

def G : ℕ := 4830

def PX : List ℕ := [1, 2, 3, 4, 6, 7, 9, 12]

def PY : List ℕ := [0, 5, 8, 10, 11, 13, 14, 15]

theorem hPX : ∀ x ∈ PX, x < 16 ∧ G.testBit x = true := by decide +kernel

theorem hPY : ∀ x ∈ PY, x < 16 ∧ G.testBit x = false := by decide +kernel

theorem hcov : ∀ x < 16, x ∈ PX ∨ x ∈ PY := by decide +kernel

theorem hG : G < 2 ^ 16 ∧ ¬ (G = 0 ∨ G = 2 ^ 16 - 1) := by decide +kernel

def PR2 : List (ℕ × ℕ) := [(0, 1)]

def PN2 : List (ℕ × ℕ) := [(0, 1), (1, 0)]

def SN2 : List ℕ := [0, 1]

theorem hSN2 : SN2 = List.range 2 := by decide +kernel

theorem hPR2 : ∀ v < 2, ∀ u < v, ∃ p < PR2.length, PR2.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN2 : ∀ u < 2, ∃ p < PN2.length, ∃ v < 2, u ≠ v ∧ PN2.getD p (0, 0) = (u, v) := by decide +kernel

def PR3 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

def PN3 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

def SN3 : List ℕ := [0, 1, 2]

theorem hSN3 : SN3 = List.range 3 := by decide +kernel

theorem hPR3 : ∀ v < 3, ∀ u < v, ∃ p < PR3.length, PR3.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN3 : ∀ u < 3, ∃ p < PN3.length, ∃ v < 3, u ≠ v ∧ PN3.getD p (0, 0) = (u, v) := by decide +kernel

def PR4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def PN4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

def SN4 : List ℕ := [0, 1, 2, 3]

theorem hSN4 : SN4 = List.range 4 := by decide +kernel

theorem hPR4 : ∀ v < 4, ∀ u < v, ∃ p < PR4.length, PR4.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN4 : ∀ u < 4, ∃ p < PN4.length, ∃ v < 4, u ≠ v ∧ PN4.getD p (0, 0) = (u, v) := by decide +kernel

def PR5 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def PN5 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

def SN5 : List ℕ := [0, 1, 2, 3, 4]

theorem hSN5 : SN5 = List.range 5 := by decide +kernel

theorem hPR5 : ∀ v < 5, ∀ u < v, ∃ p < PR5.length, PR5.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN5 : ∀ u < 5, ∃ p < PN5.length, ∃ v < 5, u ≠ v ∧ PN5.getD p (0, 0) = (u, v) := by decide +kernel

def PR6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def PN6 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

def SN6 : List ℕ := [0, 1, 2, 3, 4, 5]

theorem hSN6 : SN6 = List.range 6 := by decide +kernel

theorem hPR6 : ∀ v < 6, ∀ u < v, ∃ p < PR6.length, PR6.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN6 : ∀ u < 6, ∃ p < PN6.length, ∃ v < 6, u ≠ v ∧ PN6.getD p (0, 0) = (u, v) := by decide +kernel

noncomputable def a_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, []), (3, [])]

noncomputable def b_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, []), (3, [])]

theorem u_3_2 (t : BinaryTree ℕ) (h1 : chunk 16 2 32 3 1 PR2 [0, 1] SN2 PX PY a_3_2 t = true)
    (h2 : chunk 16 2 32 3 0 PN2 [2] SN2 PX PY b_3_2 t = true) : Dead 16 G 3 2 t :=
  dead_of (n := 0) (k := 2) (PN := PN2) (S' := 32) (Ln := b_3_2) h1 (.inr h2) rfl rfl hSN2 hPX hPY hcov hPR2 hPN2 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil (qcons dnil qnil)))) (qcons dnil (qcons dnil qnil))

noncomputable def t_3_2_0 : BinaryTree ℕ := (n 0x6679 (b 1 0x72F24) z)

def d_3_2_0 : Dead 16 G 3 2 t_3_2_0 := u_3_2 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_2 : List (ℕ × BinaryTree ℕ) := [(0xE22EF0F0, t_3_2_0)]

theorem D_3_2 : ∀ p ∈ T_3_2, Dead 16 G 3 2 p.2 := (dcons d_3_2_0 dnil)

noncomputable def a_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_3_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 2 1 PR3 [0, 1] SN3 PX PY a_3_3 t = true)
    (h2 : chunk 16 3 48 2 0 PN3 [2] SN3 PX PY b_3_3 t = true) : Dead 16 G 3 3 t :=
  dead_of (n := 1) (k := 2) (PN := PN3) (S' := 48) (Ln := b_3_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_3_3_0 : BinaryTree ℕ := (n 0x474E52 (b 2 0x7FFD93F04885696DA6) z)

def d_3_3_0 : Dead 16 G 3 3 t_3_3_0 := u_3_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_3 : List (ℕ × BinaryTree ℕ) := [(0x222F30F031F1, t_3_3_0)]

theorem D_3_3 : ∀ p ∈ T_3_3, Dead 16 G 3 3 p.2 := (dcons d_3_3_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_2), (1, T_3_3), (2, T_3_3), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_3_3), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 16 3 48 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 16 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 48) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons D_3_2 (qcons D_3_3 (qcons D_3_3 (qcons dnil qnil)))) (qcons D_3_3 (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (b 4 0x138A049A88400B395E6540959511C2865B3985261527FF811737ECAA92005300092C650614B40082A72DA6)

def d_4_3_0 : Dead 16 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0xEEEEF0F0F22F, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 16 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_3), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 147 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 16 4 147 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 16 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 147) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_3_3 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x21364447 (n 0x1536466D (b 5 0xE57F94643C83256410EA08BFC30BFFE041001028FFFA17FFE884000C5FFFA240A9D97EF5C8BE83C431C72EFDE9C7FFF400E9E3BC007170022138F75324A2302051D0022687B14A4D8860BA6510FFFD10443818CA366CF27) (b 5 0xDA6116000664004109B88440C83FF798A7320927FE6FC18C82087D1BE18710FAEB370A8C5FC48615FD062B130CFFF40B01C6C53EDEEDA3AFFF9944393B3F061F18043750210C3079F5D852FFF92E8D8C648482A6C8E988)) (n 0x305F7981 (b 5 0x8446820A280C42D1F12B048EC007400340018800EC846213E41977FD170847217011A7FEA96337DCA341247001977757B9C40C9814FC00085C0AFFFA1480BF0AB6985F67320800310899049CC000030E426C8EDA8) (n 0x3647797D (b 5 0x4818CBBC6C1809018E8006E00310018800C4007A0032E0002D800D400640035110C28817A17F40082060053F7DC0038D11137B378B2003110020DE627B1C404640034060128FFFF94500000C60BEF3048) (n 0x476B7982 (b 4 0x1860414780800C24004302F1003F800EC8869FFF7D47702D8F038EB7FFD9F83024A27FFEE63F3FE2904C26C8EF2FE8) (b 1 0xD6F303048)))))

def d_4_4_0 : Dead 16 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0xEEEEF0F0F222F22F, t_4_4_0)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 16 G 4 4 p.2 := (dcons d_4_4_0 dnil)

noncomputable def a_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_4_3), (2, T_4_3), (3, T_4_4)]

noncomputable def b_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_3), (3, T_4_4)]

theorem u_5_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 4 1 PR3 [0, 1] SN3 PX PY a_5_3 t = true)
    (h2 : chunk 16 3 48 4 0 PN3 [2] SN3 PX PY b_5_3 t = true) : Dead 16 G 5 3 t :=
  dead_of (n := 1) (k := 4) (PN := PN3) (S' := 48) (Ln := b_5_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_4_3 (qcons D_4_3 (qcons D_4_4 qnil)))) (qcons D_4_3 (qcons D_4_4 qnil))

noncomputable def t_5_3_0 : BinaryTree ℕ := (n 0x364779 (b 1 0x60F3046) z)

def d_5_3_0 : Dead 16 G 5 3 t_5_3_0 := u_5_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_3 : List (ℕ × BinaryTree ℕ) := [(0x11F1222FF0F0, t_5_3_0)]

theorem D_5_3 : ∀ p ∈ T_5_3, Dead 16 G 5 3 p.2 := (dcons d_5_3_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 138 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 16 4 138 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 16 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 138) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0x15586B6D (n 0x15266D82 (b 5 0x7FF81040048A224845C519189C26002252FFDA290000170F47F61555E727110837800EC887BD9BC51A00217E8D71FE8A212FC1984ACAC87C83625197FEF14C3FFE04B0E392AE18C80020AA3E60F27) (b 5 0x7A08C30630004E5002103001688400A7ADD65E1518BFA10C0030A59BD65BFA190503A2A3F4160500065E83C09800E45465D631FA1904C2212116F8BFC0082A5E8EDA8)) (n 0x30384479 (b 5 0x1E6FC17AC2FD8C4060036711426033AF5EB7A1C850A3B8E242100030038FFFE861CBF46DD7B1EE79089FB9384030A5E8390AE577963FC621F081C867DC62000490D018014C50B0A4000053F0E8D73E26CF59B00854A2ABED6DA8) (n 0x36447992 (b 5 0x4818CA4009806005402000038DE61739C404A023902FF2884BDBD8B2123C090929017714484DFFDC51217E8013FDBB8B2110A0641064A0041001968779602818F4192889141030A607E8EDA8) (n 0x476B6D8B (b 3 0x17FFE801C500000DC2005DC712111061040066C8E94DA8) z))))

def d_5_4_0 : Dead 16 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0x222FEEEEF000FF0F, t_5_4_0)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 16 G 5 4 p.2 := (dcons d_5_4_0 dnil)

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 16 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 16 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0x515305F79 (n 0x51521446B (b 5 0x2E18C804342308FCEB9579062022003528FCEB957B0701C43196B5C5E9C509C00C5FFC01872F418E80107FFE830E7F40BE875D6F62F9F6010520C307C480055FFF42FFFCF1862074008BC5E851D0020FFFCFE86257FFD0A22A608EF29) (b 5 0x1800E41863F43FD14847E87E42C08844221108848221251087505FE0042000C2FFF810C0010BFFF44200062FFFD104005CBBCE32010D088180CAA2A4460889)) (n 0x515367981 (b 5 0x17C0DC362A3F411060F00077E83909018FE84412088442422DF1710010740083FFE85608FFFD170BC084103300197C0DC2C023110820810D02A2A60C2E69) (b 5 0x40442DFFEE550E382983001440000A5D3D7AE75FFF42FD0006197FFCCA21C4CAF831860015C0820A618319FCF431860CBEFD0A2023509030FD05811400278084407E821001E8606171BB08A2A6CFB029)))

def d_5_5_0 : Dead 16 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x530477982 (n 0x530364779 (b 5 0x78E57898C38D448F815FFF42BFCFFF71C48460000007C0AE57614D3D89413717030C7FEF30CE6A1044EBD8FD3984C307BF5D85C1418D0010BC466190AE3F794C006300A4308CFE90C2A34608EF29) (b 5 0x170410400659BDE5909790C824110A84C2BEE31215800E8006A003B22196D8CC220C32DCE429148716023ADEC5230A2605417C4A611CAF828C04128006A606CAEF29)) (n 0x53644797D (b 5 0x4818CBB862170B8480C7400380019000F400660035030C28FFFA1480000A80A000071BCC2EE3B04822120119800D80C00A23FFEC6A0D00001740000B81C3BFA1D000CB77B8AA608EF3169) (b 5 0x60A14947FFB7A35D2C00005E4E5FC00416EFA148C3082C2E00008104FA06004AFFFA14B43132BB934130BF62890843CFE0C81D0E0428900108006A0C0A1878D6D0E23C050F02FD8A24216FFF8317FFB144845E7DC58090482A6C88F2FE9)))

def d_5_5_1 : Dead 16 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x151A307D81 (n 0x151A243061 (b 5 0x18001947FF5CA800005C3D1EB5C6198509C00DFFC60061D0020FFFE801C403AF70012284E006FFEBD90040A1380187FFFF8C0123A004FFFFE30040E80108000000013F60000008E9EBD6E2409086C0008311C4E00530000296B761705062E004300197A0D8382A6088E69) (b 5 0x1800E40065F0370D8A8FD044183C001D800FC4461909018FD04A110884424110884845BE2FF0023000014C0000BFFE04100122F138D70C62A34486102A)) (n 0x1524304458 (b 5 0x6038C7F465FFDD9C7C096D8D2C4240641FFC4C23930A93FF67B0C4C284200000039800F05098A61107FFD73E1E8EC2DABCD4042851A0000317F8017D046183180026F176170506340042F41980061480000A2A346288DAA) (b 5 0x8A01801C7FFF400E40005E871FFFD003FD0186197FFD0B8585EE626140031930A97FFFFC0DC002055FFF42F6000718505BFFD452DB1A58B00C67E7DA5E1318DA6114E800821808C0A4221D09600CAC42A486088BEA)))

def d_5_5_2 : Dead 16 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0x1530474C58 (n 0x153044476E (b 5 0x108B7C599B6432252081801480000BFA004102F42E07F3D0981102F42FE8010B67E0B82831A00217A0F023ADD65E151B800C43D08406185FD00266F6106020920031001880010C1862A606488E6A) (b 5 0xEF0C83062020051CDD9288642BF0360219048241209878CC30680033001FA0B02400320018800C7D07813001C8A8F7C58120018FD0C822A60888EE2A)) (n 0x1530477984 (b 5 0x8442412088640C65DE320A04422130986423F4330C1B000FD058110019000C8006200310018800FD0581F411060C80062A608EA6DAA) (b 5 0x7C89024120A808CBFC77FFE05C0819000115822180D860C400620036F2EC2C0703064003100002A050015F9FACA21C1418810015C00641E005CBEB2084FBC62A608EF324A)))

def d_5_5_3 : Dead 16 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_4 : BinaryTree ℕ := (n 0x153844686D (n 0x15363C446D (b 5 0x16CF6170506340042F41E04BCFF400FAD8BD06161404360A0C4B9FB8C41BF81B0481866183C001A7A0EC887BBDAC5C141C800C440085E833000C2F77E801B1B17ACC7FFE051012808E40C00A2A60E0F302A) (b 5 0x80844049805DE51A000030808424120A064240633001B800DC006200310018800F40065A1B65BFE18864263A33001C000D40064003D0019FA0F679C82A6C86DB24A)) (n 0x15476B6D79 (b 5 0x47EF8148407FBE042101D000F3D800A24004200188176001C76FC76CF81032FFF82C811295BF7C0A4203101002D800EFD000A7FE005F411860F000660031F41B860D0587C1D44C01FDEE390484062A7088D6DAA) (b 5 0x2EB62F11E0287817EC51210CFFF7184845E1CE53001B86828110C790C4445DC3161226800CC006A061858FD00297A0D00000BDBADDC6314291E3BFFFFF11C484600001874B5C2C2EB492010A0020422A8ED6DB02A)))

def d_5_5_4 : Dead 16 G 5 5 t_5_5_4 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_5 : BinaryTree ℕ := (n 0x3044707983 (n 0x3036476D79 (b 5 0x800CB436CA2C2903194801300C00A7E795DC7A097841301800A400005EDEED6EE418A01930F248500C00E5D38595E29514290000498F8904845FFF9B40092FD00297E8C983C9FFFFB3E885EBD8FFEE4890B89BFF9CEE11214848C0C8346C8894DAA) (b 5 0x104BBBD0A22024609048281E0BF128909BFFB8A242CFFEE2890BCF9C85C3242D1EE2C84428190419280104006405B9DC7300261E3A018017EF5BD0DFA00006502FFEE389087F3FFB8E606C8EDB16A)) (n 0x3244576D8B (b 5 0x7097FF71C48439185D5DC9801092A808F0300C14E33FFEDE281001C000DC221108848261C0BF12890880000ADFFDC51217FF710485800005FFEE20908B43879CF40031012808D026088F2F8FAA) (b 4 0x120105F8A048427FFDC612170174F0F3A4480082C2903193017718485805FFDC7121118610FCF5B43B926488DAF2FEA)))

def d_5_5_5 : Dead 16 G 5 5 t_5_5_5 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0xF00FF11112222F0FF, t_5_5_0), (0x2F00F011112222F000, t_5_5_1), (0xF011012222222FF000, t_5_5_2), (0xF01111F000F22FF2F2, t_5_5_3), (0xFF11F12222222FF000, t_5_5_4), (0x2222EEEEF000F0F0F0FF, t_5_5_5)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 16 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 (dcons d_5_5_4 (dcons d_5_5_5 dnil))))))

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_3), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 16 4 64 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 16 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 64) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_5_3 (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x1536476D (b 3 0x70A8DC00621E84C17322FF6F5E71D72BE0AA60F3027) (n 0x30447079 (b 2 0x4853A3640CE2A8ED6DA8) (n 0x30476D8B (b 1 0x608EDAF28) z)))

def d_6_4_0 : Dead 16 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0x1111222FF000FF0F, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 16 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 97 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 16 5 97 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 16 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 97) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0x51530456D (b 5 0x484824110884845BE2FF00247FFE94C3FFE041001228A0B84C6B8632015044042000652000028FFEB9500000B87A3BEAD9C33F9F5EF8020509C00DFFFFC60081D0027FFFFE8020400000001222A608EDA9) (n 0x51544596D (b 5 0x485C0C682C3DDED62E0A0C680085E8390980019480000B8DD844001C7F8C425F0340986C547E82909018CC0068003F4148500C6E2C33EA1FA0A42A2A608EE09) (b 5 0x11819141830B1FFE85F1D6EE318A148F1DFFFFF88E242300000C3B75EC801C50009C260055D6EC2E0A0E8006200042F11986438285853F3EBD73E26B761A80850B400005A001FFB0014BFC00BE82909818F0006A2A88B8DA9)))

def d_6_5_0 : Dead 16 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x151A30576D (b 5 0x1788CC321C142C2C8279F5EBA4BFFFFF401220000060091FFFFFD004E8626CF12048427FFDC61217097FF71C484461845D6C8E23C050F02FD8A2429FFEE2890BFFFB8A2422F3EE2D05031E43F0984BBC6A6088DB149) (n 0x1530446D7E (b 5 0x1878EC006E003D0019FA0F679C8E524A5FD00218180147F400A7B3D85C141C800C4006200042F41C8100061FAF5BF4C2284C0671000000396D8C884522120327FF6EB9A3AF6400E28004E13002AEB761705062A3460C2DAA) (b 5 0x8084400821C02EF2910A7FF78A442150327F56D95C32110A0503212031D000C8006E0031001E000C40065A1B651614750C6445CA310C86022A6088DB04A)))

def d_6_5_1 : Dead 16 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0x1A30446D70 (b 4 0x11084FFF78C442150327F6801450009C05D3B6722113019300C00A7E7ADE0721018A001384C00A2A646C88DAA) (n 0x30446D7079 (b 3 0x908480BFFB902421601FFFFE75384484346088DAF2A) (n 0x30446D7992 (b 2 0x4788FC26088DAE0F8A) (b 1 0x6088DB1724A))))

def d_6_5_2 : Dead 16 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0xF11112222F000F0FF, t_6_5_0), (0xF01111F000F222FFF0, t_6_5_1), (0x11112222F000FF0FFFF0, t_6_5_2)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 16 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 dnil)))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 97 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 16 6 97 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 16 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 97) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0x50F1530616D (b 5 0x100000000244000000013F60000008500000038F275EB712448446184161406004275EC801F89C00A6000052D6EC2E0A0C5C00860032F41B05838285252FFEDEBD74AFFFA147C393AF8C31620000003400B16140300408027D0000297FFD0BDFC9D7FA18A16140300408027D0000297FFD0A20A2A6088F2B) (n 0x5152C30446D (b 5 0x17D00061D7FFD0BF4001865FFE22D0602302A0E84C3C0632FFF1CB3E047FF5BB0E5228440000003E0A14977F135CDC4E0055D6EC2E0A0C680085E2330C87050B0A5E7D7AE71000000398075EC8024509C00CA242A6088DAB) (b 5 0x1000CC0062003F4148500C6E2C3EA17A088307E82909018C40400A4000052000028FFFA17023FFD8580980061475BB0B8283A001880010BD0721300032FFFA13B75BB8CA2A5E88DB16B)))

def d_6_6_0 : Dead 16 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x5153047576D (b 5 0x800CB33B0A7DE370C048241208863EC7012E81904824110885024110984C3211FA19860D00064003F416048006A2A6088BEDAB) (n 0x5153644596D (b 5 0x6800CC0072060053000029F9F6801F84C00A39185C4760904430023C0BF62906030190C19000E7D3B0B01C0C1E79F617050740032E9E22C844301C0C19000DC006A2A608EB0DAB) (b 5 0x5000F000620033001E01801480000A9D795ADC49A0C0680830B3FBD8540A0483074003CF600289001080065D80051400270174ED9DC34120905032120319800DC006A2A6C88C2DAB)))

def d_6_6_1 : Dead 16 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x9151A30446D (b 5 0xFB7D8000002FFFA7AFF40142C2806008E4D5C2B8DE510680870003809048261C0BF12890A7FFB8A242CFFEE28908BFFB8A242302FFEE3A0000091DBFFFFB8E242230C2782FFEE7A25BFFFFFFB922190A84C2A346088DAF2B) (n 0x15303244586D (b 5 0x6800CC007806005200002D80F8FE802440000000133FFFFB3B6970886428110986424063A001D000F000620033001C818014C0000A400005400002D8100001C4000000F40A14000000B1FFE9EBD6DB5931290480C00D22A606488DAB) (b 5 0x601739680000A442150326756D94889485BBB6570C84428140C8480C740032001B800C4007800310018816E6D9E0009894E9FFB3B6722113019300C00A7E7ADC47A0C0703062A606488C2DAC)))

def d_6_6_2 : Dead 16 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_3 : BinaryTree ℕ := (n 0x1530446D8182 (b 2 0xB0A3EC62A6088DAE102C) (n 0x1530446D8B92 (b 1 0x2A6088DB0324C) z))

def d_6_6_3 : Dead 16 G 6 6 t_6_6_3 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0xF00F011112222DD0DF000, t_6_6_0), (0xF00FF11112222DDDDF000, t_6_6_1), (0xF011112222F000F00FF0F0, t_6_6_2), (0xF011112222F000FF0FFFF0, t_6_6_3)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 16 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 (dcons d_6_6_3 dnil))))

noncomputable def a_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_6_4), (2, T_6_4), (3, T_6_5)]

noncomputable def b_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_4), (3, T_6_5)]

theorem u_7_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 5 1 PR4 [0, 1] SN4 PX PY a_7_4 t = true)
    (h2 : chunk 16 4 64 5 0 PN4 [2] SN4 PX PY b_7_4 t = true) : Dead 16 G 7 4 t :=
  dead_of (n := 2) (k := 6) (PN := PN4) (S' := 64) (Ln := b_7_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons D_6_4 (qcons D_6_4 (qcons D_6_5 qnil)))) (qcons D_6_4 (qcons D_6_5 qnil))

noncomputable def t_7_4_0 : BinaryTree ℕ := (b 1 0x2A608EDA8)

def d_7_4_0 : Dead 16 G 7 4 t_7_4_0 := u_7_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_4 : List (ℕ × BinaryTree ℕ) := [(0xF01111222FF000, t_7_4_0)]

theorem D_7_4 : ∀ p ∈ T_7_4, Dead 16 G 7 4 p.2 := (dcons d_7_4_0 dnil)

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 16 5 80 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 16 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 80) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0x153044476D (b 4 0xB01000023FA7AF5B8922421614290C4275EC801C50009C260055D6EC2E0A0E8006200042F41C87050B0AA2A4860889) (n 0x1530446D92 (b 1 0x2A6088DAE0A) z))

def d_7_5_0 : Dead 16 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0xF011112222F000FFF0, t_7_5_0)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 16 G 7 5 p.2 := (dcons d_7_5_0 dnil)

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 96 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 16 6 96 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 16 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 96) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (n 0x51530446D70 (b 4 0x5000E8007A0033001C81801540000A800005B020000388000001E8000000F80A00000093000000004980800000002C40000000001620A2A6088DAB) (n 0x51530446D8B (b 2 0x20502A2A6088DAF2B) (b 1 0xA2A6088DB24B)))

def d_7_6_0 : Dead 16 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0xF00F011112222F000FFF0, t_7_6_0)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 16 G 7 6 p.2 := (dcons d_7_6_0 dnil)

noncomputable def a_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_4), (1, T_7_5), (2, T_7_5), (3, T_7_6)]

noncomputable def b_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_5), (3, T_7_6)]

theorem u_8_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 5 1 PR5 [0, 1] SN5 PX PY a_8_5 t = true)
    (h2 : chunk 16 5 80 5 0 PN5 [2] SN5 PX PY b_8_5 t = true) : Dead 16 G 8 5 t :=
  dead_of (n := 3) (k := 7) (PN := PN5) (S' := 80) (Ln := b_8_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_7_4 (qcons D_7_5 (qcons D_7_5 (qcons D_7_6 qnil)))) (qcons D_7_5 (qcons D_7_6 qnil))

noncomputable def t_8_5_0 : BinaryTree ℕ := (b 1 0xA2A6088DA9)

def d_8_5_0 : Dead 16 G 8 5 t_8_5_0 := u_8_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_5 : List (ℕ × BinaryTree ℕ) := [(0xF00F011112222F000, t_8_5_0)]

theorem D_8_5 : ∀ p ∈ T_8_5, Dead 16 G 8 5 p.2 := (dcons d_8_5_0 dnil)

def L : List ℕ := [61440, 8738, 4369, 240, 15]

def W : List (ℕ × ℕ) := [(2, 0), (2, 10), (4, 8), (6, 5), (9, 13)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], T_8_5]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 16 G 8 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_8_5 tnil))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 16 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 16 ∧ p.2 < 16 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

def hr : ∀ S ∈ L.sublists, rok 16 W TT S = true := by decide +kernel

end c2

def BX1 : List ℕ := [15, 0, 240, 3840, 0, 273, 546, 1092, 0, 2184]

theorem hBX1 : ∀ w ∈ BX1, w < 2 ^ 12 := by decide +kernel

theorem hb1 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX1.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev1 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX1.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb1 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m1 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([1, 4, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev1 hr) hBX1 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX2 : List ℕ := [546, 273, 1092, 0, 2184, 0, 15, 240, 0, 3840]

theorem hBX2 : ∀ w ∈ BX2, w < 2 ^ 12 := by decide +kernel

theorem hb2 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX2.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev2 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX2.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb2 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m2 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([3, 5, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev2 hr) hBX2 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX3 : List ℕ := [15, 240, 0, 0, 3840, 273, 546, 1092, 2184, 0]

theorem hBX3 : ∀ w ∈ BX3, w < 2 ^ 12 := by decide +kernel

theorem hb3 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX3.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev3 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX3.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb3 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m3 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([2, 3, 9] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev3 hr) hBX3 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX4 : List ℕ := [15, 0, 240, 3840, 0, 273, 546, 1092, 2184, 0]

theorem hBX4 : ∀ w ∈ BX4, w < 2 ^ 12 := by decide +kernel

theorem hb4 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX4.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev4 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX4.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb4 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m4 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([1, 4, 9] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev4 hr) hBX4 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX5 : List ℕ := [67650, 33825, 135300, 270600, 541200, 31, 992, 31744, 0, 1015808]

theorem hBX5 : ∀ w ∈ BX5, w < 2 ^ 20 := by decide +kernel

theorem hb5 : ∀ p : Fin 20, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX5.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c1.G).testBit p.val := by decide +kernel

theorem hev5 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 20, C.eval (BX5.map fun w => w.testBit p) = (c1.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb5 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m5 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([3, 4] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev5 hr) hBX5 c1.hG (K := 9) (by decide) (by decide) (by decide +kernel) c1.hL (by decide +kernel) c1.hW c1.hTT c1.hr

def BX6 : List ℕ := [8738, 0, 4369, 17476, 34952, 240, 15, 61440, 3840, 0]

theorem hBX6 : ∀ w ∈ BX6, w < 2 ^ 16 := by decide +kernel

theorem hb6 : ∀ p : Fin 16, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX6.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (c2.G).testBit p.val := by decide +kernel

theorem hev6 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 16, C.eval (BX6.map fun w => w.testBit p) = (c2.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb6 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m6 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([1, 9] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([3, 4, 8] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev6 hr) hBX6 c2.hG (K := 8) (by decide) (by decide) (by decide +kernel) c2.hL (by decide +kernel) c2.hW c2.hTT c2.hr

def BX0 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

theorem hBX0 : ∀ w ∈ BX0, w < 2 ^ 25 := by decide +kernel

theorem hb0 : ∀ p : Fin 25, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX0.map (fun w => w.testBit p.val) ∧
    (3249850 : ℕ).testBit (5 * u.val + v.val) = (3249850 : ℕ).testBit p.val := by decide +kernel

theorem hev0 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 25, C.eval (BX0.map fun w => w.testBit p) = (3249850 : ℕ).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb0 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem hG0 : (3249850 : ℕ) < 2 ^ 25 ∧ ¬ ((3249850 : ℕ) = 0 ∨ (3249850 : ℕ) = 2 ^ 25 - 1) := by decide +kernel

def MB : List (List ℕ × List ℕ) := [([], [1, 4, 8]), ([], [3, 5, 8]), ([], [2, 3, 9]), ([], [1, 4, 9]), ([3, 4], [8]), ([3, 4, 8], [1, 9])]

def DP : List (ℕ × ℕ × List ℕ) := [(9, 8, [8, 9]), (7, 17, [1, 3]), (9, 14, [1, 2]), (4, 0, [5, 9]), (12, 22, [2, 4])]

theorem hDP : ∀ q ∈ DP, q.1 < 25 ∧ q.2.1 < 25 ∧ (3249850 : ℕ).testBit q.2.1 = !(3249850 : ℕ).testBit q.1 ∧ (∀ i ∈ q.2.2, i < 10) ∧
    ∀ i < 10, i ∈ q.2.2 ∨ (BX0.getD i 0).testBit q.1 = (BX0.getD i 0).testBit q.2.1 := by decide +kernel

theorem hMB : ∀ m ∈ MB, (∀ i ∈ m.2, i < 10) ∧ ∀ i ∈ m.1, i < 10 := by decide +kernel

theorem hcover : allb 10 0 (cov MB DP) = true := by decide +kernel

end PEqualNP.Outside.L_meta_19494

open PEqualNP.Outside.L_meta_19494 PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_19494 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (3249850 : ℕ).testBit (5 * u.val + v.val)) C) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, okg g := fun g hg => ⟨(show _ ∨ _ ∨ _ from (hm g hg).1), (hm g hg).2⟩
  have hM : ∀ m ∈ MB, (∀ i ∈ m.2, Us C.output C.gates 10 i) → (∀ i ∈ m.1, ¬ Us C.output C.gates 10 i) → False :=
    (mcons (m1 hg hs hr) (mcons (m2 hg hs hr) (mcons (m3 hg hs hr) (mcons (m4 hg hs hr) (mcons (m5 hg hs hr) (mcons (m6 hg hs hr) mnil))))))
  exact cover hg (hev0 hr) hBX0 hG0 rfl hDP hMB hcover hM
