import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_21257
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

noncomputable def fc {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def nx (l : List ℕ) (k : ℕ → List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k 0 []) (fun a t _ => k a t) l

noncomputable def nxx (l : List (List ℕ)) (k : List ℕ → List (List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k [] []) (fun a t _ => k a t) l

noncomputable def pg (a : List ℕ) : List ℕ → ℕ → ℕ → (List ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (List ℕ → ℕ → ℕ → Bool) → Bool) (fun _ o t k => k [] o t)
    (fun u _ ih b o t k => nx b fun v b' => fc (Nat.land u v) fun g => fc (Nat.lor t (Nat.land o g)) fun t' =>
      fc (Nat.lor o g) fun o' => ih b' o' t' fun l o t => k (g :: l) o t) a

noncomputable def mg (n : ℕ) (g : List ℕ) : List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun _ _ k => k [] [])
    (fun u _ ih x y k => nx x fun a x' => nx y fun b y' => fc (Nat.land u n) fun c => fc (Nat.lor a c) fun p =>
      fc (Nat.lor b c) fun q => ih x' y' fun l r => k (p :: l) (q :: r)) g

noncomputable def ly (M : ℕ) (a : List ℕ) (Q : List (List ℕ)) :
    List (List ℕ) → List ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → List ℕ → ℕ → (List (List ℕ) → List ℕ → ℕ → Bool) → Bool)
    (fun _ x f k => k [] x f) (fun b _ ih Y x f k => nxx Y fun y Y' => pg a b 0 0 fun g o t =>
      fc (Nat.land f o) fun f' => fc (Nat.xor M t) fun n => mg n g x y fun x' y' =>
        ih Y' x' f' fun R x f => k (y' :: R) x f) Q

noncomputable def lx (M : ℕ) (Q P : List (List ℕ)) :
    List (List ℕ) → ℕ → (List (List ℕ) → List (List ℕ) → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → ℕ → (List (List ℕ) → List (List ℕ) → ℕ → Bool) → Bool)
    (fun Y f k => k [] Y f) (fun a _ ih Y f k => ly M a Q Y [] f fun Y' x f' => ih Y' f' fun X Y f => k (x :: X) Y f) P

noncomputable def row1 (r : ℕ) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih acc k => nx acc fun a acc' => fc (Nat.lor a (Nat.land r x)) fun a' => ih acc' fun t => k (a' :: t)) l

noncomputable def triu (l : List ℕ) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ k => k [])
    (fun r l ih T k => nxx T fun t T' => row1 r l t fun t' => ih T' fun R => k (t' :: R)) l

noncomputable def trif (R : List (List ℕ)) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun T k => k T)
    (fun l _ ih T k => triu l T fun T' => ih T' k) R

noncomputable def and1 (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih m k => nx m fun y m' => fc (Nat.land x y) fun z => ih m' fun t => k (z :: t)) l

noncomputable def and2 (l : List (List ℕ)) : List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih m k => nxx m fun y m' => and1 x y fun z => ih m' fun t => k (z :: t)) l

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

noncomputable def ev (n M m1 m2 : ℕ) (P Q : List (List ℕ)) (k : ℕ → Bool) : Bool :=
  lx M Q P [] M fun X Y f => trif X [] fun TX => trif Y [] fun TY => and2 TX TY fun D =>
    or2 D 0 fun any => bip n D [] 0 fun bad =>
      fc (Nat.lor (Nat.xor M f) (Nat.lor (Nat.land m1 any) (Nat.land m2 bad))) k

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

def Cr (e : ℕ) (a b : List ℕ) (j : ℕ) : Prop :=
  (B e a j && B e b j) = true ∧ ∀ i, (B e a i && B e b i) = true → i = j

theorem pg_use {e : ℕ} : ∀ (a b : List ℕ) (o t : ℕ) (k : List ℕ → ℕ → ℕ → Bool), pg a b o t k = true →
    ∃ g o' t', k g o' t' = true ∧ (∀ j, B e g j = (B e a j && B e b j)) ∧
      (o'.testBit e = false → o.testBit e = false ∧ ∀ j, (B e a j && B e b j) = false) ∧
      (t'.testBit e = false → t.testBit e = false ∧ (o.testBit e = true → ∀ j, (B e a j && B e b j) = false) ∧
        ∀ i j, (B e a i && B e b i) = true → (B e a j && B e b j) = true → i = j)
  | [], b, o, t, k, h => ⟨[], o, t, h, fun j => by rw [B_nil]; rfl, fun h => ⟨h, fun j => by rw [B_nil]; rfl⟩,
      fun h => ⟨h, fun _ j => by rw [B_nil]; rfl, fun i j hi => by rw [B_nil] at hi; exact absurd hi Bool.false_ne_true⟩⟩
  | u :: a, b, o, t, k, h => by
    have h' : nx b (fun v b' => fc (Nat.land u v) fun g => fc (Nat.lor t (Nat.land o g)) fun t' => fc (Nat.lor o g) fun o' =>
      pg a b' o' t' fun l o t => k (g :: l) o t) = true := h
    rw [nx_eq, fc_eq, fc_eq, fc_eq] at h'
    obtain ⟨g, o', t', hk, hg, ho, ht⟩ := pg_use (e := e) a b.tail _ _ _ h'
    have h0 : (Nat.land u (b.headD 0)).testBit e = (B e (u :: a) 0 && B e b 0) := by rw [tl, B_head, B_zero]
    have hs : ∀ j, (B e (u :: a) (j + 1) && B e b (j + 1)) = (B e a j && B e b.tail j) := fun j => by rw [B_succ, B_tail]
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
      · have key : (B e (u :: a) 0 && B e b 0) = true → ∀ j, (B e (u :: a) (j + 1) && B e b (j + 1)) = false := by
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

theorem ly_use {e M : ℕ} (hM : M.testBit e = true) {a : List ℕ} : ∀ (Q Y : List (List ℕ)) (x : List ℕ) (f : ℕ)
    (k : List (List ℕ) → List ℕ → ℕ → Bool), ly M a Q Y x f k = true →
    ∃ Z x' f', k Z x' f' = true ∧ (∀ j, B e x' j = true → B e x j = true ∨ ∃ b ∈ Q, Cr e a b j) ∧
      (∀ i j, B e (R Z i) j = true → B e (R Y i) j = true ∨ (R Q i ∈ Q ∧ Cr e a (R Q i) j)) ∧
      (f'.testBit e = false → f.testBit e = false ∨ ∃ b ∈ Q, ∀ j, (B e a j && B e b j) = false)
  | [], Y, x, f, k, h => ⟨[], x, f, h, fun j hj => .inl hj,
      fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true, fun h => .inl h⟩
  | b :: Q, Y, x, f, k, h => by
    have h' : nxx Y (fun y Y' => pg a b 0 0 fun g o t => fc (Nat.land f o) fun f' => fc (Nat.xor M t) fun n =>
      mg n g x y fun x' y' => ly M a Q Y' x' f' fun R x f => k (y' :: R) x f) = true := h
    rw [nxx_eq] at h'
    obtain ⟨g, o, t, h1, hg, ho, ht⟩ := pg_use (e := e) _ _ _ _ _ h'
    rw [fc_eq, fc_eq] at h1
    obtain ⟨p, q, h2, hp, hq⟩ := mg_use (e := e) _ _ _ _ h1
    obtain ⟨Z, x', f', hk, hx, hZ, hf⟩ := ly_use hM Q _ _ _ _ h2
    have hc : ∀ j, (B e g j && (Nat.xor M t).testBit e) = true → Cr e a b j := by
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

theorem lx_use {e M : ℕ} (hM : M.testBit e = true) {Q : List (List ℕ)} : ∀ (P Y : List (List ℕ)) (f : ℕ)
    (k : List (List ℕ) → List (List ℕ) → ℕ → Bool), lx M Q P Y f k = true →
    ∃ X Y' f', k X Y' f' = true ∧ (∀ i j, B e (R X i) j = true → R P i ∈ P ∧ ∃ b ∈ Q, Cr e (R P i) b j) ∧
      (∀ i j, B e (R Y' i) j = true → B e (R Y i) j = true ∨ (R Q i ∈ Q ∧ ∃ a ∈ P, Cr e a (R Q i) j)) ∧
      (f'.testBit e = false → f.testBit e = false ∨ ∃ a ∈ P, ∃ b ∈ Q, ∀ j, (B e a j && B e b j) = false)
  | [], Y, f, k, h => ⟨[], Y, f, h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true,
      fun i j hj => .inl hj, fun h => .inl h⟩
  | a :: P, Y, f, k, h => by
    have h' : ly M a Q Y [] f (fun Y' x f' => lx M Q P Y' f' fun X Y f => k (x :: X) Y f) = true := h
    obtain ⟨Z, x, f', h1, hx, hZ, hf⟩ := ly_use hM _ _ _ _ _ h'
    obtain ⟨X, Y', f'', hk, hX, hY, hf'⟩ := lx_use hM P _ _ _ h1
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

theorem and1_use {e : ℕ} : ∀ (l m : List ℕ) (k : List ℕ → Bool), and1 l m k = true →
    ∃ t, k t = true ∧ ∀ j, B e t j = true → B e l j = true ∧ B e m j = true
  | [], m, k, h => ⟨[], h, fun j hj => by rw [B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | x :: l, m, k, h => by
    have h' : nx m (fun y m' => fc (Nat.land x y) fun z => and1 l m' fun t => k (z :: t)) = true := h
    rw [nx_eq, fc_eq] at h'
    obtain ⟨t, hk, ht⟩ := and1_use (e := e) l _ _ h'
    refine ⟨_, hk, ?_⟩
    rintro (_ | j) hj
    · rw [B_zero, tl, B_head, Bool.and_eq_true] at hj
      rwa [B_zero]
    · rw [B_succ] at hj ⊢
      have := ht j hj
      rwa [B_tail] at this

theorem and2_use {e : ℕ} : ∀ (l m : List (List ℕ)) (k : List (List ℕ) → Bool), and2 l m k = true →
    ∃ t, k t = true ∧ ∀ i j, B e (R t i) j = true → B e (R l i) j = true ∧ B e (R m i) j = true
  | [], m, k, h => ⟨[], h, fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true⟩
  | x :: l, m, k, h => by
    have h' : nxx m (fun y m' => and1 x y fun z => and2 l m' fun t => k (z :: t)) = true := h
    rw [nxx_eq] at h'
    obtain ⟨z, h1, hz⟩ := and1_use (e := e) _ _ _ h'
    obtain ⟨t, hk, ht⟩ := and2_use (e := e) l _ _ h1
    refine ⟨_, hk, ?_⟩
    rintro (_ | i) j hj
    · rw [R_zero] at hj ⊢
      have := hz j hj
      rwa [R_head] at this
    · rw [R_succ] at hj ⊢
      have := ht i j hj
      rwa [R_tail] at this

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

def Cf (e : ℕ) (P Q : List (List ℕ)) (i j : ℕ) : Prop :=
  (∃ a ∈ P, (∃ b ∈ Q, Cr e a b i) ∧ ∃ b ∈ Q, Cr e a b j) ∧ ∃ b ∈ Q, (∃ a ∈ P, Cr e a b i) ∧ ∃ a ∈ P, Cr e a b j

theorem ev_use {n M m1 m2 e : ℕ} {P Q : List (List ℕ)} {k : ℕ → Bool} (h : ev n M m1 m2 P Q k = true)
    (hM : M.testBit e = true) : ∃ d, k d = true ∧ (d.testBit e = true →
      (∃ a ∈ P, ∃ b ∈ Q, ∀ j, (B e a j && B e b j) = false) ∨
      (m1.testBit e = true ∧ ∃ i j, i ≠ j ∧ Cf e P Q i j) ∨
      (m2.testBit e = true ∧ ∀ c : ℕ → Bool, ∃ i j, i ≠ j ∧ Cf e P Q i j ∧ c i = c j)) := by
  unfold ev at h
  obtain ⟨X, Y, f, h, hX, hY, hf⟩ := lx_use hM _ _ _ _ h
  obtain ⟨TX, h, hTX⟩ := trif_use (e := e) _ _ _ h
  obtain ⟨TY, h, hTY⟩ := trif_use (e := e) _ _ _ h
  obtain ⟨D, h, hD⟩ := and2_use (e := e) _ _ _ h
  obtain ⟨any, h, hany⟩ := or2_use (e := e) _ _ _ h
  have hcf : ∀ i j, B e (R D i) j = true → Cf e P Q i (i + 1 + j) := by
    intro i j hj
    obtain ⟨h1, h2⟩ := hD i j hj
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
  by_cases hc : ∃ c : ℕ → Bool, ∀ i j, i ≠ j → Cf e P Q i j → c i ≠ c j
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨bad, h, hbad⟩ := bip_use (e := e) n D [] 0 _ c h (fun i j hj => hc _ _ (by omega) (hcf i j hj))
      (fun i j hj => by rw [R_nil, B_nil] at hj; exact absurd hj Bool.false_ne_true) (Nat.zero_testBit e)
    rw [fc_eq] at h
    refine ⟨_, h, fun hd => ?_⟩
    rw [tor, tor, tx, tl, tl, hM, Bool.true_xor, hbad, Bool.and_false, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true] at hd
    rcases hd with hd | hd
    · rcases hf hd with q | q
      · rw [hM] at q; exact absurd q.symm Bool.false_ne_true
      · exact .inl q
    · rcases hany hd.2 with q | ⟨i, j, q⟩
      · rw [Nat.zero_testBit] at q; exact absurd q Bool.false_ne_true
      · exact .inr (.inl ⟨hd.1, i, i + 1 + j, by omega, hcf i j q⟩)
  · push_neg at hc
    obtain ⟨bad, h, hbad⟩ := bip_out (e := e) n D [] 0 _ h
    rw [fc_eq] at h
    refine ⟨_, h, fun hd => ?_⟩
    rw [tor, tor, tx, tl, tl, hM, Bool.true_xor, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      Bool.and_eq_true] at hd
    rcases hd with hd | hd | hd
    · rcases hf hd with q | q
      · rw [hM] at q; exact absurd q.symm Bool.false_ne_true
      · exact .inl q
    · rcases hany hd.2 with q | ⟨i, j, q⟩
      · rw [Nat.zero_testBit] at q; exact absurd q Bool.false_ne_true
      · exact .inr (.inl ⟨hd.1, i, i + 1 + j, by omega, hcf i j q⟩)
    · exact .inr (.inr ⟨hd.1, fun c => by
        obtain ⟨i, j, h1, h2, h3⟩ := hc c
        exact ⟨i, j, h1, h2, h3⟩⟩)

noncomputable def mapk (f : ℕ → ℕ) (l : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k []) (fun a _ ih k => fc (f a) fun x => ih fun t => k (x :: t)) l

noncomputable def zipk (f : ℕ → ℕ → ℕ) (l : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun _ k => k [])
    (fun x _ ih m k => nx m fun y m' => fc (f x y) fun z => ih m' fun t => k (z :: t)) l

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

noncomputable def kid (N n : ℕ) (t : List (ℕ × BinaryTree ℕ)) (ty : ℕ) (o : Bool) (i j c : ℕ) : Bool :=
  fc (fld N c i) fun a => fc (fld N c j) fun b => fc (bif o then Nat.land a b else Nat.lor a b) fun g =>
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

noncomputable def surv (N n S m B : ℕ) (PR : List (ℕ × ℕ)) (T : List (List (ℕ × BinaryTree ℕ))) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) (fun t _ ih ty a =>
    prs m (fun i j x => bits (fun q => fc (Nat.mod (Nat.shiftRight B (Nat.mul S q)) (Nat.pow 2 S)) (kid N n t ty true i j)) m x) PR a fun a1 =>
    prs m (fun i j x => bits (fun q => fc (Nat.mod (Nat.shiftRight B (Nat.mul S q)) (Nat.pow 2 S)) (kid N n t ty false i j)) m x) PR a1 fun a2 =>
      ih (Nat.succ ty) a2) T

noncomputable def lane (N B U MM R1 R2 Rt L1 : ℕ) (SN IA IB KP : List ℕ) (x : ℕ) (ne : List ℕ) (nz nf : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → Bool) : Bool :=
  mapk (fun s => Nat.mul (Nat.mod (Nat.land (Nat.shiftRight B (Nat.add (Nat.mul N s) x)) U) MM) R1) SN fun W =>
  dot W IA 0 fun a => dot W IB 0 fun b =>
  fc (cat L1 [Nat.land a b, Nat.lor a b]) fun g =>
  zipk (fun w d => Nat.lor d (Nat.xor g (cat L1 [w, w]))) W ne fun ne' =>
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

noncomputable def keeps (L1 a b : ℕ) : List ℕ :=
  fc (Nat.sub (Nat.pow 2 L1) 1) fun o => fc (Nat.xor o (Nat.lor a b)) fun p => fc (Nat.xor o a) fun q => fc (Nat.xor o b) fun r =>
    [p, p, q, q, r, r, o, o]

noncomputable def tk (n : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun x _ ih n => bif Nat.beq n 0 then [] else x :: ih (Nat.pred n)) l n

noncomputable def chunk (N l S s np nt : ℕ) (PR : List (ℕ × ℕ)) (SN PX PY : List ℕ) (Ls : List (List (ℕ × BinaryTree ℕ)))
    (t : BinaryTree ℕ) : Bool :=
  fc (len (flat t [])) fun m => bif (bif Nat.ble (Nat.succ (Nat.succ m)) S then Nat.ble (Nat.mul N l) S else false) then
  fc (Nat.mul m np) fun L1 => fc (Nat.mul 2 L1) fun L2 => fc (rp m np) fun R1 => fc (rp L1 (Nat.mul 2 nt)) fun R2 =>
  fc (rp L2 nt) fun Rt => fc (Nat.sub (Nat.pow 2 L2) 1) fun M2 => fc (Nat.sub (Nat.pow 2 (Nat.mul L2 nt)) 1) fun M =>
  fc (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1) fun MM => fc (rp S m) fun U => fc (cat S (flat t [])) fun B =>
  mapk (fun s => pat Prod.fst m s PR) SN fun IA => mapk (fun s => pat Prod.snd m s PR) SN fun IB =>
  zipk (fun a b => cat L1 (tk (Nat.mul 2 nt) (keeps L1 a b))) IA IB fun KP =>
  cols (lane N B U MM R1 R2 Rt L1 SN IA IB KP) PX [] 0 M2 fun P ne nz nf =>
  cols (lane N B U MM R1 R2 Rt L1 SN IA IB KP) PY ne nz nf fun Q ne nz nf => ngl M Q fun Q' =>
  mapk (Nat.xor M2) ne fun ne => or1 ne (Nat.lor (Nat.xor M2 nz) nf) fun dup =>
  fc (Nat.mul (Nat.mod dup (Nat.pow 2 L2)) Rt) fun dup' =>
  fc (cat L2 [bif Nat.ble s 1 then M2 else 0, bif Nat.ble s 2 then M2 else 0, bif Nat.ble s 2 then M2 else 0,
    bif Nat.ble s 3 then M2 else 0]) fun m1 =>
  fc (cat L2 [bif Nat.ble s 2 then M2 else 0, bif Nat.ble s 3 then M2 else 0, bif Nat.ble s 3 then M2 else 0,
    bif Nat.ble s 4 then M2 else 0]) fun m2 =>
  ev (Nat.succ l) M m1 m2 P Q' fun dead => fc (Nat.xor M (Nat.land M (Nat.lor dead dup'))) fun alive =>
    surv N (Nat.sub l 2) S m B PR Ls 0 alive else false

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

def gb (N c u v o x : ℕ) : Bool :=
  bif Nat.beq o 0 then c.testBit (N * u + x) && c.testBit (N * v + x) else c.testBit (N * u + x) || c.testBit (N * v + x)

theorem lane_use {N l S np nt i p o ty u v x nz nf : ℕ} {cs SN IA IB KP ne : List ℕ} {kp : ℕ → Bool}
    {k : List ℕ → List ℕ → ℕ → ℕ → Bool} (hS : cs.length + 2 ≤ S) (hl : N * l ≤ S) (hSN : SN = List.range l)
    (hi : i < cs.length) (hp : p < np) (ho : o < 2) (hty : ty < nt) (hu : u < l) (hv : v < l) (hx : x < N)
    (hA : ∀ s, s < l → B (p * cs.length + i) IA s = decide (u = s)) (hB : ∀ s, s < l → B (p * cs.length + i) IB s = decide (v = s))
    (hK : ∀ s, s < l → B (ty * (2 * (cs.length * np)) + (o * (cs.length * np) + (p * cs.length + i))) KP s = kp s)
    (h : lane N (cat S cs) (rp S cs.length) (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1) (rp cs.length np)
      (rp (cs.length * np) (Nat.mul 2 nt)) (rp (2 * (cs.length * np)) nt) (cs.length * np) SN IA IB KP x ne nz nf k = true) :
    ∃ r ne' nz' nf', k r ne' nz' nf' = true ∧ r.length = l + 1 ∧ ne'.length = l ∧
      (B (ty * (2 * (cs.length * np)) + (o * (cs.length * np) + (p * cs.length + i))) r 0 = gb N (cs.getD i 0) u v o x) ∧
      (∀ s, B (ty * (2 * (cs.length * np)) + (o * (cs.length * np) + (p * cs.length + i))) r (s + 1) =
        (decide (s < l) && (kp s && (cs.getD i 0).testBit (N * s + x)))) ∧
      (∀ s, s < l → B (o * (cs.length * np) + (p * cs.length + i)) ne' s = false →
        B (o * (cs.length * np) + (p * cs.length + i)) ne s = false ∧ gb N (cs.getD i 0) u v o x = (cs.getD i 0).testBit (N * s + x)) ∧
      (nz'.testBit (o * (cs.length * np) + (p * cs.length + i)) = false →
        nz.testBit (o * (cs.length * np) + (p * cs.length + i)) = false ∧ gb N (cs.getD i 0) u v o x = false) ∧
      (nf'.testBit (o * (cs.length * np) + (p * cs.length + i)) = true →
        nf.testBit (o * (cs.length * np) + (p * cs.length + i)) = true ∧ gb N (cs.getD i 0) u v o x = true) := by
  set m := cs.length with hm
  set c := cs.getD i 0 with hc
  set e1 := p * m + i with he1
  set L1 := m * np with hL1
  set e2 := o * L1 + e1 with he2
  set e := ty * (2 * L1) + e2 with he
  have hl1 : e1 < L1 := by rw [he1, hL1]; nlinarith
  have hl2 : e2 < 2 * L1 := by rw [he2]; interval_cases o <;> omega
  unfold lane at h
  rw [mapk_eq] at h
  set W := SN.map fun s => Nat.mul (Nat.mod (Nat.land (Nat.shiftRight (cat S cs) (Nat.add (Nat.mul N s) x)) (rp S m))
    (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1)) (rp m np) with hW
  have hWl : W.length = l := by rw [hW, List.length_map, hSN, List.length_range]
  have hSg : ∀ s, s < l → SN.getD s 0 = s := fun s hs => by rw [hSN]; simp [List.getD_eq_getElem?_getD, hs]
  have hWs : ∀ s, s < l → (W.getD s 0 < 2 ^ L1 ∧ (W.getD s 0).testBit e1 = c.testBit (N * s + x)) := by
    intro s hs
    have hps : N * s + x < S := by nlinarith
    obtain ⟨h1, h2⟩ := dig hps cs hS _ rfl
    rw [hW, getD_map _ _ _ (by rw [hSN, List.length_range]; exact hs), hSg s hs]
    exact ⟨rp_lt h1 np, (rp_bit h1 hi hp).trans (h2 i)⟩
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
  set g := cat L1 [Nat.land a b, Nat.lor a b] with hg
  have hge : g.testBit e2 = gb N c u v o x := by
    rw [hg, he2, cat_bit hl1]
    unfold gb
    interval_cases o
    · show (Nat.land a b).testBit e1 = _
      rw [tl, hae, hbe]; rfl
    · show (Nat.lor a b).testBit e1 = _
      rw [tor, hae, hbe]; rfl
  have hglt : g < 2 ^ (2 * L1) := by
    have := cat_lt L1 [Nat.land a b, Nat.lor a b]
    rw [Nat.mul_comm] at this
    exact this
  obtain ⟨ne', h, hnl, hne⟩ := zipk_use _ _ _ _ h
  rw [fc_eq, fc_eq] at h
  obtain ⟨V, h, hVl, hV⟩ := zipk_use _ _ _ _ h
  rw [fc_eq] at h
  refine ⟨_, ne', _, _, h, by rw [List.length_cons, hVl, hWl], by rw [hnl, hWl], ?_, ?_, ?_, ?_, ?_⟩
  · rw [B_zero, he, rp_bit hglt hl2 hty, hge]
  · intro s
    rw [B_succ, B]
    by_cases hs : s < l
    · rw [(hV s).1 (by rw [hWl]; exact hs), tl]
      have hidx : e = (2 * ty + o) * L1 + e1 := by rw [he, he2]; ring
      have h1 : (Nat.mul (W.getD s 0) (rp L1 (Nat.mul 2 nt))).testBit e = c.testBit (N * s + x) := by
        rw [hidx, rp_bit (hWlt s) hl1 (by show 2 * ty + o < 2 * nt; omega), (hWs s hs).2]
      rw [h1, show (KP.getD s 0).testBit e = kp s from hK s hs, Bool.and_comm]
      simp [hs]
    · rw [(hV s).2 (by rw [hWl]; exact hs), Nat.zero_testBit]; simp [hs]
  · intro s hs h0
    rw [B, (hne s).1 (by rw [hWl]; exact hs), tor, Bool.or_eq_false_iff, tx, hge] at h0
    refine ⟨h0.1, ?_⟩
    have h1 : (cat L1 [W.getD s 0, W.getD s 0]).testBit e2 = c.testBit (N * s + x) := by
      rw [he2, cat_bit hl1]
      interval_cases o
      · exact (hWs s hs).2
      · exact (hWs s hs).2
    have h2 := h0.2
    rw [h1] at h2
    have x2 : ∀ a b : Bool, Bool.xor a b = false → a = b := by decide
    exact x2 _ _ h2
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

theorem surv_use {N n S m : ℕ} {cs : List ℕ} {PR : List (ℕ × ℕ)} : ∀ (T : List (List (ℕ × BinaryTree ℕ))) (ty0 a : ℕ),
    surv N n S m (cat S cs) PR T ty0 a = true → ∀ ty, ty < T.length → ∀ o, o < 2 → ∀ p, p < PR.length → ∀ i, i < m →
      a.testBit (ty * (2 * (m * PR.length)) + (o * (m * PR.length) + (p * m + i))) = true →
      kid N n (T.getD ty []) (ty0 + ty) (Nat.beq o 0) (PR.getD p (0, 0)).1 (PR.getD p (0, 0)).2
        (Nat.mod (Nat.shiftRight (cat S cs) (S * i)) (Nat.pow 2 S)) = true
  | [], _, _, _, ty, hty => absurd hty (Nat.not_lt_zero _)
  | t :: T, ty0, a, h, ty, hty => by
    intro o ho p hp i hi hb
    have h' : prs m (fun i j x => bits (fun q => fc (Nat.mod (Nat.shiftRight (cat S cs) (Nat.mul S q)) (Nat.pow 2 S)) (kid N n t ty0 true i j)) m x) PR a (fun a1 =>
      prs m (fun i j x => bits (fun q => fc (Nat.mod (Nat.shiftRight (cat S cs) (Nat.mul S q)) (Nat.pow 2 S)) (kid N n t ty0 false i j)) m x) PR a1 fun a2 =>
        surv N n S m (cat S cs) PR T (Nat.succ ty0) a2) = true := h
    obtain ⟨h1, a1, h2, ha1⟩ := prs_use _ _ _ h'
    obtain ⟨h3, a2, h4, ha2⟩ := prs_use _ _ _ h2
    cases ty with
    | zero =>
      have hcase : o = 0 ∨ o = 1 := by omega
      rcases hcase with rfl | rfl
      · obtain ⟨x, hx, hk⟩ := h1 p hp i hi (by rw [← hb]; congr 1; ring)
        have := bits_use m x hk i hx
        rw [fc_eq] at this
        exact this
      · obtain ⟨x, hx, hk⟩ := h3 p hp i hi (by rw [ha1, ← hb]; congr 1; ring)
        have := bits_use m x hk i hx
        rw [fc_eq] at this
        exact this
    | succ ty =>
      have := surv_use T (Nat.succ ty0) a2 h4 ty (by simpa using hty) o ho p hp i hi
        (by rw [ha2, ha1, ← hb]; congr 1; ring)
      rw [show ty0 + (ty + 1) = Nat.succ ty0 + ty by omega]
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

theorem kid_use {N n ty i j c : ℕ} {o : Bool} {t : List (ℕ × BinaryTree ℕ)} (h : kid N n t ty o i j c = true)
    (hc : (St N (n + 2) c).card = n + 2) (hi : i < n + 2) (hj : j < n + 2) (hij : i < j) :
    ∃ p ∈ t, ∃ c', tmem p.2 c' = true ∧
      St N (lv n ty) c' = chd ty (St N (n + 2) c) (fld N c i) (fld N c j) (wop o (fld N c i) (fld N c j)) := by
  unfold kid at h
  rw [fc_eq, fc_eq, fc_eq] at h
  set g := (bif o then Nat.land (fld N c i) (fld N c j) else Nat.lor (fld N c i) (fld N c j)) with hg
  have hgo : g = wop o (fld N c i) (fld N c j) := by cases o <;> rfl
  have hgl : g < 2 ^ N := by rw [hgo]; exact wop_lt o (fld_lt _ _ _) (fld_lt _ _ _)
  rw [← hgo]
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
    have hfi : fld N (rem N c j) i = fld N c i := by rw [fld_rem, if_pos hij]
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

theorem tk_getD : ∀ (l : List ℕ) (n q : ℕ), q < n → (tk n l).getD q 0 = l.getD q 0
  | [], n, q, _ => rfl
  | x :: l, n, q, hq => by
    show (bif Nat.beq n 0 then [] else x :: tk (Nat.pred n) l).getD q 0 = _
    cases hn : Nat.beq n 0 with
    | true => have := Nat.eq_of_beq_eq_true hn; omega
    | false =>
      rw [cond_false]
      cases q with
      | zero => rfl
      | succ q =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact tk_getD l _ q (by show q < n - 1; omega)

def kp (ty u v s : ℕ) : Bool :=
  !((decide (ty = 0 ∨ ty = 1) && decide (u = s)) || (decide (ty = 0 ∨ ty = 2) && decide (v = s)))

theorem keep_bit {L1 a b e ty o u v s : ℕ} (he : e < L1) (hty : ty < 4) (ho : o < 2) (ha : a.testBit e = decide (u = s))
    (hb : b.testBit e = decide (v = s)) : ((keeps L1 a b).getD (2 * ty + o) 0).testBit e = kp ty u v s := by
  unfold keeps kp
  rw [fc_eq, fc_eq, fc_eq, fc_eq]
  have h0 : (Nat.xor (Nat.sub (Nat.pow 2 L1) 1) (Nat.lor a b)).testBit e = !(decide (u = s) || decide (v = s)) := by
    rw [tx, one_bit, tor, ha, hb, decide_eq_true he, Bool.true_xor]
  have h1 : (Nat.xor (Nat.sub (Nat.pow 2 L1) 1) a).testBit e = !decide (u = s) := by
    rw [tx, one_bit, ha, decide_eq_true he, Bool.true_xor]
  have h2 : (Nat.xor (Nat.sub (Nat.pow 2 L1) 1) b).testBit e = !decide (v = s) := by
    rw [tx, one_bit, hb, decide_eq_true he, Bool.true_xor]
  have h3 : (Nat.sub (Nat.pow 2 L1) 1).testBit e = true := by rw [one_bit, decide_eq_true he]
  interval_cases ty <;> interval_cases o <;>
    first
    | exact h0.trans (by simp)
    | exact h1.trans (by simp)
    | exact h2.trans (by simp)
    | exact h3.trans (by simp)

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
    (¬ ∃ a ∈ P, ∃ b ∈ Q, ∀ j, (B e a j && B e b j) = false) ∧ (C ≤ 1 → ¬ ∃ i j, i ≠ j ∧ Cf e P Q i j) ∧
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
  have hcr : ∀ a ∈ P, ∀ b ∈ Q, ∀ j, Cr e a b j → ∃ x y, x < N ∧ y < N ∧ G.testBit x = true ∧ G.testBit y = false ∧
      (∀ j, B e a j = (ω j).testBit x) ∧ (∀ j, B e b j = true → (ω j).testBit y = false) ∧ ω j ∈ T ∧ (ω j).testBit x = true ∧
      (ω j).testBit y = false ∧ ∀ i, (ω i).testBit x = true → (ω i).testBit y = false → i = j := by
    intro a ha b hb j hj
    obtain ⟨x, hx, hGx, hax⟩ := hP a ha
    obtain ⟨y, hy, hGy, hby⟩ := hQ b hb
    obtain ⟨q1, q2⟩ := hj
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
    have crx : ∀ q (b : List ℕ), b ∈ Q → Cr e a b q → Crit N G false T (ω q) xa ∧ (ω q).testBit xa = true := by
      intro q b hb hc'
      obtain ⟨yb, hyb, gyb, hbb⟩ := hQ b hb
      obtain ⟨q1, q2⟩ := hc'
      rw [Bool.and_eq_true, hpa] at q1
      refine ⟨⟨hxa, yb, hyb, by rw [gxa, gyb]; rfl, (hg _ _ _ gxa).2 ⟨q1.1, (hbb q).1 q1.2⟩, fun c hcT hcq hgd => ?_⟩, q1.1⟩
      obtain ⟨r, rfl⟩ := h1 c hcT
      obtain ⟨g1, g2⟩ := (hg _ _ _ gxa).1 hgd
      exact hcq (by rw [q2 r (by rw [hpa, g1, (hbb r).2 (hne r _ g1) g2]; rfl)])
    have cry : ∀ q (a : List ℕ), a ∈ P → Cr e a d q → Crit N G false T (ω q) y3 ∧ (ω q).testBit y3 = false := by
      intro q a ha hc'
      obtain ⟨x, hx, gx, hax⟩ := hP a ha
      obtain ⟨q1, q2⟩ := hc'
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
def Dead (N G k l : ℕ) (t : BinaryTree ℕ) : Prop :=
  ∀ c, tmem t c = true → (St N l c).card = l → ¬ Live N G k 0 (St N l c)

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

set_option maxHeartbeats 4000000 in
theorem chunk_use {N G l n S s np nt k : ℕ} {PR : List (ℕ × ℕ)} {SN PX PY : List ℕ} {Ls : List (List (ℕ × BinaryTree ℕ))}
    {t : BinaryTree ℕ} (h : chunk N l S s np nt PR SN PX PY Ls t = true) (hln : l = n + 2) (hsl : s + l = k + 3)
    (hSN : SN = List.range l) (hnp : PR.length = np)
    (hPR : ∀ j < l, ∀ i < j, ∃ p < np, PR.getD p (0, 0) = (i, j))
    (hPX : ∀ x ∈ PX, x < N ∧ G.testBit x = true) (hPY : ∀ y ∈ PY, y < N ∧ G.testBit y = false)
    (hcov : ∀ x < N, x ∈ PX ∨ x ∈ PY) (hnt : Ls.length = nt) (hnt4 : nt ≤ 4) (hnt1 : 1 ≤ nt) (hnt3 : 2 ≤ s → 3 ≤ nt)
    (hnt5 : 3 ≤ s → 4 ≤ nt) (hD : ∀ ty < nt, ∀ p ∈ Ls.getD ty [], Dead N G k (lv n ty) p.2) : Dead N G (k + 1) l t := by
  subst hln
  intro c hmem hcard hL
  set cs := flat t [] with hcs
  have hcm : c ∈ cs := mem_flat t [] c hmem
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hcm
  have hcD : cs.getD i 0 = c := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hci
  set m := cs.length with hm
  set T := St N (n + 2) c with hT
  have hTlt : ∀ w ∈ T, w < 2 ^ N := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := mem_St.1 hw
    exact fld_lt _ _ _
  have key : ∀ u v, u < v → v < n + 2 → ∀ o : Bool, wop o (fld N c u) (fld N c v) ∉ T → 0 < wop o (fld N c u) (fld N c v) →
      wop o (fld N c u) (fld N c v) ≠ 2 ^ N - 1 → ∀ ty < 4,
      ¬ Live N G k 0 (chd ty T (fld N c u) (fld N c v) (wop o (fld N c u) (fld N c v))) := by
    intro u v huv hv o hgT hg0 hg1 ty hty4 hL'
    set g := wop o (fld N c u) (fld N c v) with hg
    set a := fld N c u with ha
    set b := fld N c v with hb
    have haT : a ∈ T := mem_St.2 ⟨u, by omega, rfl⟩
    have hbT : b ∈ T := mem_St.2 ⟨v, hv, rfl⟩
    have hab : a ≠ b := fun e => by have := St_inj hcard (by omega) hv e; omega
    have hglt : g < 2 ^ N := wop_lt o (fld_lt _ _ _) (fld_lt _ _ _)
    have hcd : (chd ty T a b g).card = lv n ty := by
      unfold chd lv
      split_ifs
      · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase q)),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab, haT⟩), Finset.card_erase_of_mem hbT, hcard]; omega
      · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase q), Finset.card_erase_of_mem haT, hcard]; omega
      · rw [Finset.card_insert_of_notMem fun q => hgT (Finset.mem_of_mem_erase q), Finset.card_erase_of_mem hbT, hcard]; omega
      · rw [Finset.card_insert_of_notMem hgT, hcard]
    obtain ⟨hk1, hfit⟩ := hL'.fit
    rw [hcd] at hk1 hfit
    rcases hfit with ⟨_, hsep, hcol⟩ | ⟨h0, _⟩
    swap
    · exact absurd h0 (by omega)
    have hty : ty < nt := by
      have : ty = 0 ∨ ty = 1 ∨ ty = 2 ∨ ty = 3 := by omega
      unfold lv at hk1
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · have := hnt3 (by simp at hk1; omega); omega
      · have := hnt3 (by simp at hk1; omega); omega
      · have := hnt5 (by simp at hk1; omega); omega
    obtain ⟨p, hp, hpe⟩ := hPR v hv u huv
    set oi := if o = true then 0 else 1 with hoi
    have hoi2 : oi < 2 := by rw [hoi]; split_ifs <;> omega
    have hpl : p < PR.length := by rw [hnp]; exact hp
    set e1 := p * m + i with he1
    set L1 := m * np with hL1
    set e2 := oi * L1 + e1 with he2
    set e := ty * (2 * L1) + e2 with he
    have hmul : ∀ a b m r : ℕ, a < b → r < m → a * m + r < b * m := fun a b m r h h' =>
      lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right m (Nat.succ_le_of_lt h))
    have hl1 : e1 < L1 := by rw [he1, hL1, Nat.mul_comm m np]; exact hmul p np m i hp hi
    have hl2 : e2 < 2 * L1 := hmul oi 2 L1 e1 hoi2 hl1
    have hleM : e < 2 * L1 * nt := by rw [Nat.mul_comm (2 * L1) nt]; exact hmul ty nt (2 * L1) e2 hty hl2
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
    obtain ⟨KP, h, _, hKP⟩ := zipk_use _ _ _ _ h
    have hSg : ∀ s, s < n + 2 → SN.getD s 0 = s := fun s hs => by rw [hSN]; simp [List.getD_eq_getElem?_getD, hs]
    have hSl : SN.length = n + 2 := by rw [hSN, List.length_range]
    set IA := SN.map fun s => pat Prod.fst cs.length s PR with hIA
    set IB := SN.map fun s => pat Prod.snd cs.length s PR with hIB
    have hAb : ∀ s, s < n + 2 → B e1 IA s = decide (u = s) := by
      intro s hs
      rw [B, hIA, getD_map _ _ _ (by rw [hSl]; exact hs), hSg s hs, he1, pat_bit hi _ _ _ hpl, hpe]
    have hBb : ∀ s, s < n + 2 → B e1 IB s = decide (v = s) := by
      intro s hs
      rw [B, hIB, getD_map _ _ _ (by rw [hSl]; exact hs), hSg s hs, he1, pat_bit hi _ _ _ hpl, hpe]
    have hKb : ∀ s, s < n + 2 → B e KP s = kp ty u v s := by
      intro s hs
      have hidx : e = (2 * ty + oi) * L1 + e1 := by rw [he, he2]; ring
      rw [B, (hKP s).1 (by rw [hIA, List.length_map, hSl]; exact hs), hidx]
      show (cat L1 _).testBit _ = _
      rw [cat_bit hl1, tk_getD _ _ _ (by show 2 * ty + oi < 2 * nt; omega)]
      exact keep_bit hl1 hty4 hoi2 (hAb s hs) (hBb s hs)
    have hMe : (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 2 (Nat.mul cs.length np)) nt)) 1).testBit e = true := by
      rw [one_bit, decide_eq_true_eq]; exact hleM
    have hM2 : (Nat.sub (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np))) 1).testBit e2 = true := by
      rw [one_bit, decide_eq_true_eq]; exact hl2
    have hgbit : ∀ x, x < N → gb N c u v oi x = g.testBit x := by
      intro x hx
      rw [hg, wop_bit, ha, hb, fld_bit, fld_bit, decide_eq_true hx, Bool.true_and, Bool.true_and, hoi]
      cases o <;> rfl
    set ω := slot N c (n + 2) ty u v g with hω
    set Row : List ℕ → ℕ → Prop := fun r x => r.length = n + 3 ∧ ∀ j, B e r j = (ω j).testBit x with hRow
    have hlane : ∀ x, x < N → ∀ ne nz nf k, lane N (cat S cs) (rp S cs.length) (Nat.sub (Nat.pow 2 (Nat.sub S 1)) 1)
        (rp cs.length np) (rp (Nat.mul cs.length np) (Nat.mul 2 nt)) (rp (Nat.mul 2 (Nat.mul cs.length np)) nt)
        (Nat.mul cs.length np) SN IA IB KP x ne nz nf k = true →
        ∃ r ne' nz' nf', k r ne' nz' nf' = true ∧ Row r x ∧ ne'.length = n + 2 ∧
          (∀ s, s < n + 2 → B e2 ne' s = false → B e2 ne s = false ∧ g.testBit x = (fld N c s).testBit x) ∧
          (nz'.testBit e2 = false → nz.testBit e2 = false ∧ g.testBit x = false) ∧
          (nf'.testBit e2 = true → nf.testBit e2 = true ∧ g.testBit x = true) := by
      intro x hx ne nz nf k hk
      obtain ⟨r, ne', nz', nf', q0, q1, q2, q3, q4, q5, q6, q7⟩ :=
        lane_use (ty := ty) (o := oi) (u := u) (v := v) (kp := kp ty u v) hS hlS hSN hi hp hoi2 hty (by omega) hv hx hAb hBb hKb hk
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
    obtain ⟨dead, h, hdead⟩ := ev_use h hMe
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
          obtain ⟨_, q4⟩ := hnf q1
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
          have hna : u ≠ s → fld N c s ≠ a := fun h q => h (St_inj hcard (by omega) hs q.symm)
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
    have hfail := fail (e := e) (ω := ω) (P := P) (Q := Q') hsl1 hsl2
      (by
        intro r hr
        obtain ⟨x, hx, hrow⟩ := hP r hr
        exact ⟨x, (hPX x hx).1, (hPX x hx).2, hrow.2⟩)
      (by
        intro r hr
        obtain ⟨q, hq, hrq⟩ := hQ' r hr
        obtain ⟨y, hy, hrow⟩ := hQ q hq
        refine ⟨y, (hPY y hy).1, (hPY y hy).2, fun j => ⟨fun hb => ?_, fun hj hz => ?_⟩⟩
        · rw [hrq j, Bool.and_eq_true, Bool.not_eq_true', hrow.2 j] at hb; exact hb.2
        · rw [hrq j, hrow.2 j, hz]
          have : j < q.length := by
            rw [hrow.1]
            by_contra hjl
            apply hj
            obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
            show (if s < n + 2 ∧ kp ty u v s = true then fld N c s else 0) = 0
            rw [if_neg (fun q => by omega)]
          simp [this])
      hsep hcol
    have hdead0 : dead.testBit e = false := by
      rw [Bool.eq_false_iff]
      intro hd
      have hmask : ∀ (z0 z1 z2 z3 : Bool), (cat (Nat.mul 2 (Nat.mul cs.length np))
          [bif z0 then Nat.sub (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np))) 1 else 0,
           bif z1 then Nat.sub (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np))) 1 else 0,
           bif z2 then Nat.sub (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np))) 1 else 0,
           bif z3 then Nat.sub (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np))) 1 else 0]).testBit e =
          [z0, z1, z2, z3].getD ty false := by
        intro z0 z1 z2 z3
        rw [show e = ty * Nat.mul 2 (Nat.mul cs.length np) + e2 from rfl, cat_bit (show e2 < Nat.mul 2 (Nat.mul cs.length np) from hl2)]
        interval_cases ty
        · exact if_bit hl2
        · exact if_bit hl2
        · exact if_bit hl2
        · exact if_bit hl2
      have hble : ∀ x y, Nat.ble x y = true → x ≤ y := fun x y h => Nat.le_of_ble_eq_true h
      have hlv : lv n ty = [n + 1, n + 2, n + 2, n + 3].getD ty 0 := by
        unfold lv; interval_cases ty <;> rfl
      rcases hdead hd with q | ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact hfail.1 q
      · rw [hmask] at q1
        refine hfail.2.1 ?_ q2
        rw [hlv]
        interval_cases ty
        · have := hble _ _ q1; show k + 2 - (n + 1) ≤ 1; omega
        · have := hble _ _ q1; show k + 2 - (n + 2) ≤ 1; omega
        · have := hble _ _ q1; show k + 2 - (n + 2) ≤ 1; omega
        · have := hble _ _ q1; show k + 2 - (n + 3) ≤ 1; omega
      · rw [hmask] at q1
        refine hfail.2.2 ?_ q2
        rw [hlv]
        interval_cases ty
        · have := hble _ _ q1; show k + 2 - (n + 1) ≤ 2; omega
        · have := hble _ _ q1; show k + 2 - (n + 2) ≤ 2; omega
        · have := hble _ _ q1; show k + 2 - (n + 2) ≤ 2; omega
        · have := hble _ _ q1; show k + 2 - (n + 3) ≤ 2; omega
    have hdup1 : (Nat.mul (Nat.mod dup (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np)))) (rp (Nat.mul 2 (Nat.mul cs.length np)) nt)).testBit e
        = false := by
      rw [show e = ty * Nat.mul 2 (Nat.mul cs.length np) + e2 from rfl,
        rp_bit (mod_lt' dup _) (show e2 < Nat.mul 2 (Nat.mul cs.length np) from hl2) hty, mod_bit, hdup0, Bool.and_false]
    have hal : (Nat.xor (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 2 (Nat.mul cs.length np)) nt)) 1)
        (Nat.land (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 2 (Nat.mul cs.length np)) nt)) 1) (Nat.lor dead
        (Nat.mul (Nat.mod dup (Nat.pow 2 (Nat.mul 2 (Nat.mul cs.length np)))) (rp (Nat.mul 2 (Nat.mul cs.length np)) nt))))).testBit e
        = true := by
      rw [tx, tl, tor, hMe, hdead0, hdup1]; rfl
    subst hnp
    have hk := surv_use (S := S) (cs := cs) Ls 0 _ h ty (by rw [hnt]; exact hty) oi hoi2 p hpl i hi hal
    rw [hpe, Nat.zero_add] at hk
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
    obtain ⟨q, hq, c', hc', hst⟩ := kid_use (n := n) hk (by rw [hSt]; exact hcard) (by omega) hv huv
    rw [hSt, hc0c u (by omega), hc0c v hv] at hst
    have hob : (Nat.beq oi 0) = o := by rw [hoi]; cases o <;> rfl
    rw [hob] at hst
    have := hD ty hty q hq c' hc' (by rw [hst]; exact hcd)
    rw [hst] at this
    exact this hL'
  rcases hL with ⟨_, hTG⟩ | ⟨o, a, ha, b, hb, hab, hg, h0, h1, hl⟩ | ⟨m', hm', _⟩
  · rw [hTG, Finset.card_singleton] at hcard; omega
  · obtain ⟨u, hu, rfl⟩ := mem_St.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_St.1 hb
    rcases Nat.lt_trichotomy u v with huv | huv | huv
    · have hkey := key u v huv hv o hg h0 h1
      rcases hl with hl | hl | hl
      · exact hkey 3 (by omega) hl
      · exact hkey 2 (by omega) hl
      · rw [Finset.erase_right_comm] at hl; exact hkey 0 (by omega) hl
    · exact hab (by rw [huv])
    · rw [wop_comm] at hg h0 h1 hl
      have hkey := key v u huv hu o hg h0 h1
      rcases hl with hl | hl | hl
      · exact hkey 3 (by omega) hl
      · exact hkey 1 (by omega) hl
      · exact hkey 0 (by omega) hl
  · omega

def ns (O : ℕ) : List Gate → List ℕ → ℕ
  | [], _ => 0
  | g :: gs, W => (if ∃ i ∈ g.inputs, W.getD i 0 = 0 then 0 else 1) + ns O gs (W ++ [gw O W g])

theorem gw_stale {N : ℕ} (W : List ℕ) (hW : ∀ w ∈ W, w < 2 ^ N) (g : Gate) (h : g.op = .and ∨ g.op = .or)
    (hl : g.inputs.length ≤ 2) (hz : ∃ i ∈ g.inputs, W.getD i 0 = 0) : gw (2 ^ N - 1) W g = 0 ∨ gw (2 ^ N - 1) W g ∈ W := by
  obtain ⟨op, is⟩ := g
  simp only at h hl hz
  obtain ⟨i, hi, hz⟩ := hz
  have hmem : ∀ j, W.getD j 0 = 0 ∨ W.getD j 0 ∈ W := fun j => by
    by_cases hj : W.getD j 0 = 0
    · exact .inl hj
    · exact .inr (getD_mem W j hj)
  match is, hl with
  | [], _ => exact absurd hi List.not_mem_nil
  | [a], _ =>
    have ha : i = a := by simpa using hi
    rw [ha] at hz
    left
    rcases h with h | h <;> subst h
    · show W.getD a 0 &&& (2 ^ N - 1) = 0
      rw [hz, Nat.zero_and]
    · show W.getD a 0 ||| 0 = 0
      rw [hz]; rfl
  | [a, b], _ =>
    have hab : i = a ∨ i = b := by simpa using hi
    rcases h with h | h <;> subst h
    · left
      show W.getD a 0 &&& (W.getD b 0 &&& (2 ^ N - 1)) = 0
      rw [andO (getD_lt W hW b)]
      rcases hab with e | e <;> rw [e] at hz <;> rw [hz]
      · rw [Nat.zero_and]
      · rw [Nat.and_zero]
    · show W.getD a 0 ||| (W.getD b 0 ||| 0) = 0 ∨ W.getD a 0 ||| (W.getD b 0 ||| 0) ∈ W
      rw [Nat.or_zero]
      rcases hab with e | e <;> rw [e] at hz <;> rw [hz]
      · rw [Nat.zero_or]; exact hmem b
      · rw [Nat.or_zero]; exact hmem a

theorem live_of_run0 {N out G : ℕ} : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) → (∀ w ∈ W, w < 2 ^ N) →
    G = (run (2 ^ N - 1) gs W).getD out 0 → 0 < G → G ≠ 2 ^ N - 1 →
    ∃ T : Finset ℕ, (∀ w ∈ T, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1) ∧ Live N G (ns (2 ^ N - 1) gs W) 0 T
  | [], W, _, _, hG, h0, h1 => by
    refine ⟨{G}, ?_, Live.leaf _⟩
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
    obtain ⟨T, hT, hL⟩ := live_of_run0 (out := out) gs (W ++ [gw (2 ^ N - 1) W g]) (fun g h => hg g (by simp [h])) hW' hG h0 h1
    have keep : gw (2 ^ N - 1) W g ∈ W ∨ gw (2 ^ N - 1) W g ∉ T → ∀ w ∈ T, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1 := by
      intro hx w hw
      obtain ⟨q, p, r⟩ := hT w hw
      refine ⟨?_, p, r⟩
      rcases List.mem_append.1 q with h | h
      · exact h
      · have e := List.mem_singleton.1 h
        subst e
        rcases hx with hx | hx
        · exact hx
        · exact absurd hw hx
    show ∃ T : Finset ℕ, _ ∧ Live N G ((if ∃ i ∈ g.inputs, W.getD i 0 = 0 then 0 else 1) + ns (2 ^ N - 1) gs (W ++ [gw (2 ^ N - 1) W g])) 0 T
    by_cases hz : ∃ i ∈ g.inputs, W.getD i 0 = 0
    · rw [ite_eq_left hz, Nat.zero_add]
      refine ⟨T, keep ?_, hL⟩
      rcases gw_stale W hW g gop glen hz with h | h
      · right
        intro q
        have := (hT _ q).2.1
        omega
      · exact .inl h
    · rw [ite_eq_right hz, Nat.add_comm]
      have hnew := gw_new W hW g (gop.imp id Or.inl) glen
      generalize gw (2 ^ N - 1) W g = x at *
      by_cases hx : x ∈ W ∨ x ∉ T
      · exact ⟨T, keep hx, hL.succ⟩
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
        rcases hnew with ⟨a, b, aW, bW, ab, a0, b0, a1, b1, hop⟩ | ⟨hnot, _⟩
        · obtain ⟨o, hop⟩ : ∃ o, x = wop o a b := by
            rcases hop with h | h
            · exact ⟨true, h⟩
            · exact ⟨false, h⟩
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
          refine ⟨insert a (insert b R), hTT, Or.inr (Or.inl ?_)⟩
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
        · rw [hnot] at gop
          rcases gop with q | q <;> cases q

theorem ns_le (O : ℕ) : ∀ (gs : List Gate) (W : List ℕ), ns O gs W ≤ gs.length
  | [], _ => Nat.le_refl 0
  | g :: gs, W => by
    have := ns_le O gs (W ++ [gw O W g])
    unfold ns
    rw [List.length_cons]
    split_ifs <;> omega

theorem getD_app (W : List ℕ) (x : ℕ) {i : ℕ} (hi : i < W.length) : (W ++ [x]).getD i 0 = W.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem lt_app (W : List ℕ) (x : ℕ) {i : ℕ} (hi : i < W.length) : i < (W ++ [x]).length := by
  rw [List.length_append, List.length_singleton]; omega

theorem ns_lt (O : ℕ) {i : ℕ} : ∀ (gs : List Gate) (W : List ℕ), i < W.length → W.getD i 0 = 0 → (∃ g ∈ gs, i ∈ g.inputs) →
    ns O gs W + 1 ≤ gs.length
  | [], _, _, _, h => by obtain ⟨g, hg, _⟩ := h; exact absurd hg List.not_mem_nil
  | g :: gs, W, hi, hz, h => by
    by_cases hg : i ∈ g.inputs
    · have := ns_le O gs (W ++ [gw O W g])
      unfold ns
      rw [List.length_cons, ite_eq_left ⟨i, hg, hz⟩]
      omega
    · have := ns_lt O gs (W ++ [gw O W g]) (lt_app W _ hi) (by rw [getD_app W _ hi, hz]) (by
        obtain ⟨g', hg', hi'⟩ := h
        rcases List.mem_cons.1 hg' with rfl | q
        · exact absurd hi' hg
        · exact ⟨g', q, hi'⟩)
      unfold ns
      rw [List.length_cons]
      split_ifs <;> omega

theorem run_getD (O : ℕ) {i : ℕ} : ∀ (gs : List Gate) (W : List ℕ), i < W.length → (run O gs W).getD i 0 = W.getD i 0
  | [], _, _ => rfl
  | g :: gs, W, hi => by
    show (run O gs (W ++ [gw O W g])).getD i 0 = _
    rw [run_getD O gs _ (lt_app W _ hi), getD_app W _ hi]

theorem mono_run {iz : ℕ} : ∀ (gs : List Gate) (W W' : List Bool),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) → (∀ g ∈ gs, iz ∉ g.inputs) → W.length = W'.length →
    (∀ i, i ≠ iz → W.getD i false = true → W'.getD i false = true) → ∀ i, i ≠ iz →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W').getD i false = true
  | [], _, _, _, _, _, h, i, hi, hb => h i hi hb
  | g :: gs, W, W', hop, hno, hl, h, i, hi, hb => by
    refine mono_run gs (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
      (W' ++ [g.op.eval (g.inputs.map fun i => W'.getD i false)]) (fun g hg => hop g (by simp [hg]))
      (fun g hg => hno g (by simp [hg])) (by simp [hl]) ?_ i hi hb
    intro j hj hjb
    rcases Nat.lt_trichotomy j W.length with q | q | q
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left q, ← List.getD_eq_getElem?_getD] at hjb
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ q), ← List.getD_eq_getElem?_getD]
      exact h j hj hjb
    · rw [List.getD_eq_getElem?_getD, q, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hjb
      rw [List.getD_eq_getElem?_getD, q, hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      have hno := hno g (by simp)
      have hop := hop g (by simp)
      simp only [List.getElem?_cons_zero, Option.getD_some] at hjb ⊢
      rcases hop with e | e <;> rw [e] at hjb ⊢ <;> simp only [GateOp.eval] at hjb ⊢
      · rw [List.all_eq_true] at hjb ⊢
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact h a (fun e => hno (e ▸ ha)) (hjb _ (List.mem_map.2 ⟨a, ha, rfl⟩))
      · rw [List.any_eq_true] at hjb ⊢
        obtain ⟨b, hb, hbt⟩ := hjb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, h a (fun e => hno (e ▸ ha)) hbt⟩
    · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)] at hjb
      exact absurd hjb Bool.false_ne_true

theorem reads {C : Circuit} {iz : ℕ} (hop : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (ho : C.output ≠ iz) {p q : List Bool}
    (hl : p.length = q.length) (h : ∀ i < p.length, i ≠ iz → p.getD i false = true → q.getD i false = true)
    (hp : C.eval p = true) (hq : C.eval q = false) : ∃ g ∈ C.gates, iz ∈ g.inputs := by
  by_contra hn
  push_neg at hn
  have := mono_run C.gates p q hop hn hl (fun i hi hb => by
    by_cases hip : i < p.length
    · exact h i hip hi hb
    · rw [List.getD_eq_default _ _ (by omega)] at hb; exact absurd hb Bool.false_ne_true) C.output ho hp
  have hq' : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) q).getD C.output false = false := hq
  rw [this] at hq'
  exact Bool.false_ne_true hq'.symm

theorem goal_run {N G : ℕ} {C : Circuit} {BX : List ℕ} (hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hBX : ∀ w ∈ BX, w < 2 ^ N) (hG : G < 2 ^ N) (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p) :
    G = (run (2 ^ N - 1) C.gates BX).getD C.output 0 := by
  have hrl : ∀ gs W, (∀ w ∈ W, w < 2 ^ N) → ∀ w ∈ run (2 ^ N - 1) gs W, w < 2 ^ N := by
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
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < N
  · rw [← hev t ht]
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
    rw [run_bit ht C.gates BX (fun g h => (hg g h).1.imp id Or.inl), gd]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_lt _ (hrl C.gates BX hBX) _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem core {N K l G c : ℕ} {t : BinaryTree ℕ} {BX : List ℕ} {C : Circuit}
    (hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) (hBX : ∀ w ∈ BX, w < 2 ^ N)
    (hG : G < 2 ^ N ∧ 0 < G ∧ G ≠ 2 ^ N - 1) (hev : ∀ p < N, C.eval (BX.map fun w => w.testBit p) = G.testBit p)
    (hns : ns (2 ^ N - 1) C.gates BX ≤ K)
    (hnec : ∀ w ∈ BX, 0 < w → ∃ x < N, ∃ y < N, G.testBit x = true ∧ G.testBit y = false ∧
      ∀ w' ∈ BX, w' ≠ w → (w'.testBit x && !w'.testBit y) = false)
    (hT : ∀ w ∈ BX, 0 < w → w ∈ St N l c) (hT' : ∀ r < l, fld N c r ∈ BX ∧ 0 < fld N c r) (hc : (St N l c).card = l)
    (hm : tmem t c = true) (hD : Dead N G K l t) : False := by
  obtain ⟨T, hTW, hL⟩ := live_of_run0 C.gates BX hg hBX (goal_run hg hBX hG.1 hev) hG.2.1 hG.2.2
  have hsep := Live.sep _ _ _ hL false fun _ => rfl
  have hST : T = St N l c := by
    ext w
    constructor
    · intro h
      obtain ⟨h1, h2, _⟩ := hTW w h
      exact hT w h1 h2
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_St.1 h
      obtain ⟨h1, h2⟩ := hT' r hr
      by_contra hn
      obtain ⟨x, hx, y, hy, gx, gy, hall⟩ := hnec _ h1 h2
      obtain ⟨w', hw', hgd⟩ := hsep x hx y hy (by rw [gx, gy]; rfl)
      have h3 := hall w' (hTW w' hw').1 fun e => hn (e ▸ hw')
      unfold Good good at hgd
      rw [gx] at hgd
      revert hgd h3
      cases w'.testBit x <;> cases w'.testBit y <;> simp
  exact hD c hm hc (hST ▸ hL.le hns)

theorem hD1 {N G k n : ℕ} {a : List (ℕ × BinaryTree ℕ)} (ha : ∀ p ∈ a, Dead N G k (n + 1) p.2) :
    ∀ ty < 1, ∀ p ∈ [a].getD ty [], Dead N G k (lv n ty) p.2 := by
  intro ty h
  interval_cases ty
  exact ha

theorem hD3 {N G k n : ℕ} {a b : List (ℕ × BinaryTree ℕ)} (ha : ∀ p ∈ a, Dead N G k (n + 1) p.2)
    (hb : ∀ p ∈ b, Dead N G k (n + 2) p.2) : ∀ ty < 3, ∀ p ∈ [a, b, b].getD ty [], Dead N G k (lv n ty) p.2 := by
  intro ty h
  interval_cases ty
  · exact ha
  · exact hb
  · exact hb

theorem hD4 {N G k n : ℕ} {a b d : List (ℕ × BinaryTree ℕ)} (ha : ∀ p ∈ a, Dead N G k (n + 1) p.2)
    (hb : ∀ p ∈ b, Dead N G k (n + 2) p.2) (hd : ∀ p ∈ d, Dead N G k (n + 3) p.2) :
    ∀ ty < 4, ∀ p ∈ [a, b, b, d].getD ty [], Dead N G k (lv n ty) p.2 := by
  intro ty h
  interval_cases ty
  · exact ha
  · exact hb
  · exact hb
  · exact hd

theorem dnil {N G k l : ℕ} : ∀ p ∈ ([] : List (ℕ × BinaryTree ℕ)), Dead N G k l p.2 :=
  fun _ h => absurd h List.not_mem_nil

theorem dcons {N G k l x : ℕ} {t : BinaryTree ℕ} {L : List (ℕ × BinaryTree ℕ)} (h : Dead N G k l t)
    (hL : ∀ p ∈ L, Dead N G k l p.2) : ∀ p ∈ (x, t) :: L, Dead N G k l p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | q
  · exact h
  · exact hL p q

def z : BinaryTree ℕ := .nil

def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node c l r

def f (c : ℕ) : BinaryTree ℕ := .node c .nil .nil

def G : ℕ := 965392

def BX : List ℕ := [1015808, 31744, 992, 31, 541200, 270600, 135300, 67650, 33825]

def PX : List ℕ := [4, 8, 9, 11, 12, 13, 15, 17, 18, 19]

def PY : List ℕ := [0, 1, 2, 3, 5, 6, 7, 10, 14, 16]

theorem hPX : ∀ x ∈ PX, x < 20 ∧ G.testBit x = true := by decide +kernel

theorem hPY : ∀ x ∈ PY, x < 20 ∧ G.testBit x = false := by decide +kernel

theorem hcov : ∀ x < 20, x ∈ PX ∨ x ∈ PY := by decide +kernel

def PR5 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def SN5 : List ℕ := [0, 1, 2, 3, 4]

theorem hSN5 : SN5 = List.range 5 := by decide +kernel

theorem hPR5 : ∀ j < 5, ∀ i < j, ∃ p < 10, PR5.getD p (0, 0) = (i, j) := by decide +kernel

def PR6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def SN6 : List ℕ := [0, 1, 2, 3, 4, 5]

theorem hSN6 : SN6 = List.range 6 := by decide +kernel

theorem hPR6 : ∀ j < 6, ∀ i < j, ∃ p < 15, PR6.getD p (0, 0) = (i, j) := by decide +kernel

def PR7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def SN7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

theorem hSN7 : SN7 = List.range 7 := by decide +kernel

theorem hPR7 : ∀ j < 7, ∀ i < j, ∃ p < 21, PR7.getD p (0, 0) = (i, j) := by decide +kernel

def PR8 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def SN8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

theorem hSN8 : SN8 = List.range 8 := by decide +kernel

theorem hPR8 : ∀ j < 8, ∀ i < j, ∃ p < 28, PR8.getD p (0, 0) = (i, j) := by decide +kernel

def PR9 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

def SN9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem hSN9 : SN9 = List.range 9 := by decide +kernel

theorem hPR9 : ∀ j < 9, ∀ i < j, ∃ p < 36, PR9.getD p (0, 0) = (i, j) := by decide +kernel

def PR10 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]

def SN10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem hSN10 : SN10 = List.range 10 := by decide +kernel

theorem hPR10 : ∀ j < 10, ∀ i < j, ∃ p < 45, PR10.getD p (0, 0) = (i, j) := by decide +kernel

def a_4_5 : List (List (ℕ × BinaryTree ℕ)) := [[]]

theorem u_4_5 (t : BinaryTree ℕ) (hc : chunk 20 5 100 1 10 1 PR5 SN5 PX PY a_4_5 t = true) : Dead 20 G 4 5 t :=
  chunk_use (n := 3) (k := 3) hc rfl rfl hSN5 rfl hPR5 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 dnil)

def t_4_5_0 : BinaryTree ℕ := (n 0x2109F421088FFF1F8BE2FFE10 (n 0x1085F42108AFFF5F93E4FFE10 (f 0x1F42108AFFF5F9BE6FFE10) z) (f 0x421086319F8FE31F8BE2FFE10))

theorem d_4_5_0 : Dead 20 G 4 5 t_4_5_0 := u_4_5 _ (by decide +kernel)

def T_4_5 : List (ℕ × BinaryTree ℕ) := [(0x421086319F8FE31F8BE2FFE10, t_4_5_0)]

theorem D_4_5 : ∀ p ∈ T_4_5, Dead 20 G 4 5 p.2 := dcons d_4_5_0 dnil

def a_5_5 : List (List (ℕ × BinaryTree ℕ)) := [[], T_4_5, T_4_5]

theorem u_5_5 (t : BinaryTree ℕ) (hc : chunk 20 5 100 2 10 3 PR5 SN5 PX PY a_5_5 t = true) : Dead 20 G 5 5 t :=
  chunk_use (n := 3) (k := 4) hc rfl rfl hSN5 rfl hPR5 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 dnil D_4_5)

def t_5_5_0 : BinaryTree ℕ := (n 0x7C00318DF6A10884210F83E0 (f 0x7C00318DF42108AC210F83E0) (f 0x2109F421088FE31F8BE2FFE10))

theorem d_5_5_0 : Dead 20 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel)

def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0x2109F421088FE31F8BE2FFE10, t_5_5_0)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 20 G 5 5 p.2 := dcons d_5_5_0 dnil

def a_5_6 : List (List (ℕ × BinaryTree ℕ)) := [T_4_5]

theorem u_5_6 (t : BinaryTree ℕ) (hc : chunk 20 6 120 1 15 1 PR6 SN6 PX PY a_5_6 t = true) : Dead 20 G 5 6 t :=
  chunk_use (n := 4) (k := 4) hc rfl rfl hSN6 rfl hPR6 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 D_4_5)

def t_5_6_0 : BinaryTree ℕ := (n 0x87E12109F4210887E10F8BE2FFE10 (n 0x3E02109F421088FE31F8BE2FFE10 (n 0x1F31BE642108AFFF5F8000FFE10 (n 0x1F213E4421088FFF1F8842FFE10 (n 0x1F21084421088FFF1F8BE2FFE10 (n 0x1F1084242108AFFF5F93E4FFE10 (f 0x1F0842142108A7FF4F9BE6FFE10) z) (n 0x1F213E4421088FE31F9BE6FFE10 (f 0x1F213E4421088FE31F8BE2FFE10) z)) (n 0x1F297E54210887E10F9BE6FFE10 (n 0x1F297E54210887E10F9BE6FFC00 (f 0x1F213E442108AFFF5F8842FFE10) z) (n 0x1F2FFE54210887E10F8000F9BE6 (f 0x1F2FFE54210884210F9BE6FFC00) z))) (n 0x3E00842121084C7F1FFA95FFFE10 (n 0x1F4210887E10AFFF5F8000F9BE6 (n 0x1F421086318C8FE31F8BE2FFE52 (f 0x1F421086318C8FE31F8BE2FFE10) z) (n 0x3E00842121084C7F18FA95FFFE52 (f 0x3E00842121084C7F18FA95FFFE10) z)) (n 0x3E0084216318CC7F18F885FFFE52 (n 0x3E0084216318CC7F18F885FFFE10 (f 0x3E0084212109FC7F18FA94AFFE10) z) (n 0x3E0084216319FC7F1FF8842FFE10 (f 0x3E0084216319FC7F18F8842FFE10) z)))) (n 0x84211085F213E4C7F18FA108FFE10 (n 0x3E06B5AD739DF87E10C7F18F8000 (n 0x3E0421086319F8FE31F8842FFE10 (n 0x3E0213FF421088FE31F8842FFE10 (f 0x3E02109F421088FFF1F8842FFE10) z) (n 0x3E06B5AD739DF87E10C6318F8000 (f 0x3E06319F6B5AD87E10C7F18F8842) z)) (n 0x3E06B5BF739DF87E10C7F18F8000 (n 0x3E06B5BF739DF87E10C631FF8000 (f 0x3E06B5BF739DF87E10C6318F8000) z) (n 0x842110842633FFA7FF4C7F18F8000 (f 0x3E06B5BF739DF87E10C7F1FF8000) z))) (n 0x842110BE26318CC7F18F801FFFE10 (n 0x84211085F633ECA7FF4C7F18F8000 (n 0x84211085F633EC87E10F93E4FA108 (f 0x84211085F42108A7FF4F93E4FFE10) z) (n 0x842110BE22109FC7F18FA108FFE10 (f 0x842110BE221084C7F18FA11FFFE10) z)) (n 0x84212109F4210887FF0F8BE2FFE10 (n 0x842110BE26319FC7F18F8000FFE10 (f 0x842110BE26319FA7E94C7F18F8000) z) (n 0x84216319F87E10C7F18F8000F8BE2 (f 0x8421421086319F87E10F8BE2FFE10) z))))) (n 0x21084421084211F8FE31F8BE2FFE52 (n 0x1085F421086318C8FE31F83E0FFE10 (n 0x1085F213E4421088FFF1F8000FFE10 (n 0x1085F21084421088FFF1F83E0FFE10 (n 0x10842421086319F8FE31F83E0FFE10 (f 0x108422109F421088FFF1F83E0FFE10) z) (n 0x1085F213E4421088FE31F93E4FFE10 (f 0x1085F213E4421088FE31F83E0FFE10) z)) (n 0x1085F297E54210887E10F93E4FFE10 (n 0x1085F297E54210887E10F93E4FFC00 (f 0x1085F213E442108AFFF5F8000FFE10) z) (n 0x1085F2FFE54210887E10F8000F93E4 (f 0x1085F2FFE54210884210F93E4FFC00) z))) (n 0x10BE2294BF6319F87E10C7F18F8000 (n 0x10BE22109F421088FE31F8BE2FFE10 (n 0x10BE22109F421088FE31F83E0FFE10 (f 0x1085F4210887E10AFFF5F8000F93E4) z) (n 0x10BE2294A56319F87E10C7F18F8000 (f 0x10BE22109F421088FFF1F8000FFE10) z)) (n 0x10BE26319F6B5AD87E10C7F18F8000 (n 0x10BE2421086319F8FE31F8000FFE10 (f 0x10BE2421086319F87E10AFEB5F8000) z) (n 0x21084421084211F8FE31F8BE2FFE10 (f 0x10BE26319F6B5BF87E10C7F18F8000) z)))) (n 0x294A531BE64211F87E10C7F18F8000 (n 0x2109F421085294A8FE31F83E0FFE10 (n 0x21084421088FE31F8BE2F8BFFFFE10 (n 0x21084421088FE31F83E0F8BFFFFE10 (f 0x21084421085295F8FE31F83E0FFE10) z) (n 0x210844211F8FE31C7F18F8000F8BE2 (f 0x21084421088FE31F8BE2F8BFFFFE52) z)) (n 0x213E4213FF421088FE31F8842FFE10 (n 0x2109F421088FE31F83E0F8BE2FFE10 (f 0x2109F4210887E108FFF1F8000F8BE2) z) (n 0x213E44211F8FE31C7F18F8000F8842 (f 0x213E4421084211F8FE31F8842FFE10) z))) (n 0x297E542108633FF87E10F8000F8842 (n 0x297E531BFF4210887E10F8000FA108 (n 0x297E531BE64211F87E10C7F18F8000 (f 0x297E531BE64211F87E10C6318F8000) z) (n 0x297E5421085295F87E10F8000F93E4 (f 0x297E5421084211F87E10F8000F9BE6) z)) (n 0x31BE6421084211F87E10AFFF5F8000 (n 0x31BE6421084211F87E10AFEB5F8000 (f 0x31BE6421084211F87E10AD7F5F8000) z) (f 0x421086319F87E108FE31F8000F8BE2))))))

theorem d_5_6_0 : Dead 20 G 5 6 t_5_6_0 := u_5_6 _ (by decide +kernel)

def T_5_6 : List (ℕ × BinaryTree ℕ) := [(0x421086319F87E108FE31F8000F8BE2, t_5_6_0)]

theorem D_5_6 : ∀ p ∈ T_5_6, Dead 20 G 5 6 p.2 := dcons d_5_6_0 dnil

def a_6_5 : List (List (ℕ × BinaryTree ℕ)) := [[], T_5_5, T_5_5, T_5_6]

theorem u_6_5 (t : BinaryTree ℕ) (hc : chunk 20 5 100 3 10 4 PR5 SN5 PX PY a_6_5 t = true) : Dead 20 G 6 5 t :=
  chunk_use (n := 3) (k := 5) hc rfl rfl hSN5 rfl hPR5 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 dnil D_5_5 D_5_6)

def t_6_5_0 : BinaryTree ℕ := (n 0x10BE22109F421088FE10F8000 (n 0x1085F213E4421088FE10F8000 (n 0x8421213E44291887E10F8000 (f 0x8421213E44210887E10F8810) (f 0x842121BF44210887E10F8000)) (n 0x1085F293E44210887E10F8000 (f 0x1085F213E44A10887E10F8000) z)) (n 0x10BE24A5296319F87E10F8000 (n 0x10BE22909F4210887E10F8000 (f 0x10BE22109F4A10887E10F8000) z) (n 0x297E531BFF4210887E10F8000 (f 0x213E44A5295295F87E10F8000) z)))

theorem d_6_5_0 : Dead 20 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel)

def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0x297E531BFF4210887E10F8000, t_6_5_0)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 20 G 6 5 p.2 := dcons d_6_5_0 dnil

def a_6_6 : List (List (ℕ × BinaryTree ℕ)) := [T_5_5, T_5_6, T_5_6]

theorem u_6_6 (t : BinaryTree ℕ) (hc : chunk 20 6 139 2 15 3 PR6 SN6 PX PY a_6_6 t = true) : Dead 20 G 6 6 t :=
  chunk_use (n := 4) (k := 5) hc rfl rfl hSN6 rfl hPR6 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 D_5_5 D_5_6)

def t_6_6_0 : BinaryTree ℕ := (n 0x842110BE26319F87E10C6318F8000 (n 0x3E0294A54211F739DF87E10F8000 (n 0x3E00FC21210844210887E10F8852 (n 0x1F2FCA531BE64210887E10F8000 (n 0x1F213E42FCA54210887E10F8842 (n 0x1F21084421088FE31F8BE2FFE10 (n 0x1F07C00318C66A10884210F83E0 (f 0x1F07C00318C642108AC210F83E0) z) (f 0x1F21084421088FE31F8BE2FFE52)) (n 0x1F213E4421088FE31F8842FFE10 (f 0x1F213E44210887E10AFEB5F8842) (f 0x1F297E54210887E10F8000F9BE6))) (n 0x3E0038004211F6B5BF84210F8000 (n 0x1F31BE64210887E10AFEB5F8000 (n 0x1F31BE64210887E10AD7F5F8000 (f 0x1F2FFE531BE64210887E10F8000) z) (f 0x1F31BE64210887E10AFFF5F8000)) (n 0x3E007C00318DF6A10884210F8000 (f 0x3E007C00318DF42108AC210F8000) (f 0x3E00FC21210844210887E10F8810)))) (n 0x3E02109F4210887E10AFEB5F8842 (n 0x3E0210944210887E108FE31F8842 (n 0x3E0210844211887E108FE31F8842 (n 0x3E0210844210887E108FE31F8852 (f 0x3E0210844210887E108FE31F8810) z) (f 0x3E0210844291887E108FE31F8000)) (n 0x3E02109F2FCA54210887E10F8842 (f 0x3E0210954210887E108FE31F8842) (f 0x3E02109F4210887E108FE31F8800))) (n 0x3E0218954210887E108FE31F8000 (n 0x3E02109F4290887E108FE31F8000 (f 0x3E02109F421088FE31F8842FFE10) (f 0x3E0218944210887E108FE31F8000)) (n 0x3E0294A5421086319F87E10F8842 (f 0x3E02189F4210887E108FE31F8000) (f 0x3E0294A542108739DF87E10F8000))))) (n 0xBF00FC21210844210887E10F8000 (n 0x3E04A5296318C6319F87E10F8842 (n 0x3E0421086B5AD739DF87E10F8000 (n 0x3E0318DF4210887E10AFEB5F8000 (n 0x3E02FCA5318DF4210887E10F8000 (f 0x3E0294BF42108739DF87E10F8000) z) (f 0x3E0421086319F6B5AD87E10F8842)) (n 0x3E04211F6318C87E108FE31F8842 (f 0x3E0421086B5BF739DF87E10F8000) (f 0x3E04211F6B5BF739DF87E10F8000))) (n 0x3F00FC21210844210887E10F8842 (n 0x3E04A5296319F739DF87E10F8000 (f 0x3E04A5296318C739DF87E10F8000) (f 0x3E04A53F6319F739DF87E10F8000)) (n 0x3F1210844210887E108FE31F8842 (f 0x3F0210844210887E108FE31F8842) (f 0xBE02109F4210887E108FE31F8000)))) (n 0x7C00108422109F6A10884210F83E0 (n 0x7C000842110BF26318CC6318F8000 (n 0x7C00084211085F6318C84210F8300 (n 0xBF1210844210887E108FE31F8000 (f 0xBF0210844210887E108FE31F8000) z) (f 0x7C000842110BE26318CC6318F8010)) (n 0x7C000842110BFF6318C84310F8000 (f 0x7C000842110BFF6318C84210F8100) (f 0x7C00108422109F42108AC210F83E0))) (n 0x7C00297E531BE64210884210F8010 (n 0x7C001085F210846A10884210F83E0 (f 0x7C001085F2108442108AC210F83E0) (f 0x7C0028000318DF4210884210F83E0)) (n 0x7C00297F531BF64210884210F8000 (f 0x7C00297E531BF64210884210F8000) (f 0x7D000842110BFF6318C84210F8000)))))) (n 0x10BE2210944210887E108FE31F8000 (n 0x1085F21084421088FE31F83E0FFE10 (n 0x87E1213E44210887E10F8000F885F (n 0x87E1108426319F87E10C6318F8000 (n 0x84212109F4210887E10F8BE2FFE10 (n 0x84212109F4210887E10F8BE2FFC00 (f 0x842110BE26319F87E10C7F18F8000) z) (f 0x8421421086319F87E10F8000F8BE2)) (n 0x87E12109F4210887E10F8000F8BE2 (f 0x87E11085F6318C87E10C6318F8000) (f 0x87E12109F4210887E10F8842FC210))) (n 0xFC212109F4210887E10F8000F8BE2 (n 0xFC2110BF2210844210887E10F8000 (n 0xFC2110BE2210844210887E10F8010 (f 0x87E1213FF4210887E10F8000F8842) z) (f 0xFC212109F4210884210F8BE2FFC00)) (n 0x10842213E44211F8FE31C7F18F8000 (f 0x108422109F421088FE31F83E0FFE10) (f 0x10842297E542108633FF87E10F8000)))) (n 0x1085F213E4421088FE31C7F18F8000 (n 0x1085F213E44210887E10AD7F5F8000 (n 0x1085F213E44210887E108C7F1F8000 (n 0x1085F213E42FFE54210887E10F8000 (f 0x1085F213E42FCA54210887E10F8000) z) (f 0x1085F213E44210887E108FFF1F8000)) (n 0x1085F213E44210887E10AFFF5F8000 (f 0x1085F213E44210887E10AFEB5F8000) (f 0x1085F213E4421088FE31A7E94F8000))) (n 0x1085F297E54210887E10F8000F93E4 (n 0x1085F297E542108633EC87E10F8000 (f 0x1085F213E4421088FE31F8000FFE10) (f 0x1085F297E54210887E10A53F4F8000)) (n 0x10BE2210844211887E108FE31F8000 (f 0x10BE2210844210887E108FE31F8010) (f 0x10BE2210844211F8FE31C7F18F8000))))) (n 0x10BE24A5296318C6319F87E10F8000 (n 0x10BE22109F421088FE31F8000FFE10 (n 0x10BE22109F4210887E108FE31F8000 (n 0x10BE22109F4210887E108C7F1F8000 (n 0x10BE22109F2FCA54210887E10F8000 (f 0x10BE2210954210887E108FE31F8000) z) (f 0x10BE22109F4210887E108FE10F8000)) (n 0x10BE22109F4210887E10AFEB5F8000 (f 0x10BE22109F4210887E108FFF1F8000) (f 0x10BE22109F421088FE31A7E94F8000))) (n 0x10BE2421086319F6B5AD87E10F8000 (n 0x10BE2294A5421086319F87E10F8000 (f 0x10BE2213FF4210887E108FE31F8000) (f 0x10BE2294BF421086319F87E10F8000)) (n 0x10BE2421086319F87E108C631F8000 (f 0x10BE2421086319F6B5BF87E10F8000) (f 0x10BE2421086319F87E108FE31F8000)))) (n 0x213E4297E54210887E10F8000F885F (n 0x213E4213FF4A5295294A87E10F8000 (n 0x2109F31BE64210887E108FE31F8000 (n 0x10BF3210844210887E108FE31F8000 (f 0x10BF2210844210887E108FE31F8000) z) (f 0x2109F4210887E108FE31F8000F8BE2)) (n 0x213E4294A5421085295F87E10F8000 (f 0x213E4294A5421084211F87E10F8842) (f 0x213E4297E5421085295F87E10F8000))) (n 0x213FF31BE64210887E108FE31F8000 (n 0x213E431BFF421084A52987E10F8000 (f 0x213E431BE64211F4A52987E10F8000) (f 0x213FF297E54210887E10F8000F8842)) (n 0x297E531BE6421084211F87E10F8000 (f 0x294A531BE6421084211F87E10F8000) (f 0x297E531BE64210887E10F8000F801F)))))))

theorem d_6_6_0 : Dead 20 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel)

def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0x297E531BE64210887E10F8000F801F, t_6_6_0)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 20 G 6 6 p.2 := dcons d_6_6_0 dnil

def a_6_7 : List (List (ℕ × BinaryTree ℕ)) := [T_5_6]

theorem u_6_7 (t : BinaryTree ℕ) (hc : chunk 20 7 226 1 21 1 PR7 SN7 PX PY a_6_7 t = true) : Dead 20 G 6 7 t :=
  chunk_use (n := 5) (k := 5) hc rfl rfl hSN7 rfl hPR7 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 D_5_6)

def t_6_7_0 : BinaryTree ℕ := (n 0x3E008421108426318CC7F18F801FFFE10 (n 0x1F108422FFE54210884210F93E4FFC00 (n 0x1F08421213E44210887E10F8BE2FFC00 (n 0x1F003E06318C6B5AD87E10C7F18F8842 (n 0x1F003E021084421088FE31F8BE2FFE52 (n 0x1F003E0084216318CA7E94C7F18F8842 (n 0x1F003E00842121084C7F18FA94AFFE10 (f 0x1F003E0038006B5AD84210C6318F8000) (f 0x1F003E00842121084C7F18FA94AFFE52)) (n 0x1F003E0084216318CC7F18F8842FFE52 (f 0x1F003E0084216318CC7F18F8842FFE10) (f 0x1F003E021084421088FE31F8BE2FFE10))) (n 0x1F003E0421086318C87E10AFEB5F8842 (n 0x1F003E0213E4421088FE31F8842FFE10 (f 0x1F003E021084421088FFF1F8842FFE10) (f 0x1F003E0294A56318C87E10C7F18F8842)) (n 0x1F003E0421086318C8FE31F8842FFE52 (f 0x1F003E0421086318C8FE31F8842FFE10) z))) (n 0x1F084211084242108A7FF4F93E4FFE10 (n 0x1F07C00297E54210887E10F8000F9BE6 (n 0x1F003E06B5AD739CE87E10C7F18F8000 (f 0x1F003E06B5AD739CE87E10C6318F8000) (f 0x1F07C00297E54210884210F9BE6FFC00)) (n 0x1F0842110842213E4C7F18FA108FFE10 (f 0x1F07C002FFE54210884210F8000F9BE6) z)) (n 0x1F0842110BE26318CA7E94C7F18F8000 (n 0x1F0842110842633ECA7FF4C7F18F8000 (f 0x1F0842110842633EC87E10F93E4FA108) (f 0x1F0842110BE221084C7F18FA108FFE10)) (n 0x1F08421210844210887FF0F8BE2FFE10 (f 0x1F0842110BE26318CC7F18F8000FFE10) z)))) (n 0x1F087E1210844210887E10F8BE2FFC00 (n 0x1F0842127FE44210887E10F8000F9BE6 (n 0x1F08421213E44210887FF0F8842FFE10 (n 0x1F08421213E44210887E10F9BE6FFC00 (f 0x1F08421213E44210887E10F8BE2FFE10) (f 0x1F08421213E44210887E10F9BE6FFE10)) (n 0x1F0842127FE44210884210F9BE6FFC00 (f 0x1F08421213E442108A7FF4F8842FFE10) z)) (n 0x1F084214210887E10A7FF4F8000F9BE6 (n 0x1F08421421086318C87E10F8BE2FFE10 (f 0x1F0842131BE642108A7FF4F8000FFE10) (f 0x1F08421421086318C87E10F8BE2FFE52)) (n 0x1F084216318C87E10C7F18F8842F8BE2 (f 0x1F084216318C87E10C7F18F8000F8BE2) z))) (n 0x1F1084221084421088FFF1F83E0FFE10 (n 0x1F0FC21213E44210884210F9BE6FFC00 (n 0x1F087E1213E44210887E10F8842FFE10 (f 0x1F087E1210844210887E10F8BE2FFE10) (f 0x1F0FC21213E44210884210F8BE2FFC00)) (n 0x1F0FFE1210844210884210F8BE2FFC00 (f 0x1F0FC21213E44210887E10F8000F9BE6) z)) (n 0x1F10842213E442108AFFF5F8000FFE10 (n 0x1F10842213E4421088FE31F93E4FFE10 (f 0x1F10842213E4421088FE31F83E0FFE10) (f 0x1F10842213E4421088FFF1F8000FFE10)) (n 0x1F10842297E54210887E10F93E4FFE10 (f 0x1F10842297E54210887E10F93E4FFC00) z))))) (n 0x1F213E44210887E108FE31F8000F8BE2 (n 0x1F210844210887E108FE31F8BE2FA94A (n 0x1F10BE2213E4421088FE31F8000FFE10 (n 0x1F10BE221084421088FE31F83E0FFE10 (n 0x1F10842421086318C8FE31F83E0FFE10 (f 0x1F108422FFE54210887E10F8000F93E4) (f 0x1F108424210887E10AFFF5F8000F93E4)) (n 0x1F10BE221084421088FFF1F8000FFE10 (f 0x1F10BE221084421088FE31F8BE2FFE10) z)) (n 0x1F10BE26318C6B5AD87E10C7F18F8000 (n 0x1F10BE2421086318C87E10AFEB5F8000 (f 0x1F10BE2294A56318C87E10C7F18F8000) (f 0x1F10BE2421086318C8FE31F8000FFE10)) (n 0x1F210844210887E108FE31F8BE2FA108 (f 0x1F21084421085294A8FE31F83E0FFE10) z))) (n 0x1F213E4297E54210887E10F8842FFC00 (n 0x1F21084421088FE31F83E0F8BE2FFE10 (n 0x1F21084421088FE31C7F18F8000F8BE2 (f 0x1F210844210887E108FFF1F8000F8BE2) (f 0x1F21084421088FE31C7F18F8842F8BE2)) (n 0x1F213E4294A55294A87E10C7F18F8000 (f 0x1F213E4294A54210887E10C7F18F8842) z)) (n 0x1F213E431BE6421088FE31F8000FFE10 (n 0x1F213E42FFE54210884210F8842FFC00 (f 0x1F213E4297E54210887E10F8842FFE10) (f 0x1F213E42FFE54210887E10F8000F8842)) (n 0x1F213E4421086318C87E108FE31F8842 (f 0x1F213E4421085294A87E10AFEB5F8000) z)))) (n 0x1F2FFE531BE64210884210F8000FFC00 (n 0x1F297E531BE64210887E10C6318F8000 (n 0x1F213E44210887E10AFFF5F8000F8842 (n 0x1F213E44210887E108FE31F8842FA108 (f 0x1F213E44210887E108FE31F8000F9BE6) (f 0x1F213E44210887E108FFF1F8000F8842)) (n 0x1F294A531BE64210887E10C7F18F8000 (f 0x1F213E4421088FE31C7F18F8000F8842) z)) (n 0x1F297E531BE64210887E10F8000FFE10 (n 0x1F297E531BE64210887E10F8000FA108 (f 0x1F297E531BE64210887E10C7F18F8000) (f 0x1F297E531BE64210887E10F8000FFC00)) (n 0x1F297E542108633EC87E10F8000F8842 (f 0x1F297E5421085294A87E10F8000F93E4) z))) (n 0x3E0003FF21084421088FE31F8842FFE52 (n 0x1F421086318C87E108FE31F8000F8BE2 (n 0x1F31BE6421086318C87E108FE31F8000 (f 0x1F31BE6421084A52987E10A7FF4F8000) (f 0x1F31BE642108633EC87E108FE31F8000)) (n 0x3E0003FF21084421088FE31F8842FFE10 (f 0x1F421086318C87E108FE31F8842F8BE2) z)) (n 0x3E0084211084221084C7F18FA11FFFE10 (n 0x3E007C006B5BF739DF84210C6318F8000 (f 0x3E007C006B5AD739DF84210C6318F8000) (f 0x3E007C006B5BF739DF84210C631FF8000)) (n 0x3E008421108422109FC7F18FA108FFE10 (f 0x3E0084211084221084C7F1FFA11FFFE10) z)))))) (n 0x3E0108426319F6B5AD87E10C7F18F8000 (n 0x3E008421421086318C87E10F885FFFE10 (n 0x3E008421210844211FC7F1FF8842FFE10 (n 0x3E008421210844210887E10FA95FFFE10 (n 0x3E0084211085F21084C7F18FA108FFE10 (n 0x3E008421108426319FC7F18F8000FFE10 (f 0x3E008421108426319FA7E94C7F18F8000) (f 0x3E008421108426319FC7F1FF8000FFE10)) (n 0x3E0084211085F6318CC7F18F8000FFE10 (f 0x3E0084211085F6318CA7E94C7F18F8000) z)) (n 0x3E008421210844211F87E10FA95FFFE10 (n 0x3E0084212108442108C7F18F885FFFE10 (f 0x3E008421210844210887E10FA95FFFE52) (f 0x3E0084212108442108C7F18F885FFFE52)) (n 0x3E008421210844211FC7F18F8842FFE52 (f 0x3E008421210844211FC7F18F8842FFE10) z))) (n 0x3E0084212109F4210887E10F8BE2FFE10 (n 0x3E0084212108487E10C7F18F8000FA95F (n 0x3E008421210845295FC7F18F8000FFE10 (f 0x3E008421210845294AC7F18F801FFFE10) (f 0x3E008421210845295FC7F1FF8000FFE10)) (n 0x3E0084212108487E10C7F1FF8000FA95F (f 0x3E0084212108487E10C7F18F8842FA95F) z)) (n 0x3E0084212109F5294AC7F18F8000FFE10 (n 0x3E0084212109F4210887FF0F8842FFE10 (f 0x3E0084212109F4210887E10FA94AFFE10) (f 0x3E0084212109F42108C7F18F8842FFE10)) (n 0x3E008421213FF4210887E10F8842FFE10 (f 0x3E0084212109F87E10C7F18F8000FA94A) z)))) (n 0x3E0084216319F87E10C7F1FF8000F8842 (n 0x3E0084216318C87E10C7F18F8000F885F (n 0x3E0084216318C6319F87E10C7F18F8842 (n 0x3E008421421086319F87E10F8842FFE10 (f 0x3E008421421086318C87E10F885FFFE52) (f 0x3E0084214211F6319F87E10F8842FFE10)) (n 0x3E0084216318C739DF87E10C7F18F8000 (f 0x3E0084216318C739DF87E10C6318F8000) z)) (n 0x3E0084216319F739DF87E10C7F18F8000 (n 0x3E0084216319F739DF87E10C6318F8000 (f 0x3E0084216318C87E10C7F18F8842F885F) (f 0x3E0084216319F739DF87E10C631FF8000)) (n 0x3E0084216319F87E10C7F18F8000F8842 (f 0x3E0084216319F739DF87E10C7F1FF8000) z))) (n 0x3E010842294A56319F87E10C7F18F8000 (n 0x3E010842213FF421088FE31F8000FFE10 (n 0x3E0108422109F421088FE31F83E0FFE10 (f 0x3E0087E12109F4210887E10F8842FFE10) (f 0x3E0108422109F421088FFF1F8000FFE10)) (n 0x3E010842294A56319F87E10C631FF8000 (f 0x3E010842294A56319F87E10C6318F8000) z)) (n 0x3E010842421086319F87E10AFEB5F8000 (n 0x3E010842294BF6319F87E10C6318F8000 (f 0x3E010842294A56319F87E10C7F1FF8000) (f 0x3E010842294BF6319F87E10C7F18F8000)) (n 0x3E0108426319F6B5AD87E10C6318F8000 (f 0x3E010842421086319F8FE31F8000FFE10) z))))) (n 0x3E0210844210887E108FE31F8000FA95F (n 0x3E01085F6318C6B5AD87E10C7F18F8000 (n 0x3E01085F21084421088FFF1F8000FFE10 (n 0x3E0108426319F6B5BF87E10C7F1FF8000 (n 0x3E0108426319F6B5BF87E10C631FF8000 (f 0x3E0108426319F6B5BF87E10C6318F8000) (f 0x3E0108426319F6B5BF87E10C7F18F8000)) (n 0x3E01085F21084421088FE31F83E0FFE10 (f 0x3E0108426319F87E108FE31F8000FA108) z)) (n 0x3E01085F421086318C87E10AFEB5F8000 (n 0x3E01085F294A56318C87E10C6318F8000 (f 0x3E01085F213E4421088FE31F8000FFE10) (f 0x3E01085F294A56318C87E10C7F18F8000)) (n 0x3E01085F6318C6B5AD87E10C6318F8000 (f 0x3E01085F421086318C8FE31F8000FFE10) z))) (n 0x3E021084294A55295F87E10C7F18F8000 (n 0x3E021084294A54211F87E10C7F18F8842 (n 0x3E010BE22109F421088FE31F8000FFE10 (f 0x3E01085F6318C87E108FE31F8000FA108) (f 0x3E010BFF21084421088FE31F8000FFE10)) (n 0x3E021084294A55295F87E10C631FF8000 (f 0x3E021084294A55295F87E10C6318F8000) z)) (n 0x3E021084421084211F8FE31F8842FFE52 (n 0x3E021084421084211F87E10AFEB5F8842 (f 0x3E021084294A55295F87E10C7F1FF8000) (f 0x3E021084421084211F8FE31F8842FFE10)) (n 0x3E021084421085295F8FE31F8000FFE10 (f 0x3E021084421085295F87E10AFEB5F8000) z)))) (n 0x3E0213FF4210887E108FE31F8000F8842 (n 0x3E02109F294BF5294A87E10C7F18F8000 (n 0x3E02109F294A55294A87E10C6318F8000 (n 0x3E0210844211F8FE31C7F18F8000F8842 (f 0x3E0210844210887E108FE31F8842FA95F) (f 0x3E02109F294A54210887E10C7F18F8842)) (n 0x3E02109F294BF5294A87E10C6318F8000 (f 0x3E02109F294A55294A87E10C7F18F8000) z)) (n 0x3E02109F4210887E108FE31F8000F8BE2 (n 0x3E02109F421085294A8FE31F8000FFE10 (f 0x3E02109F421085294A87E10AFEB5F8000) (f 0x3E02109F421086318C87E108FE31F8842)) (n 0x3E02109F4210887E108FFF1F8000F8842 (f 0x3E02109F4210887E108FE31F8000FA94A) z))) (n 0x3E0294BF318DF4210887E10C6318F8000 (n 0x3E0294A5318C64211F87E10C7F1FF8000 (n 0x3E0294A5318C64211F87E10C631FF8000 (f 0x3E0294A5318C64211F87E10C6318F8000) (f 0x3E0294A5318C64211F87E10C7F18F8000)) (n 0x3E0294A5318DF4210887E10C7F18F8000 (f 0x3E0294A5318DF4210887E10C6318F8000) z)) (n 0x3E0318DF421086319F87E108FE31F8000 (n 0x3E0318C6421084211F87E10AFEB5F8000 (f 0x3E0294BF318DF4210887E10C7F18F8000) (f 0x3E0318DF421086318C87E108FE31F8000)) (n 0x3E0421086318C739DF87E108FE31F8000 (f 0x3E0421086318C6319F87E108FE31F8842) z)))))))

theorem d_6_7_0 : Dead 20 G 6 7 t_6_7_0 := u_6_7 _ (by decide +kernel)

def t_6_7_1 : BinaryTree ℕ := (n 0x8421213E431BFF4210887E10F8000FA108 (n 0x84211085F27FE44210887E10F8000F93E4 (n 0x842110842213E4633FF87E10C6318F8000 (n 0x7C001085F297E54210887E10F8000F93E4 (n 0x3FF0FC21210844210887E10F8842F8BE2 (n 0x3E0421086319F87E108FE31F8000F8842 (n 0x3E0421086318C87E108FE31F8842F885F (f 0x3E0421086318C87E108FE31F8000F885F) (f 0x3E0421086319F739DF87E108FE31F8000)) (n 0x3E0421086B5BF739DF8421087E10F8000 (f 0x3E0421086B5AD739DF8421087E10F8000) (f 0x3E04211F6B5BF739DF8421087E10F8000))) (n 0x7C00084211085F633ECA53F4C6318F8000 (n 0x7C000842110842633FFA53F4C6318F8000 (f 0x3FF210844210887E108FE31F8842F8BE2) (f 0x7C00084211085F633EC84210F93E4FA108)) (n 0x7C001085F297E54210884210F93E4FFC00 (f 0x7C000FC21210844210880210F8842F8BE2) z))) (n 0x7C0031BE6421084211F84210AD7F5F8000 (n 0x7C00297E5421084211F84210F8000F9BE6 (n 0x7C00297E531BE64211F84210C6318F8000 (f 0x7C001085F2FFE54210884210F8000F93E4) (f 0x7C00297E531BFF4210884210F8000FA108)) (n 0x7C00297E542108633FF84210F8000F8842 (f 0x7C00297E5421085295F84210F8000F93E4) z)) (n 0x842110842213E44211FA7FF4C7F18F8000 (n 0x8421108422109F4210887FF0F83E0FFE10 (f 0x842110842210844211F87FF0F83E0FFE10) (f 0x842110842213E44211FA7E94C7F18F8000)) (n 0x842110842213E46319F87E10C7F18F8000 (f 0x842110842213E46319F87E10C6318F8000) z)))) (n 0x84211085F213E44210887E10F93E4FFE10 (n 0x8421108426319F87E10C7F18F8000F83E0 (n 0x84211084242108633FF87E10A53F4F8000 (n 0x842110842213FF42108A7FF4C7F18F8000 (f 0x842110842213E4633FF87E10C7F18F8000) (f 0x842110842421086319F87E10F83E0FFE10)) (n 0x8421108424211F6319F87E10F83E0FFE10 (f 0x84211084242108633FF87E10A7FF4F8000) z)) (n 0x84211085F213E44210887E10F83E0FFE10 (n 0x84211085F210844210887FF0F83E0FFE10 (f 0x8421108426319F87E10C7F1FF8000F83E0) (f 0x84211085F213E44210887E10F83E0FFC00)) (n 0x84211085F213E44210887E10F93E4FFC00 (f 0x84211085F213E44210887E10F93E4FA108) z))) (n 0x84211085F213E46318C87E10C6318F8000 (n 0x84211085F213E442108A7FF4C7F18F8000 (n 0x84211085F213E44210887FF0F8000FFE10 (f 0x84211085F213E44210887E10FA108FFE10) (f 0x84211085F213E442108A7E94C7F18F8000)) (n 0x84211085F213E442108C7F18F8000FFE10 (f 0x84211085F213E442108A7FF4F8000FFE10) z)) (n 0x84211085F213E4633EC87E10F8000FA108 (n 0x84211085F213E4633EC87E10C6318F8000 (f 0x84211085F213E46318C87E10C7F18F8000) (f 0x84211085F213E4633EC87E10C7F18F8000)) (n 0x84211085F27FE44210884210F93E4FFC00 (f 0x84211085F213E487E10C7F18F8000FA108) z))))) (n 0x842110BE26318C87E10C7F18F8000F801F (n 0x842110BE22109F4210887E10F8BE2FFE10 (n 0x842110BE2210844210887E10FA11FFFE10 (n 0x84211085F42108633EC87E10F8000F93E4 (n 0x84211085F42108633EC87E10A53F4F8000 (f 0x84211085F421086318C87E10F83E0FFE10) (f 0x84211085F42108633EC87E10A7FF4F8000)) (n 0x84211085F6318C87E10C7F18F8000F83E0 (f 0x84211085F4210887E10A7FF4F8000F93E4) z)) (n 0x842110BE2210846319F87E10C7F18F8000 (n 0x842110BE2210844211FA7E94C7F18F8000 (f 0x842110BE22108442108C7F18F801FFFE10) (f 0x842110BE2210844211FC7F18F8000FFE10)) (n 0x842110BE22109F4210887E10F83E0FFE10 (f 0x842110BE22108487E10C7F18F8000FA11F) z))) (n 0x842110BE22109F87E10C7F18F8000FA108 (n 0x842110BE22109F42108C7F18F8000FFE10 (n 0x842110BE22109F4210887FF0F8000FFE10 (f 0x842110BE22109F4210887E10FA108FFE10) (f 0x842110BE22109F42108A7E94C7F18F8000)) (n 0x842110BE22109F6319F87E10C7F18F8000 (f 0x842110BE22109F6318C87E10C7F18F8000) z)) (n 0x842110BE2421086319F87E10A7E94F8000 (n 0x842110BE2213E44210887E10F801FFFE10 (f 0x842110BE2213E44210887E10F801FFFC00) (f 0x842110BE2421086318C87E10F801FFFE10)) (n 0x842110BE26318C6319F87E10C7F18F8000 (f 0x842110BE2421086319F87E10F8000FFE10) z)))) (n 0x8421210844211F87E10F83E0F8BE2FFE10 (n 0x8421210844210887E10F8BE2F8BFFFFC00 (n 0x842121084421085295F87E10F83E0FFE10 (n 0x842121084421084211F87E10F8BE2FFE10 (f 0x84212108431BE64211F87E10C7F18F8000) (f 0x842121084421084211F87E10F8BE2FFE52)) (n 0x8421210844210887E10F83E0F8BFFFFE10 (f 0x8421210844210887E10F83E0F8BFFFFC00) z)) (n 0x8421210844211F5295F87E10F83E0FFE10 (n 0x8421210844210887E10F8BE2F8BFFFFE10 (f 0x8421210844210887E10F8BE2F8BFFFFC42) (f 0x8421210844210887E10F8BE2F8BFFFFE52)) (n 0x8421210844211F87E10C7F18F8842F8BE2 (f 0x8421210844211F87E10C7F18F8000F8BE2) z))) (n 0x84212109F4210887E10C7F18F8000F8BE2 (n 0x84212109F213E45294A87E10C7F18F8000 (n 0x8421210845295F87E10C7F1FF8000F83E0 (f 0x8421210845295F87E10C7F18F8000F83E0) (f 0x84212109F213E45294A87E10C6318F8000)) (n 0x84212109F4210887E1087FF0F8000F8BE2 (f 0x84212109F421085294A87E10F83E0FFE10) z)) (n 0x8421213E4213FF4210887E10F8842FFE10 (n 0x84212109F5294A87E10C7F18F8000F83E0 (f 0x84212109F4210887E10F83E0F8BE2FFE10) (f 0x8421213E4213FF4210887E10F8842FFC00)) (n 0x8421213E431BE64211F87E10C7F18F8000 (f 0x8421213E431BE64211F87E10C6318F8000) z)))))) (n 0x10842297E5421084211F87E10F8000F93E4 (n 0xFC21210844210884210F8BE2F8BFFFFC42 (n 0x87E110842213E44210887E10F801FFFE10 (n 0x8421213FF27FE44210887E10F8000F8842 (n 0x8421213E442108633EC87E10F8000F885F (n 0x8421213E4421084211F87E10F8842FFE10 (f 0x8421213E4421084211F87E10F8000F9BE6) (f 0x8421213E4421085295F87E10F8000F93E4)) (n 0x8421213E44211F87E10C7F18F8000F8842 (f 0x8421213E442108633FF87E10F8000F8842) z)) (n 0x842131BE6421084211F87E10A7E94F8000 (n 0x8421213FF4210887E10A7FF4F8000F8842 (f 0x8421213FF4210887E1087FF0F8000F8842) (f 0x842131BE6421084211F87E10A53F4F8000)) (n 0x87E1108422109F4210887E10F83E0FFE10 (f 0x842131BE6421084211F87E10A7FF4F8000) z))) (n 0xFC211085F213E44210884210F83E0FFC00 (n 0x87E110BE2210844210887E10F801FFFC00 (n 0x87E11085F210844210887E10F83E0FFE10 (f 0x87E11085F210844210887E10F83E0FFC00) (f 0x87E11085F213E44210887E10F8000FFE10)) (n 0x87E110BE22109F4210887E10F8000FFE10 (f 0x87E110BE2210844210887E10F801FFFE10) z)) (n 0xFC2110BFF210844210887E10F8000F8BE2 (n 0xFC211085F213E44210887E10F8000F93E4 (f 0xFC211085F213E44210884210F93E4FFC00) (f 0xFC2110BFF210844210887E10F8000F83E0)) (n 0xFC21210844210884210F8BE2F8BFFFFC00 (f 0xFC21210844210884210F83E0F8BFFFFC00) z)))) (n 0x10842213E4297E54211F87E10C7F18F8000 (n 0x1084221084421084211F8FE31F83E0FFE10 (n 0xFC21213E4213FF4210884210F8842FFC00 (n 0xFC21210844210887E10F8000F8BE2F8BFF (f 0xFC21210844210887E10F8000F83E0F8BFF) (f 0xFC21210844210887E10F8842F8BE2F8BFF)) (n 0xFFE11085F210844210884210F83E0FFC00 (f 0xFC21213E4213FF4210887E10F8000F8842) z)) (n 0x10842213E4213FF421088FE31F8000FFE10 (n 0x10842210844211F8FE31C7F18F8000F83E0 (f 0x1084221084421088FE31F83E0F83FFFFE10) (f 0x108422109F4210887E108FFF1F8000F83E0)) (n 0x10842213E4297E54211F87E10C6318F8000 (f 0x10842213E4294A54211F87E10C7F18F8000) z))) (n 0x10842213E442108633FF87E108FE31F8000 (n 0x10842213E4421084211F8FE31F8000FFE10 (n 0x10842213E4421084211F87E10AFEB5F8000 (f 0x10842213E4421084211F87E10AD7F5F8000) (f 0x10842213E4421084211F87E10AFFF5F8000)) (n 0x10842213E442108633FF87E108C631F8000 (f 0x10842213E4421086319F87E108FE31F8000) z)) (n 0x10842213FF421084A52987E10A7FF4F8000 (n 0x10842213E44211F87E108FE31F8000FA108 (f 0x10842213E44210887E108FFF1F8000F801F) (f 0x10842213FF297E54210887E10F8000FA108)) (n 0x10842213FF4210887E108FE31F8000F93E4 (f 0x10842213FF4210887E108FE31F8000F83E0) z))))) (n 0x10BE22109F294BF4210887E10C7F18F8000 (n 0x1085F213E442108633EC87E108C631F8000 (n 0x1085F213E4297E54210887E10C7F18F8000 (n 0x1085F21084421088FE31C7F18F8000F83E0 (n 0x1085F210844210887E108FE31F83E0FA108 (f 0x10842421086319F87E108FE31F8000F83E0) (f 0x1085F210844210887E108FFF1F8000F83E0)) (n 0x1085F213E4297E54210887E10C6318F8000 (f 0x1085F213E4294A54210887E10C7F18F8000) z)) (n 0x1085F213E42FFE54210884210F8000FFC00 (n 0x1085F213E4297E54210887E10F8000FFC00 (f 0x1085F213E4297E54210887E10F8000FA108) (f 0x1085F213E4297E54210887E10F8000FFE10)) (n 0x1085F213E4421086318C87E108FE31F8000 (f 0x1085F213E4421084A52987E10A7FF4F8000) z))) (n 0x10BE221084294A54211F87E10C7F18F8000 (n 0x1085F213E44210887E108FE31F8000FA108 (n 0x1085F213E44210887E108FE31F8000F83E0 (f 0x1085F213E442108633EC87E108FE31F8000) (f 0x1085F213E44210887E108FE31F8000F93E4)) (n 0x10BE210BFF21084421088FE31F8000FFE10 (f 0x1085F421086318C87E108FE31F8000F83E0) z)) (n 0x10BE2210844210887E108FE31F8000FA11F (n 0x10BE221084421084211F8FE31F8000FFE10 (f 0x10BE221084421084211F87E10AFEB5F8000) (f 0x10BE221084421086319F87E108FE31F8000)) (n 0x10BE22109F294A54210887E10C7F18F8000 (f 0x10BE2210844210887E108FFF1F8000F801F) z)))) (n 0x21084421085295F87E108FE31F8000F83E0 (n 0x10BE2421086318C6319F87E108FE31F8000 (n 0x10BE22109F4210887E108FE31F8000F8BE2 (n 0x10BE22109F421086319F87E108FE31F8000 (f 0x10BE22109F421086318C87E108FE31F8000) (f 0x10BE22109F4210887E108FE31F8000F83E0)) (n 0x10BE2213E44210887E108FE31F8000F801F (f 0x10BE22109F4210887E108FE31F8000FA108) z)) (n 0x2108431BE6421084211F87E108FE31F8000 (n 0x10BFF210844210887E108FE31F8000F83E0 (f 0x10BE2421086318C87E108FE31F8000F801F) (f 0x10BFF210844210887E108FE31F8000F8BE2)) (n 0x21084421084211F87E108FE31F8842F8BE2 (f 0x21084421084211F87E108FE31F8000F8BE2) z))) (n 0x213E4213FF4210887E108FE31F8000F8842 (n 0x2109F213E4421085294A87E108FE31F8000 (n 0x210844210887E108FE31F8000F8BE2F8BFF (f 0x210844210887E108FE31F8000F83E0F8BFF) (f 0x210844210887E108FE31F8842F8BE2F8BFF)) (n 0x2109F4210887E108FE31F8000F83E0F8BE2 (f 0x2109F421085294A87E108FE31F8000F83E0) z)) (n 0x213E431BE6421084211F87E108FE31F8000 (n 0x213E4297E5421085294A87E10F8000F801F (f 0x213E4297E5421084211F87E10F8000F8842) (f 0x213E431BE6421084211F87E108C631F8000)) (n 0x297E531BE6421084211F8421087E10F8000 (f 0x213E4421084211F87E108FE31F8000F8842) z)))))))

theorem d_6_7_1 : Dead 20 G 6 7 t_6_7_1 := u_6_7 _ (by decide +kernel)

def T_6_7 : List (ℕ × BinaryTree ℕ) := [(0x3E0421086318C739DF87E108FE31F8000, t_6_7_0), (0x297E531BE6421084211F8421087E10F8000, t_6_7_1)]

theorem D_6_7 : ∀ p ∈ T_6_7, Dead 20 G 6 7 p.2 := dcons d_6_7_0 (dcons d_6_7_1 dnil)

def a_7_6 : List (List (ℕ × BinaryTree ℕ)) := [T_6_5, T_6_6, T_6_6, T_6_7]

theorem u_7_6 (t : BinaryTree ℕ) (hc : chunk 20 6 120 3 15 4 PR6 SN6 PX PY a_7_6 t = true) : Dead 20 G 7 6 t :=
  chunk_use (n := 4) (k := 6) hc rfl rfl hSN6 rfl hPR6 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_6_5 D_6_6 D_6_7)

def t_7_6_0 : BinaryTree ℕ := (n 0x3E00FC214211F6318C84210F8842 (n 0x3E008421210844210887E10F8810 (n 0x1F10842293E44210887E10F8000 (n 0x1F08421213E44210887E10F8800 (n 0x1F003E0290844210887E10F8842 (n 0x1F003E0210844A10887E10F8842 (f 0x1F003E021084421088FE10F8842) z) (f 0x1F003E04A5296318C87E10F8842)) (n 0x1F10842213E4421088FE10F8000 (n 0x1F0842121BE44210887E10F8000 (f 0x1F08421213E44290887E10F8000) z) (f 0x1F10842213E44A10887E10F8000))) (n 0x1F213E4294A54210887E10F8842 (n 0x1F10BE2290844210887E10F8000 (n 0x1F10BE2210844A10887E10F8000 (f 0x1F10BE221084421088FE10F8000) z) (f 0x1F10BE24A5296318C87E10F8000)) (n 0x1F294A531BE64210887E10F8000 (f 0x1F213E44A5295294A87E10F8000) (f 0x1F297E531BE64210887E10F8000)))) (n 0x3E008421218944210887E10F8000 (n 0x3E008421210844291F87E10F8000 (n 0x3E008421210844211F87E10F8800 (n 0x3E008421210844211887E10F8842 (f 0x3E008421210844210887E10F8852) z) (f 0x3E008421210844291887E10F8000)) (n 0x3E0084212109F4290887E10F8000 (n 0x3E0084212109F4210887E10F8800 (f 0x3E008421210944210887E10F8842) z) (f 0x3E008421218844211F87E10F8000))) (n 0x3E0084215295F6319F87E10F8000 (n 0x3E0084215294A6319F87E10F8000 (n 0x3E0084214211F6318C87E10F8842 (f 0x3E0084212189F4210887E10F8000) z) (f 0x3E0084215295F6318C87E10F8000)) (n 0x3E00FC21210844211884210F8842 (f 0x3E00FC21210844210884210F8852) (f 0x3E00FC21210944210884210F8842))))) (n 0x3E0294A5318DF4210887E10F8000 (n 0x3E01085F210844A10887E10F8000 (n 0x3E010842290844211F87E10F8000 (n 0x3E0108422109F421088FE10F8000 (n 0x3E010842210844A11F87E10F8000 (f 0x3E010842210844211F8FE10F8000) z) (f 0x3E0108422109F4A10887E10F8000)) (n 0x3E0108424A53F6319F87E10F8000 (n 0x3E0108424A5296319F87E10F8000 (f 0x3E0108422909F4210887E10F8000) z) (f 0x3E01085F21084421088FE10F8000))) (n 0x3E0210844A53F5295F87E10F8000 (n 0x3E0210844211F4A52987E10F8842 (n 0x3E01085F4A5296318C87E10F8000 (f 0x3E01085F290844210887E10F8000) z) (f 0x3E0210844A5295295F87E10F8000)) (n 0x3E02109F4A5295294A87E10F8000 (f 0x3E02109F294A54210887E10F8842) (f 0x3E0294A5318C64211F87E10F8000)))) (n 0x7C000843F213E44210884210F8800 (n 0x81F08421213E44210887E10F8000 (n 0x3F00FC21210844210884210F8842 (n 0x3F008421210844210887E10F8842 (f 0x3E0294BF318DF4210887E10F8000) z) (f 0x81008421213E44210887E10F8000)) (n 0xBE0084212109F4210887E10F8000 (f 0xBE008421210844211F87E10F8000) (f 0xBF008421210844210887E10F8000))) (n 0x7C00087E12189F4210884210F8000 (n 0x7C00087E12109F4210884210F8800 (n 0x7C000843F21BE44210884210F8000 (f 0x7C000843F213E44290884210F8000) z) (f 0x7C00087E12109F4290884210F8000)) (n 0x7C00087E15295F6318C84210F8000 (f 0x7C00087E15294A6319F84210F8000) (f 0x7C001085F213E4421088C210F8000))))))

theorem d_7_6_0 : Dead 20 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel)

def t_7_6_1 : BinaryTree ℕ := (n 0x84212109F213E44210887E10F8842 (n 0x83E0108422109F4210887E10F8000 (n 0x7C00294BF31BE64210884210F8000 (n 0x7C0010BE22909F4210884210F8000 (n 0x7C0010BE22109F421088C210F8000 (n 0x7C001085F293E44210884210F8000 (f 0x7C001085F213E44A10884210F8000) z) (f 0x7C0010BE22109F4A10884210F8000)) (n 0x7C00213E44A5295295F84210F8000 (n 0x7C0010BE24A53F6318C84210F8000 (f 0x7C0010BE24A5296319F84210F8000) z) (f 0x7C00213E44A53F5294A84210F8000))) (n 0x800010BE22109F4210887E10F8000 (n 0x7C00297FF31BE64210884210F8000 (n 0x7C00297E531BFF4210884210F8000 (f 0x7C00297E5318DF4210884210F8000) z) (f 0x80001085F213E44210887E10F8000)) (n 0x801F10BE2210844210887E10F8000 (f 0x801F10842213E44210887E10F8000) (f 0x83E010842210844211F87E10F8000)))) (n 0x842110BE2213FF4210887E10F8000 (n 0x842110852213E44210887E10F8000 (n 0x842110842213E44211887E10F8000 (n 0x842110842213E44210887E10F8010 (f 0x83E01085F210844210887E10F8000) z) (f 0x842110842213F44210887E10F8000)) (n 0x842110BE2210944210887E10F8000 (n 0x842110BE2210844211887E10F8000 (f 0x842110BE2210844210887E10F8010) z) (f 0x842110BE2213E44211F87E10F8000))) (n 0x8421210844210887E10F801FF8BE2 (n 0x842110BF2210844210887E10F8000 (n 0x842110BE24211F6318C87E10F8000 (f 0x842110BE2421086319F87E10F8000) z) (f 0x842110BFF213E44210887E10F8000)) (n 0x8421210844210887E10F885FF8BE2 (f 0x8421210844210887E10F83E0F885F) (f 0x8421210844211F87E10F83E0F8842))))) (n 0xFC001085F213E44210884210F8000 (n 0x8421213FF31BE64210887E10F8000 (n 0x8421213E431BFF4210887E10F8000 (n 0x84212109F4210887E10F83E0F8842 (n 0x84212109F4210887E10F8000F8BE2 (f 0x84212109F31BE64210887E10F8000) z) (f 0x8421213E4318DF4210887E10F8000)) (n 0x8421213E44210887E10F801FF8842 (n 0x8421213E44210887E10F8000F885F (f 0x8421213E4421085295F87E10F8000) z) (f 0x8421213E44211F5294A87E10F8000))) (n 0x87E11085F213E44210887E10F8000 (n 0x87E110842213E44211F87E10F8000 (n 0x843F10BE22109F4210887E10F8000 (f 0x843F1085F213E44210887E10F8000) z) (f 0x87E110842213FF4210887E10F8000)) (n 0x87E110BE22109F4210887E10F8000 (f 0x87E110BE2210844211F87E10F8000) (f 0x87E110BFF210844210887E10F8000)))) (n 0x1085F213E4421084A52987E10F8000 (n 0xFC212109F213E44210884210F8842 (n 0xFC2110BE22109F4210887E10F8000 (n 0xFC211085F213E44210887E10F8000 (f 0xFC0010BE22109F4210884210F8000) z) (f 0xFC21210844210884210F885FF8BE2)) (n 0x1085F213E4294A54210887E10F8000 (n 0x10842213FF297E54210887E10F8000 (f 0x10842213E44211F4A52987E10F8000) z) (f 0x1085F213E4297E54210887E10F8000))) (n 0x10BE22109F294BF4210887E10F8000 (n 0x10BE2210844211F4A52987E10F8000 (n 0x1085F213E44210887E108FE31F8000 (f 0x1085F213E44210887E108C631F8000) z) (f 0x10BE22109F294A54210887E10F8000)) (n 0x10BE22109F4210887E108C631F8000 (f 0x10BE22109F421084A52987E10F8000) (f 0x10BE22109F4210887E108FE31F8000))))))

theorem d_7_6_1 : Dead 20 G 7 6 t_7_6_1 := u_7_6 _ (by decide +kernel)

def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0x7C001085F213E4421088C210F8000, t_7_6_0), (0x10BE22109F4210887E108FE31F8000, t_7_6_1)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 20 G 7 6 p.2 := dcons d_7_6_0 (dcons d_7_6_1 dnil)

def a_7_7 : List (List (ℕ × BinaryTree ℕ)) := [T_6_6, T_6_7, T_6_7]

theorem u_7_7 (t : BinaryTree ℕ) (hc : chunk 20 7 140 2 21 3 PR7 SN7 PX PY a_7_7 t = true) : Dead 20 G 7 7 t :=
  chunk_use (n := 5) (k := 6) hc rfl rfl hSN7 rfl hPR7 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 D_6_6 D_6_7)

def t_7_7_0 : BinaryTree ℕ := (n 0x1F003E00FC21298844210884210F8000 (n 0x1F003E007C00218844A10884210F8000 (n 0x1F003E003800294A54210884210F8000 (n 0x100FC2110BE2210844210887E10F8000 (n 0x1007C000842110BE26318CC6318F8000 (n 0x10003E0210844210887E108FE31F8842 (f 0x10003E00FC21210844210887E10F8842) z) (f 0x1007C00297E531BE64210884210F8000)) (n 0x11003E0210844210887E108FE31F8842 (f 0x1010BE2210844210887E108FE31F8000) (f 0x1110BE2210844210887E108FE31F8000))) (n 0x1F003E007C00210844A10887E10F8842 (n 0x1F003E007C0021084421088FE10F8842 (n 0x1F003E007C0021084421088CA10F8842 (f 0x1F003E003800421086B5AD84210F8000) z) (f 0x1F003E007C0021084429088C210F8000)) (n 0x1F003E007C00210844A90884210F8842 (f 0x1F003E007C00210844A90884210F8000) (f 0x1F003E007C0021884421088C210F8000)))) (n 0x1F003E00FC00210844210887E10F8842 (n 0x1F003E007C00298844210884210F8842 (n 0x1F003E007C00294A54390884210F8000 (n 0x1F003E007C00290844290884210F8000 (f 0x1F003E007C00290844210887E10F8842) z) (f 0x1F003E007C00298844210884210F8000)) (n 0x1F003E007C00318C66A10884210F8000 (f 0x1F003E007C00318C642108AC210F8000) (f 0x1F003E0084216318C87E10C7F18F8842))) (n 0x1F003E00FC21210844290887E10F8000 (n 0x1F003E00FC21210844210887E10F8800 (f 0x1F003E00FC0021084421088FE10F8842) (f 0x1F003E00FC2121084421088CA10F8842)) (n 0x1F003E00FC21210844A90884210F8842 (f 0x1F003E00FC21210844A90884210F8000) (f 0x1F003E00FC21218844210887E10F8000))))) (n 0x1F003E0218844210887E108FE31F8000 (n 0x1F003E0210844210887E10AFEB5F8842 (n 0x1F003E0210842FCA54210887E10F8842 (n 0x1F003E00FC214FD296318C84210F8842 (n 0x1F003E00FC21421086318C87E10F8842 (f 0x1F003E00FC21298844210884210F8842) z) (f 0x1F003E00FC216318C84210F8842FA94A)) (n 0x1F003E0210844210887E108FE31F8800 (f 0x1F003E0210844210887E108FE10F8842) (f 0x1F003E0210844210887E108FE31F8842))) (n 0x1F003E021084421088FE31F8842FC210 (n 0x1F003E021084421088FE31A7E94F8842 (f 0x1F003E021084421088FE3197E52F8842) (f 0x1F003E021084421088FE31C7F18F8842)) (n 0x1F003E021084421088FE31F8842FFE52 (f 0x1F003E021084421088FE31F8842FFE10) (f 0x1F003E0210844290887E108FE31F8000)))) (n 0x1F00BE00FC21210844210887E10F8000 (n 0x1F003E0421086318C6B5AD87E10F8842 (n 0x1F003E02FCA5318C64210887E10F8000 (n 0x1F003E0294A542108739CE87E10F8000 (f 0x1F003E0294A5421086318C87E10F8842) z) (f 0x1F003E0318C64210887E10AFEB5F8000)) (n 0x1F003E0421086B5AD739CE87E10F8000 (f 0x1F003E0421086318C87E108FE31F8842) (f 0x1F003E04A5296318C739CE87E10F8000))) (n 0x1F07C000842110BE26318C84310F8000 (n 0x1F07C0008421108426318C84210F8300 (f 0x1F00BE0210844210887E108FE31F8000) (f 0x1F07C000842110BE26318C84210F8100)) (n 0x1F07C00087E1213E44290884210F8000 (f 0x1F07C00084216318C84210F8BE2FA94A) (f 0x1F07C00087E121BE44210884210F8000))))))

theorem d_7_7_0 : Dead 20 G 7 7 t_7_7_0 := u_7_7 _ (by decide +kernel)

def t_7_7_1 : BinaryTree ℕ := (n 0x1F07C002FFE531BE64210884210F8000 (n 0x1F07C00213E4297E54290884210F8000 (n 0x1F07C0010BE2213E44A10884210F8000 (n 0x1F07C0010BE221084421088FE10F8000 (n 0x1F07C0010842210846A10884210F83E0 (n 0x1F07C00108422108442108AC210F83E0 (f 0x1F07C0008FE121BE44210884210F8000) z) (f 0x1F07C0010BE221084421088C210F8842)) (n 0x1F07C0010BE2210844A10887E10F8000 (f 0x1F07C0010BE2210844A10884210F8842) (f 0x1F07C0010BE2213E4421088C210F8000))) (n 0x1F07C0018BE2293E44210884210F8000 (n 0x1F07C0010BE2293E44210884210F8000 (n 0x1F07C0010BE2290844210887E10F8000 (f 0x1F07C0010BE2290844210884210F8842) z) (f 0x1F07C0010BE26318C8C631C6318F8000)) (n 0x1F07C00210844A10884210F8842F8BE2 (f 0x1F07C0021084421088C210F8842F8BE2) (f 0x1F07C00213E4294A54210887E10F8842)))) (n 0x1F07C00293E431BE64210884210F8000 (n 0x1F07C0021BE429FE54210884210F8000 (n 0x1F07C00213E431BE64A10884210F8000 (n 0x1F07C00213E431BE6421088C210F8000 (f 0x1F07C00213E42FCA54210884210F8842) z) (f 0x1F07C0021BE4297E54210884210F8000)) (n 0x1F07C00290844210884210F8842F8BE2 (f 0x1F07C0028000318C64210884210F83E0) (f 0x1F07C00290A44210884210F8842F8BE2))) (n 0x1F07C00297E531BE64210887E10F8000 (n 0x1F07C00294A531BE64210887E10F8000 (f 0x1F07C00293E439BE64210884210F8000) (f 0x1F07C00297E531BE64210884210F8000)) (n 0x1F07C00297E54210884210F8000F9BE6 (f 0x1F07C00297E54210884210F8000F98C6) (f 0x1F07C002FCA531BE64210884210F8000))))) (n 0x1F08421213E44210887E10F8842FFE10 (n 0x1F08421210844210887E10F8BE2FFE10 (n 0x1F08421210844210887E10F8BE2FA108 (n 0x1F0842110BE26318C87E10C6318F8000 (n 0x1F07D000842110BE26318C84210F8000 (f 0x1F07C0031BE64210884210AD7F5F8000) z) (f 0x1F0842110BE26318C87E10C7F18F8000)) (n 0x1F08421210844210887E10F8BE2FFC00 (f 0x1F08421210844210887E10F8BE2FA94A) (f 0x1F08421210844210887E10F8BE2FFC42))) (n 0x1F08421213E44210887E10F8000F8BE2 (n 0x1F08421213E4421086318C87E10F8842 (n 0x1F08421213E427C844210887E10F8842 (f 0x1F08421210844210887E10F8BE2FFE52) z) (f 0x1F08421213E44210887E10A7E94F8842)) (n 0x1F08421213E44210887E10F8842FA108 (f 0x1F08421213E44210887E10F8000F9BE6) (f 0x1F08421213E44210887E10F8842FFC00)))) (n 0x1F08421421086318C87E10F8842F8BE2 (n 0x1F0842131BE64210887E10A53F4F8000 (n 0x1F0842131BE6421086318C87E10F8000 (n 0x1F0842127FE431BE64210887E10F8000 (f 0x1F0842127C8431BE64210887E10F8000) z) (f 0x1F0842131BE642108633EC87E10F8000)) (n 0x1F0842131BE64210887E10A7FF4F8000 (f 0x1F0842131BE64210887E10A7E94F8000) (f 0x1F08421421086318C87E10F8000F8BE2))) (n 0x1F087E1210844210887E10F8000F8BE2 (n 0x1F087E10FC21218844210884210F8000 (f 0x1F087E10FC21210844290884210F8000) (f 0x1F087E1108426318C87E10C6318F8000)) (n 0x1F087E1213E44210887E10F8000F8842 (f 0x1F087E1210844210887E10F8842FC210) (f 0x1F0FC0010BE2210844210887E10F8000))))))

theorem d_7_7_1 : Dead 20 G 7 7 t_7_7_1 := u_7_7 _ (by decide +kernel)

def t_7_7_2 : BinaryTree ℕ := (n 0x1F10BE2210844210887E108FFF1F8000 (n 0x1F10842213E42FFE54210887E10F8000 (n 0x1F0FC21210844210887E10F8000F8BE2 (n 0x1F0FC2121084213E44210887E10F8842 (n 0x1F0FC2110BE2210844210887E10F8842 (n 0x1F0FC00210844210884210F8842F8BE2 (f 0x1F0FC0010BE221084421088FE10F8000) z) (f 0x1F0FC2110BE2421086318C87E10F8000)) (n 0x1F0FC21210844210884210F8BE2FFC00 (f 0x1F0FC212108431BE64210887E10F8000) (f 0x1F0FC21210844210884210F8BE2FFC42))) (n 0x1F0FC21213E44210884210F8842FFC00 (n 0x1F0FC21213E431BE64210887E10F8000 (n 0x1F0FC21210844210887E10F8842F8BE2 (f 0x1F0FC21210844210887E10F83E0F8842) z) (f 0x1F0FC21213E44210884210F8000F98C6)) (n 0x1F1084221084421088FE31F83E0FFE10 (f 0x1F0FC21213E44210887E10F8000F8842) (f 0x1F10842213E42FCA54210887E10F8000)))) (n 0x1F10842297E542108633EC87E10F8000 (n 0x1F10842213E44210887E10AFFF5F8000 (n 0x1F10842213E44210887E10AD7F5F8000 (n 0x1F10842213E44210887E108FFF1F8000 (f 0x1F10842213E44210887E108C7F1F8000) z) (f 0x1F10842213E44210887E10AFEB5F8000)) (n 0x1F10842213E4421088FE31C7F18F8000 (f 0x1F10842213E4421088FE31A7E94F8000) (f 0x1F10842213E4421088FE31F8000FFE10))) (n 0x1F10BE2210844210887E108C7F1F8000 (n 0x1F10842297E54210887E10F8000F93E4 (f 0x1F10842297E54210887E10A53F4F8000) (f 0x1F10BE2210842FCA54210887E10F8000)) (n 0x1F10BE2210844210887E108FE31F8000 (f 0x1F10BE2210844210887E108FE10F8000) (f 0x1F10BE2210844210887E108FE31F8842))))) (n 0x1F213E4294A5421085294A87E10F8000 (n 0x1F10BE2294A5421086318C87E10F8000 (n 0x1F10BE221084421088FE31F8000FFE10 (n 0x1F10BE221084421088FE31A7E94F8000 (n 0x1F10BE221084421088FE3197E52F8000 (f 0x1F10BE2210844210887E10AFEB5F8000) z) (f 0x1F10BE221084421088FE31C7F18F8000)) (n 0x1F10BE2213E44210887E108C631F8000 (f 0x1F10BE22109F4210887E108FE31F8000) (f 0x1F10BE2213E44210887E108FE31F8000))) (n 0x1F2108431BE64210887E108FE31F8000 (n 0x1F10BE2421086318C87E108FE31F8000 (n 0x1F10BE2421086318C87E108C631F8000 (f 0x1F10BE2421086318C6B5AD87E10F8000) z) (f 0x1F21084213E44210887E108FE31F8842)) (n 0x1F210844210887E108FE31F83E0F8842 (f 0x1F210844210887E108FE31F8000F8BE2) (f 0x1F210844210887E108FE31F8842F8BE2)))) (n 0x30007C00084211085F6318C84210F8000 (n 0x1F213E431BE64210887E108FE31F8000 (n 0x1F213E431BE6421084A52987E10F8000 (n 0x1F213E4297E54210887E10F8000F8842 (f 0x1F213E4297E5421085294A87E10F8000) z) (f 0x1F213E431BE64210887E108C631F8000)) (n 0x1F297E531BE6421088421087E10F8000 (f 0x1F213E44210887E108FE31F8000F8842) (f 0x10007C000842110BFF6318C84210F8000))) (n 0x3E0008100FC21210844210887E10F8000 (n 0x3E0003FF210844210887E108FE31F8842 (f 0x3E0003FF0FC21210844210887E10F8842) (f 0x3E0008002109F4210887E108FE31F8000)) (n 0x3E000811210844210887E108FE31F8000 (f 0x3E000810210844210887E108FE31F8000) (f 0x3E00081F07C0021084421088C210F8000))))))

theorem d_7_7_2 : Dead 20 G 7 7 t_7_7_2 := u_7_7 _ (by decide +kernel)

def t_7_7_3 : BinaryTree ℕ := (n 0x3E007C00108422109F42108AC210F8000 (n 0x3E007C00084212189F4211F84210F8000 (n 0x3E007C00084211085F6310884210F8000 (n 0x3E00181F07C00294A54210884210F8000 (n 0x3E00081F0FC21210844210887E10F8000 (n 0x3E00081F07C00290844210884210F8000 (f 0x3E00081F07C00210844A10884210F8000) z) (f 0x3E00081F210844210887E108FE31F8000)) (n 0x3E007C0008421108426318CC6318F8010 (f 0x3E003800084214211F6319F84210F8000) (f 0x3E007C0008421108526318CC6318F8000))) (n 0x3E007C0008421210844290884210F8010 (n 0x3E007C0008421210844210887E10F8810 (n 0x3E007C00084211085F6318C84310F8000 (f 0x3E007C00084211085F6318C84210F8100) z) (f 0x3E007C0008421210844210887E10F8852)) (n 0x3E007C00084212109F4291F84210F8000 (f 0x3E007C0008421210845294AC6318F8010) (f 0x3E007C0008421218844210884210F8010)))) (n 0x3E007C000843F218844211F84210F8000 (n 0x3E007C00084214291F6319F84210F8000 (n 0x3E007C0008421318DF6210884210F8000 (n 0x3E007C0008421318DF42108A4210F8000 (f 0x3E007C00084212189F4291F84210F8000) z) (f 0x3E007C00084214211F6399F84210F8000)) (n 0x3E007C000843F210844291F84210F8000 (f 0x3E007C00084214291F6399F84210F8000) (f 0x3E007C000843F2109F4290884210F8000))) (n 0x3E007C000FC21210844210884210F8852 (n 0x3E007C0008C3F210844291F84210F8000 (f 0x3E007C000843F2189F4210884210F8000) (f 0x3E007C0008C3F2189F4210884210F8000)) (n 0x3E007C001084221084421088C631F8210 (f 0x3E007C001084221084421088C210F8010) (f 0x3E007C0010842210844A10884210F8010))))) (n 0x3E007C001085F21084421088C210F8000 (n 0x3E007C00108424210884210A909FF8000 (n 0x3E007C0010842290844210884210F8010 (n 0x3E007C00108422109F6A10884210F8000 (n 0x3E007C00108422109F4A11F84210F8000 (f 0x3E007C00108422109F4211F8C210F8000) z) (f 0x3E007C00108422109F84210CA108F8000)) (n 0x3E007C00108422909F4A11F84210F8000 (f 0x3E007C00108422909F4211F84210F8000) (f 0x3E007C00108424210884210A9095F8000))) (n 0x3E007C00108424A11F6B19F84210F8000 (n 0x3E007C00108424211F6B19F84210F8000 (f 0x3E007C00108424211F6319F8C210F8000) (f 0x3E007C00108424A11F6319F84210F8000)) (n 0x3E007C0010852210844A10884210F8000 (f 0x3E007C001085221084421088C210F8000) (f 0x3E007C0010852290844210884210F8000)))) (n 0x3E007C001085F210844A10884210F8421 (n 0x3E007C001085F2108442108AC210F8000 (n 0x3E007C001085F21084421088C610F8000 (n 0x3E007C001085F21084421088C210F8842 (f 0x3E007C001085F21084421088C210F8421) z) (f 0x3E007C001085F21084421088FE10F8000)) (n 0x3E007C001085F210844211F8C210F8000 (f 0x3E007C001085F2108442108CC210F8000) (f 0x3E007C001085F210844A10884210F8000))) (n 0x3E007C001085F210844A10984210F8000 (n 0x3E007C001085F210844A10887E10F8000 (f 0x3E007C001085F210844A10884210F8842) (f 0x3E007C001085F210844A1088C210F8000)) (n 0x3E007C001085F210846A10884210F8000 (f 0x3E007C001085F210844A11F84210F8000) (f 0x3E007C001085F2108484210CA108F8000))))))

theorem d_7_7_3 : Dead 20 G 7 7 t_7_7_3 := u_7_7 _ (by decide +kernel)

def t_7_7_4 : BinaryTree ℕ := (n 0x3E007C0021084318DF421088C210F8000 (n 0x3E007C001085F421086318C8C210F8000 (n 0x3E007C001085F29084421088C210F8000 (n 0x3E007C001085F290844210884210F8000 (n 0x3E007C001085F213E4421088C210F8000 (n 0x3E007C001085F2109F4A10884210F8000 (f 0x3E007C001085F2109F421088C210F8000) z) (f 0x3E007C001085F213E44A10884210F8000)) (n 0x3E007C001085F290844210884210F8842 (f 0x3E007C001085F290844210884210F8421) (f 0x3E007C001085F290844210887E10F8000))) (n 0x3E007C001085F290A44210884210F8000 (n 0x3E007C001085F290854210884210F8000 (n 0x3E007C001085F290844A10884210F8000 (f 0x3E007C001085F290844211F84210F8000) z) (f 0x3E007C001085F2909F4210884210F8000)) (n 0x3E007C001085F294A54210884210F9000 (f 0x3E007C001085F293E44210884210F8000) (f 0x3E007C001085F294A54310884210F8000)))) (n 0x3E007C0010BFF210844A10884210F8000 (n 0x3E007C001085F4A1086B18C84210F8000 (n 0x3E007C001085F4210884210A9084F8000 (n 0x3E007C001085F421086B18C84210F8000 (f 0x3E007C001085F421086908484210F8000) z) (f 0x3E007C001085F4A1086318C84210F8000)) (n 0x3E007C0010A5221084421088C631F8000 (f 0x3E007C001085F6318C8C631C6318F8000) (f 0x3E007C0010BFF21084421088C210F8000))) (n 0x3E007C001885F210844A10884210F8000 (n 0x3E007C001185F294A54210884210F8000 (f 0x3E007C0010BFF290844210884210F8000) (f 0x3E007C001885F21084421088C210F8000)) (n 0x3E007C001885F290844210884210F8000 (f 0x3E007C001885F210844A11F84210F8000) (f 0x3E007C001885F2909F4210884210F8000))))) (n 0x3E007C00210844A53F5295F84210F8000 (n 0x3E007C00210844A1085A95F84210F8000 (n 0x3E007C00210844211F5295F8C210F8000 (n 0x3E007C0021084421088C210F8000F885F (n 0x3E007C0021084421085295F8C210F8000 (f 0x3E007C0021084318DF4A10884210F8000) z) (f 0x3E007C0021084421088C210F8842F885F)) (n 0x3E007C00210844291F4AD3F84210F8000 (f 0x3E007C00210844291F4A53F84210F8000) (f 0x3E007C00210844A1085295F84210F8000))) (n 0x3E007C00210844A11F5295F84210F8000 (n 0x3E007C00210844A10984210F8000F885F (n 0x3E007C00210844A10884210F8842F885F (f 0x3E007C00210844A10884210F8000F885F) z) (f 0x3E007C00210844A10984210F8842F885F)) (n 0x3E007C00210844A5295294A84210F8010 (f 0x3E007C00210844A11F5A95F84210F8000) (f 0x3E007C00210844A5395295A84210F8000)))) (n 0x3E007C002109F318DF4A10884210F8000 (n 0x3E007C002109F294A54290884210F8000 (n 0x3E007C00210845295F6B5BF84210F8000 (n 0x3E007C00210844A53F84210F8000FA95F (f 0x3E007C00210844A53F739DF84210F8000) z) (f 0x3E007C002109F294A54210887E10F8842)) (n 0x3E007C002109F2FCA54210884210F8842 (f 0x3E007C002109F294BF4290884210F8000) (f 0x3E007C002109F318DF421088C210F8000))) (n 0x3E007C002109F4A5295295F84210F8000 (n 0x3E007C002109F421088C631F8842FC210 (f 0x3E007C002109F421086B5AD84210F8842) (f 0x3E007C002109F42908842108C631F8000)) (n 0x3E007C002109F4A52984210F8000FA94A (f 0x3E007C002109F4A529739DF84210F8000) (f 0x3E007C002109F4A53F5294A84210F8000))))))

theorem d_7_7_4 : Dead 20 G 7 7 t_7_7_4 := u_7_7 _ (by decide +kernel)

def t_7_7_5 : BinaryTree ℕ := (n 0x3E007C00294A54211F739DF84210F8000 (n 0x3E007C00290844210884210F8842F885F (n 0x3E007C002189F29CA54210884210F8000 (n 0x3E007C00213E44A53F5295F84210F8000 (n 0x3E007C002109F5294A6B5BF84210F8000 (n 0x3E007C002109F5294A6B5AD84210F8000 (f 0x3E007C002109F4A53F5295F84210F8000) z) (f 0x3E007C002109F5294A84210CE739F8000)) (n 0x3E007C002189F294A54210884210F8000 (f 0x3E007C00218844211F4A53F84210F8000) (f 0x3E007C002189F294BF4210884210F8000))) (n 0x3E007C0029084318DF4210884210F8000 (n 0x3E007C0028000318DF4210884210F8000 (n 0x3E007C002189F42108842108C631F8000 (f 0x3E007C002189F29CBF4210884210F8000) z) (f 0x3E007C0028421318DF4210884210F8000)) (n 0x3E007C0029084421085295F84210F8000 (f 0x3E007C0029084398DF4210884210F8000) (f 0x3E007C00290844210884210F8000F885F)))) (n 0x3E007C00294A5318DF4210884210F8842 (n 0x3E007C002909F398DF4210884210F8000 (n 0x3E007C00290854210884210F8842F885F (n 0x3E007C00290854210884210F8000F885F (f 0x3E007C00290844211F5295F84210F8000) z) (f 0x3E007C002909F318DF4210884210F8000)) (n 0x3E007C00294A5318D64210884210F8000 (f 0x3E007C00294A5318C64210884210F8010) (f 0x3E007C00294A5318DF4210884210F8000))) (n 0x3E007C00294A5421086319F84210F8842 (n 0x3E007C00294A5318DF4211F84210F8000 (f 0x3E007C00294A5318DF4210887E10F8000) (f 0x3E007C00294A531BFF4210884210F8000)) (n 0x3E007C00294A54210884210F8000F98DF (f 0x3E007C00294A542108739DF84210F8000) (f 0x3E007C00294A54210884210F8842F98DF))))) (n 0x3E007C00318DF421086B5BF84210F8000 (n 0x3E007C00294BF4210884210F8000F98DF (n 0x3E007C00294BF318DF4211F84210F8000 (n 0x3E007C00294BF318DF4210884210F8000 (n 0x3E007C00294BF318C64211F84210F8000 (f 0x3E007C00294B5318D64210884210F8000) z) (f 0x3E007C00294BF318DF4210887E10F8000)) (n 0x3E007C00294BF42108739DF84210F8000 (f 0x3E007C00294BF31BFF4210884210F8000) (f 0x3E007C00294BF4210884210F8000F98C6))) (n 0x3E007C002FCA5318DF4210884210F8000 (n 0x3E007C00297FF318DF4210884210F8000 (n 0x3E007C00297E531BFF4210884210F8000 (f 0x3E007C00297E5318DF4210884210F8000) z) (f 0x3E007C00297FF31BFF4210884210F8000)) (n 0x3E007C00318C64211F6B5BF84210F8000 (f 0x3E007C002FCBF318DF4210884210F8000) (f 0x3E007C00318DF421086B5AD84210F8000)))) (n 0x3E007C004A5296318C6319F84210F8842 (n 0x3E007C00421086B5BF739DF84210F8000 (n 0x3E007C00421086319F6B5AD84210F8842 (n 0x3E007C00318DF4210884210AD6BFF8000 (f 0x3E007C00318DF4210884210AD6B5F8000) z) (f 0x3E007C00421086B5AD739DF84210F8000)) (n 0x3E007C004A5295295F6318C84210F8000 (f 0x3E007C004211F6B5BF739DF84210F8000) (f 0x3E007C004A5295295F6319F84210F8000))) (n 0x3E007C004A5296319F739DF84210F8000 (n 0x3E007C004A5296318C84210F8000F885F (f 0x3E007C004A5296318C739DF84210F8000) (f 0x3E007C004A5296318C84210F8842F885F)) (n 0x3E007C004A53F5295F6318C84210F8000 (f 0x3E007C004A53F5294A6319F84210F8000) (f 0x3E007C004A53F5295F6319F84210F8000))))))

theorem d_7_7_5 : Dead 20 G 7 7 t_7_7_5 := u_7_7 _ (by decide +kernel)

def t_7_7_6 : BinaryTree ℕ := (n 0x3E00842121084429188421087E10F8000 (n 0x3E008421210844210887E10F8000F8BFF (n 0x3E008421108426319F87E10C7F18F8000 (n 0x3E007C005295F6319F6B5BF84210F8000 (n 0x3E007C005294A6319F6B5AD84210F8000 (n 0x3E007C004A53F6319F84210F8000F8842 (f 0x3E007C004A53F6319F739DF84210F8000) z) (f 0x3E007C005294A6319F6B5BF84210F8000)) (n 0x3E008421108426319F87E10C6318F8000 (f 0x3E007D00084211085F6318C84210F8000) (f 0x3E008421108426319F87E10C631FF8000))) (n 0x3E0084211085F6318C87E10C7F18F8000 (n 0x3E008421108426319F87E10F8000FA11F (n 0x3E008421108426319F87E10F8000FA108 (f 0x3E008421108426319F87E10C7F1FF8000) z) (f 0x3E0084211085F6318C87E10C6318F8000)) (n 0x3E00842121084421086319F87E10F8842 (f 0x3E0084211085F6318C87E10F8000FA108) (f 0x3E0084212108442108739DF87E10F8000)))) (n 0x3E008421210844211F47D0887E10F8842 (n 0x3E008421210844210887E10F885FFFC00 (n 0x3E008421210844210887E10F8842FA95F (n 0x3E008421210844210887E10F8842F8BFF (f 0x3E008421210844210887E10F8000FA95F) z) (f 0x3E008421210844210887E10F885FFC210)) (n 0x3E008421210844210887E10F885FFFE10 (f 0x3E008421210844210887E10F885FFFC42) (f 0x3E008421210844210887E10F885FFFE52))) (n 0x3E008421210844211F87E10F8000FA95F (n 0x3E008421210844211F87E10C7F18F8842 (f 0x3E008421210844211F739DF87E10F8000) (f 0x3E008421210844211F87E10F8000F8BE2)) (n 0x3E008421210844211F87E10F8842FFE10 (f 0x3E008421210844211F87E10F8842FC210) (f 0x3E008421210844290884210F801FFFC00))))) (n 0x3E0084212109F5294A87E10C6318F8000 (n 0x3E0084212109F42108739DF87E10F8000 (n 0x3E008421210845295F87E10C7F18F8000 (n 0x3E008421210845295F87E10C6318F8000 (n 0x3E0084212108447D085295F87E10F8000 (f 0x3E008421210844291F8421087E10F8000) z) (f 0x3E008421210845295F87E10C631FF8000)) (n 0x3E0084212109F27C844210887E10F8842 (f 0x3E008421210845295F87E10C7F1FF8000) (f 0x3E0084212109F421086318C87E10F8842))) (n 0x3E0084212109F4210887E10F8842FFC00 (n 0x3E0084212109F4210887E10F8000FA94A (n 0x3E0084212109F4210887E10F8000F8BE2 (f 0x3E0084212109F4210887E10A7E94F8842) z) (f 0x3E0084212109F4210887E10F8842FC210)) (n 0x3E0084212109F429088421087E10F8000 (f 0x3E0084212109F4210887E10F8842FFE10) (f 0x3E0084212109F4290884210F8000FFC00)))) (n 0x3E0084212189F4210884210F8000FFC00 (n 0x3E008421218844210884210F801FFFC00 (n 0x3E008421213E44211F87E10F8000F8842 (n 0x3E008421213E44210887E10F8000F885F (f 0x3E0084212109F5294A87E10C7F18F8000) z) (f 0x3E008421213FF4210887E10F8000F8842)) (n 0x3E00842121894421088421087E10F8000 (f 0x3E008421218844211F8421087E10F8000) (f 0x3E0084212189F421088421087E10F8000))) (n 0x3E008421318DF421086318C87E10F8000 (n 0x3E00842127C84318DF4210887E10F8000 (f 0x3E00842127C00318DF4210884210F8000) (f 0x3E008421318C64211F6319F87E10F8000)) (n 0x3E008421318DF4210887E10A7E94F8000 (f 0x3E008421318DF421086319F87E10F8000) (f 0x3E008421421086318C6319F87E10F8842))))))

theorem d_7_7_6 : Dead 20 G 7 7 t_7_7_6 := u_7_7 _ (by decide +kernel)

def t_7_7_7 : BinaryTree ℕ := (n 0x3E00FC21210844210884210F8010F8852 (n 0x3E00FC001085F21084421088FE10F8000 (n 0x3E00843F0FC21218844210884210F8000 (n 0x3E008421421086319F87E10F8000F8842 (n 0x3E008421421086318C87E10F8842F885F (n 0x3E008421421086318C87E10F8000F885F (f 0x3E008421421086318C739DF87E10F8000) z) (f 0x3E008421421086319F739DF87E10F8000)) (n 0x3E0084214211F6319F87E10F8000F8842 (f 0x3E0084214211F6319F739DF87E10F8000) (f 0x3E00843F0FC21210844290884210F8000))) (n 0x3E0087E1210844210887E10F8000F885F (n 0x3E00843F21084429088421087E10F8000 (n 0x3E00843F210844210887E10F8842FC210 (f 0x3E00843F108426318C87E10C6318F8000) z) (f 0x3E00843F21884421088421087E10F8000)) (n 0x3E00FC001085F210844210887E10F8000 (f 0x3E0087E12109F4210887E10F8000F8842) (f 0x3E00FC001085F21084421088C210F8000)))) (n 0x3E00FC211085F421086318C87E10F8000 (n 0x3E00FC00210844210884210F8842F885F (n 0x3E00FC001885F210844210884210F8000 (n 0x3E00FC001085F290844210884210F8000 (f 0x3E00FC001085F210844A10884210F8000) z) (f 0x3E00FC00210844210884210F8000F885F)) (n 0x3E00FC2110852210844210887E10F8000 (f 0x3E00FC2110842210844210887E10F8010) (f 0x3E00FC211085F210844210887E10F8842))) (n 0x3E00FC2121084421084211F87E10F8842 (n 0x3E00FC21210842109F4210887E10F8842 (f 0x3E00FC2110BFF210844210887E10F8000) (f 0x3E00FC2121084318DF4210887E10F8000)) (n 0x3E00FC21210844210884210F8000F8852 (f 0x3E00FC2121084421085295F87E10F8000) (f 0x3E00FC21210844210884210F8010F8842))))) (n 0x3E010842210844211F8C2108FE10F8000 (n 0x3E00FC212109F318DF4210887E10F8000 (n 0x3E00FC21210844210887E10F801FF8842 (n 0x3E00FC21210844210884210F885FFFC42 (n 0x3E00FC21210844210884210F885FFFC00 (f 0x3E00FC21210844210884210F8842F8852) z) (f 0x3E00FC21210844210887E10F8000F885F)) (n 0x3E00FC21210844211F5295F87E10F8000 (f 0x3E00FC21210844210887E10F8842F885F) (f 0x3E00FC21210944210884210F8000F8842))) (n 0x3E010842210844210887E108FE31F8010 (n 0x3E00FC212109F4210884210F8842FFC00 (f 0x3E00FC212109F4210884210F8000F98C6) (f 0x3E00FC212109F4210887E10F8000F8842)) (n 0x3E010842210844211F87E108C210F8000 (f 0x3E010842210844211887E108FE31F8000) (f 0x3E010842210844211F87E108FE10F8000)))) (n 0x3E0108422109F4210887E108C7F1F8000 (n 0x3E010842210944210887E108FE31F8000 (n 0x3E010842210844A53F87E10C6318F8000 (n 0x3E010842210844A11F8421087E10F8000 (f 0x3E010842210844211F8FE31C7F18F8000) z) (f 0x3E010842210844A53F87E10C631FF8000)) (n 0x3E0108422109F2FCA54210887E10F8000 (f 0x3E010842210954210887E108FE31F8000) (f 0x3E0108422109F4210887E108C210F8000))) (n 0x3E0108422109F4210887E10AFEB5F8000 (n 0x3E0108422109F4210887E108FE31F8000 (f 0x3E0108422109F4210887E108FE10F8000) (f 0x3E0108422109F4210887E108FFF1F8000)) (n 0x3E0108422109F421088FE31A7E94F8000 (f 0x3E0108422109F421088C2108FE10F8000) (f 0x3E0108422109F421088FE31F8000FFE10))))))

theorem d_7_7_7 : Dead 20 G 7 7 t_7_7_7 := u_7_7 _ (by decide +kernel)

def t_7_7_8 : BinaryTree ℕ := (n 0x3E01085F21084421088FE31F8000FFE10 (n 0x3E0108424211F6319F87E108C631F8000 (n 0x3E010842294A5421086319F87E10F8000 (n 0x3E010842213FF4210887E108C631F8000 (n 0x3E010842213E44211F87E108C631F8000 (n 0x3E0108422109F4A52987E10C6318F8000 (f 0x3E0108422109F4A1088421087E10F8000) z) (f 0x3E010842213E44211F87E108FE31F8000)) (n 0x3E010842290844211F8421087E10F8000 (f 0x3E010842213FF4210887E108FE31F8000) (f 0x3E0108422909F421088421087E10F8000))) (n 0x3E010842421086319F87E108C631F8000 (n 0x3E010842421086319F6B5AD87E10F8000 (n 0x3E010842294BF421086319F87E10F8000 (f 0x3E010842294A54211F6319F87E10F8000) z) (f 0x3E010842421086319F6B5BF87E10F8000)) (n 0x3E0108424211F6318C87E108FE31F8000 (f 0x3E010842421086319F87E108FE31F8000) (f 0x3E0108424211F6319F6B5BF87E10F8000)))) (n 0x3E01085F210844210887E108FE31F8000 (n 0x3E01085F210842FCA54210887E10F8000 (n 0x3E010852210844210887E108FE31F8000 (n 0x3E0108424A5296318C6319F87E10F8000 (f 0x3E0108424211F6319F87E108FE31F8000) z) (f 0x3E010853210844210887E108FE31F8000)) (n 0x3E01085F210844210887E108C7F1F8000 (f 0x3E01085F210844210887E108C210F8000) (f 0x3E01085F210844210887E108FE10F8000))) (n 0x3E01085F21084421088C2108FE10F8000 (n 0x3E01085F210844210887E108FFF1F8000 (f 0x3E01085F210844210887E108FE31F8842) (f 0x3E01085F210844210887E10AFEB5F8000)) (n 0x3E01085F21084421088FE31A7E94F8000 (f 0x3E01085F21084421088FE3197E52F8000) (f 0x3E01085F21084421088FE31C7F18F8000))))) (n 0x3E021084294A5421084211F87E10F8842 (n 0x3E01085F421086318C87E108C631F8000 (n 0x3E01085F213E44210887E108FE31F8000 (n 0x3E01085F2109F4210887E108FE31F8000 (n 0x3E01085F210844A52987E10C6318F8000 (f 0x3E01085F210844A1088421087E10F8000) z) (f 0x3E01085F213E44210887E108C631F8000)) (n 0x3E01085F294A5421086318C87E10F8000 (f 0x3E01085F29084421088421087E10F8000) (f 0x3E01085F421086318C6B5AD87E10F8000))) (n 0x3E010BE22109F4210887E108FE31F8000 (n 0x3E010BE2210844211F87E108FE31F8000 (n 0x3E010BE2210844211F87E108C631F8000 (f 0x3E01085F421086318C87E108FE31F8000) z) (f 0x3E010BE22109F4210887E108C631F8000)) (n 0x3E010BFF210844210887E108FE31F8000 (f 0x3E010BFF210844210887E108C631F8000) (f 0x3E0210842109F4210887E108FE31F8842)))) (n 0x3E0210844210887E108FE31F8842F885F (n 0x3E021084421085295F87E108C631F8000 (n 0x3E021084318DF4210887E108FE31F8000 (n 0x3E021084294A54211F5295F87E10F8000 (f 0x3E021084294A5421085295F87E10F8000) z) (f 0x3E021084421084211F87E108FE31F8842)) (n 0x3E0210844210887E108FE31F8000F885F (f 0x3E021084421085295F87E108FE31F8000) (f 0x3E0210844210887E108FE31F801FF8842))) (n 0x3E0210844A5295295F8421087E10F8000 (n 0x3E0210844211F5295F87E108C631F8000 (f 0x3E0210844211F5294A87E108FE31F8000) (f 0x3E0210844211F5295F87E108FE31F8000)) (n 0x3E02109F294A5421085294A87E10F8000 (f 0x3E0210844A53F5295F8421087E10F8000) (f 0x3E02109F294BF421085294A87E10F8000))))))

theorem d_7_7_8 : Dead 20 G 7 7 t_7_7_8 := u_7_7 _ (by decide +kernel)

def t_7_7_9 : BinaryTree ℕ := (n 0x81F07C00087E1213E44210884210F8000 (n 0x3F007C001084221084421088C210F8000 (n 0x3E0294A5318DF421088421087E10F8000 (n 0x3E02109F4210887E108FE31F8000F8842 (n 0x3E02109F421085294A87E108C631F8000 (n 0x3E02109F318DF4210887E108FE31F8000 (f 0x3E02109F318C64210887E108FE31F8000) z) (f 0x3E02109F421085294A87E108FE31F8000)) (n 0x3E0294A5318C6421084211F87E10F8000 (f 0x3E02109F4A5295294A8421087E10F8000) (f 0x3E0294A5318C64211F8421087E10F8000))) (n 0x3F007C0008421210844290884210F8000 (n 0x3F007C0008421108426318CC6318F8000 (n 0x3E0294BF318DF421088421087E10F8000 (f 0x3E0294BF318C6421088421087E10F8000) z) (f 0x3F007C0008421210844210887E10F8842)) (n 0x3F007C0008421218844210884210F8000 (f 0x3F007C0008421210845294AC6318F8000) (f 0x3F007C000FC21210844210884210F8842)))) (n 0x3FF07C0008421108426318C84210F8100 (n 0x3F00FC2110842210844210887E10F8000 (n 0x3F007C00210844A5295294A84210F8000 (n 0x3F007C0010842290844210884210F8000 (f 0x3F007C0010842210844A10884210F8000) z) (f 0x3F007C00294A5318C64210884210F8000)) (n 0x3F010842210844210887E108FE31F8000 (f 0x3F00FC21210844210884210F8000F8842) (f 0x3F110842210844210887E108FE31F8000))) (n 0x3FF08421210844210887E10F8842F8BE2 (n 0x3FF07C00297E531BE64210884210F8000 (f 0x3FF07C0008421108426318C84310F8000) (f 0x3FF07D0008421108426318C84210F8000)) (n 0x3FF0FC2110BE2210844210887E10F8000 (f 0x3FF087E1210844210887E10F8000F8842) (f 0x3FF10BE2210844210887E108FE31F8000))))) (n 0x7C000842110BF2210844210884210F8842 (n 0x7C0008421108426319F84210F83E0FA11F (n 0x7C00083E01085F210844A10884210F8000 (n 0xBF007C0008421210844210887E10F8000 (n 0xBE007C00084214211F6319F84210F8000 (f 0x81F07C00213E4297E54210884210F8000) z) (f 0x7C00083E01085F21084421088C210F8000)) (n 0x7C00083E01085F290844210884210F8000 (f 0x7C00083E01085F213E44210884210F8000) (f 0x7C00083E01085F293E44210884210F8000))) (n 0x7C000842110BE22108442108C6318F8010 (n 0x7C000842110BE2210844210884210F8852 (n 0x7C00084211085F6318C84210F83E0FA108 (f 0x7C00084211085F210844210884210F8300) z) (f 0x7C000842110BE2210844210887E10F8010)) (n 0x7C000842110BE2421086318C84210F8010 (f 0x7C000842110BE2213E44210884210F8010) (f 0x7C000842110BE26319F84210C6318F8000)))) (n 0x7C0008421210844210880210F8842F8BE2 (n 0x7C000842110BF2213F44210884210F8000 (n 0x7C000842110BF22108442108C6318F8000 (n 0x7C000842110BF2210844210887E10F8000 (f 0x7C000842110BF2210844210884210F8852) z) (f 0x7C000842110BF2213E44210884210F8000)) (n 0x7C000842110BFF210844210884210F8100 (f 0x7C000842110BF2421086318C84210F8000) (f 0x7C000842110BFF210844210884310F8000))) (n 0x7C0008421210944210884210F8842F8BE2 (n 0x7C0008421210844210884210F8852F8BE2 (f 0x7C0008421210844210884210F8842F8BF2) (f 0x7C0008421210844210884210F8852F8BF2)) (n 0x7C00084212109F4210884210F8BE2FFC00 (f 0x7C00084212109F213E44290884210F8000) (f 0x7C00084212109F4210887E10F8000F8BE2))))))

theorem d_7_7_9 : Dead 20 G 7 7 t_7_7_9 := u_7_7 _ (by decide +kernel)

def t_7_7_10 : BinaryTree ℕ := (n 0x7C00087E11085F42108633EC84210F8000 (n 0x7C000843F213E44210884210F8000F8BE2 (n 0x7C00084212189F4210884210F8000F83E0 (n 0x7C0008421213E431BE64210884210F8010 (n 0x7C0008421213E42189F4210884210F8000 (n 0x7C0008421213E4213FF4290884210F8000 (f 0x7C00084212109F4290884210F8000F83E0) z) (f 0x7C0008421213E421BFF4210884210F8000)) (n 0x7C0008421213F431BF64210884210F8000 (f 0x7C0008421213E431BF64210884210F8000) (f 0x7C00084212189F21BE44210884210F8000))) (n 0x7C000843F087E1218844210884210F8000 (n 0x7C0008431210844210884210F8842F8BE2 (n 0x7C0008421421086319F84210F8000F8BE2 (f 0x7C000842121BE421BFF4210884210F8000) z) (f 0x7C000843F087E1210844290884210F8000)) (n 0x7C000843F210844210884210F8800F8BE0 (f 0x7C000843F10BE26318C84210C6318F8000) (f 0x7C000843F210844290884210F8000F83E0)))) (n 0x7C00087E1087FF218844210884210F8000 (n 0x7C000843F297E531BE64210884210F8000 (n 0x7C000843F213E44210884210F8842F9084 (n 0x7C000843F213E44210884210F8000F9BE6 (f 0x7C000843F213E44210884210F8000F98C6) z) (f 0x7C000843F218844210884210F8000F83E0)) (n 0x7C000843F421086318C84210F8000F8BE2 (f 0x7C000843F31BE64210884210A53F4F8000) (f 0x7C00087E1087FF210844290884210F8000))) (n 0x7C00087E110852213E44210884210F8000 (n 0x7C00087E1108426319F84210C6318F8000 (f 0x7C00087E110842213E44210884210F8010) (f 0x7C00087E1108426319F84210F8000FA108)) (n 0x7C00087E11085F210844A10884210F8000 (f 0x7C00087E11085F21084421088C210F8000) (f 0x7C00087E11085F290844210884210F8000))))) (n 0x7C00087E1213E431BFF4210884210F8000 (n 0x7C00087E110BFF421086318C84210F8000 (n 0x7C00087E110BE24211F6318C84210F8000 (n 0x7C00087E11085F6318C84210F8000FA108 (n 0x7C00087E11085F6318C84210C6318F8000 (f 0x7C00087E11085F4A5296318C84210F8000) z) (f 0x7C00087E110BE2210844210884210F8010)) (n 0x7C00087E110BF2210844210884210F8000 (f 0x7C00087E110BE24211F6319F84210F8000) (f 0x7C00087E110BFF213E44210884210F8000))) (n 0x7C00087E12109F4210884210F8000F98C6 (n 0x7C00087E1210844211F84210F8842FA108 (n 0x7C00087E1210844210884210F8010F8852 (f 0x7C00087E1210844210884210F8000F8852) z) (f 0x7C00087E12109F4210884210F8000F8BE2)) (n 0x7C00087E12109F4210884210F8842FC210 (f 0x7C00087E12109F4210884210F8842F9084) (f 0x7C00087E1213E4318DF4210884210F8000)))) (n 0x7C00087E1421086319F84210F8000F8842 (n 0x7C00087E1294BF318DF4210884210F8000 (n 0x7C00087E1213FF4210884210F8000F8842 (n 0x7C00087E1213E44210884210F8000F885F (f 0x7C00087E1213E4421085295F84210F8000) z) (f 0x7C00087E1294A5318DF4210884210F8000)) (n 0x7C00087E1297FF318DF4210884210F8000 (f 0x7C00087E1297E5318DF4210884210F8000) (f 0x7C00087E1421086318C84210F8000F885F))) (n 0x7C000FC2110BE2210844210884210F8010 (n 0x7C00087F110BF2210844210884210F8000 (f 0x7C00087F110842213F44210884210F8000) (f 0x7C00087F1210844210884210F8000F8842)) (n 0x7C000FC212109F4210884210F8000F8BE2 (f 0x7C000FC2110BF2210844210884210F8000) (f 0x7C00108422109F213E4421088C210F8000))))))

theorem d_7_7_10 : Dead 20 G 7 7 t_7_7_10 := u_7_7 _ (by decide +kernel)

def t_7_7_11 : BinaryTree ℕ := (n 0x7C001085F290844210884210F8000F83E0 (n 0x7C001085F21084213E44A10884210F8000 (n 0x7C0010842213F4297F54210884210F8000 (n 0x7C0010842213E4213FF4A10884210F8000 (n 0x7C00108422109F421088C631F83E0FC210 (n 0x7C00108422109F280004210884210F83E0 (f 0x7C00108422109F213E44A10884210F8000) z) (f 0x7C0010842213E4213FF421088C210F8000)) (n 0x7C0010842213E44211F8C631C6318F8000 (f 0x7C0010842213E4297E54210884210F8010) (f 0x7C0010842213F4297E54210884210F8000))) (n 0x7C001085F10BE221084421088C210F8000 (n 0x7C0010842297E542108633FF84210F8000 (n 0x7C0010842293E4293FF4210884210F8000 (f 0x7C00108422909F293E44210884210F8000) z) (f 0x7C0010852213E4297E54210884210F8000)) (n 0x7C001085F10BE2290844210884210F8000 (f 0x7C001085F10BE2210844A10884210F8000) (f 0x7C001085F21084213E4421088C210F8000)))) (n 0x7C001085F213E4297E54210887E10F8000 (n 0x7C001085F213E4290844210884210F8000 (n 0x7C001085F21084421088C631F83E0FC210 (n 0x7C001085F21084421088C210F8000F83E0 (f 0x7C001085F21084280004210884210F83E0) z) (f 0x7C001085F210844A10884210F8000F83E0)) (n 0x7C001085F213E4294A54210887E10F8000 (f 0x7C001085F213E4293E44210884210F8000) (f 0x7C001085F213E4297E54210884210F8000))) (n 0x7C001085F213E44210884210AD7F5F8000 (n 0x7C001085F213E42FFE54210884210F8000 (f 0x7C001085F213E42FCA54210884210F8000) (f 0x7C001085F213E442108842108C7F1F8000)) (n 0x7C001085F213E44A5296318C84210F8000 (f 0x7C001085F213E4421088C631C6318F8000) (f 0x7C001085F29084293E44210884210F8000))))) (n 0x7C0010BE22109F42108842108FE31F8000 (n 0x7C0010BE210BFF290844210884210F8000 (n 0x7C001085F297E54210884210F8000F9084 (n 0x7C001085F297E542108633EC84210F8000 (n 0x7C001085F297E531BE64210884210F8000 (f 0x7C001085F290A44210884210F8000F83E0) z) (f 0x7C001085F297E54210884210A53F4F8000)) (n 0x7C0010BE210BFF21084421088C210F8000 (f 0x7C001085F297E54210884210F8000F93E4) (f 0x7C0010BE210BFF210844A10884210F8000))) (n 0x7C0010BE22109F294BF4210887E10F8000 (n 0x7C0010BE22109F294A54210884210F8842 (f 0x7C0010BE2210844211F8C631C6318F8000) (f 0x7C0010BE22109F294A54210887E10F8000)) (n 0x7C0010BE22109F2FCA54210884210F8000 (f 0x7C0010BE22109F297E54210884210F8000) (f 0x7C0010BE22109F42108842108C7F1F8000)))) (n 0x7C0010BE2294BF421086319F84210F8000 (n 0x7C0010BE2294A531BFF4210884210F8000 (n 0x7C0010BE2213FF297E54210884210F8000 (n 0x7C0010BE22109F4210887E108FE31F8000 (f 0x7C0010BE22109F4210887E108C631F8000) z) (f 0x7C0010BE2294A5318DF4210884210F8000)) (n 0x7C0010BE2294BF318DF4210884210F8000 (f 0x7C0010BE2294A5421086319F84210F8000) (f 0x7C0010BE2294BF31BFF4210884210F8000))) (n 0x7C0010BE24A5296318C6319F84210F8000 (n 0x7C0010BE2421086319F6B5BF84210F8000 (f 0x7C0010BE2421086319F6B5AD84210F8000) (f 0x7C0010BE2421086319F842108C631F8000)) (n 0x7C00210844A53F5295F84210F8000F83E0 (f 0x7C0010BFF213E4297E54210884210F8000) (f 0x7C002109F213E44A5295294A84210F8000))))))

theorem d_7_7_11 : Dead 20 G 7 7 t_7_7_11 := u_7_7 _ (by decide +kernel)

def t_7_7_12 : BinaryTree ℕ := (n 0x7D000842110BFF210844210884210F8000 (n 0x7C00213E431BE64211F4A52984210F8000 (n 0x7C00213E4294A531BFF4210884210F8000 (n 0x7C002109F297E54210884210F8000F8842 (n 0x7C002109F294BF4210884210F83E0F8842 (n 0x7C002109F294A54210884210F8842F8BE2 (f 0x7C002109F294A54210884210F83E0F8842) z) (f 0x7C002109F297E531BE64210884210F8000)) (n 0x7C00213E4213FF4A5295294A84210F8000 (f 0x7C002109F4A5295294A84210F8000F83E0) (f 0x7C00213E4294A5318DF4210884210F8000))) (n 0x7C00213E4297E531BFF4210884210F8000 (n 0x7C00213E4294BF318DF4210884210F8000 (n 0x7C00213E4294A5421085295F84210F8000 (f 0x7C00213E4294A5421084211F84210F8842) z) (f 0x7C00213E4297E5318DF4210884210F8000)) (n 0x7C00213E4297E54210884210F8000F885F (f 0x7C00213E4297E5421085295F84210F8000) (f 0x7C00213E4297FF31BFF4210884210F8000)))) (n 0x7C00294BF297E5318C64210884210F8000 (n 0x7C00294A5318DF31BE64210884210F8000 (n 0x7C00213FF297E54210884210F8000F8842 (n 0x7C00213FF297E531BE64210884210F8000 (f 0x7C00213E431BFF421084A52984210F8000) z) (f 0x7C00294A5297E5318DF4210884210F8000)) (n 0x7C00294A531BE631BFF4210884210F8000 (f 0x7C00294A5318DF4210884210F8000F83E0) (f 0x7C00294A531BE6421084211F84210F8000))) (n 0x7C00297E5297FF31BE64210884210F8000 (n 0x7C00294BF318DF4210884210F8000F83E0 (f 0x7C00294BF318C64210884210F8000F83E0) (f 0x7C00297E5297FF318C64210884210F8000)) (n 0x7C00297E531BE6421084211F84210F8000 (f 0x7C00297E531BE631BFF4210884210F8000) (f 0x7C00297E531BE64210884210F8000F801F))))) (n 0x842110842213FF4210887E10F8000F83E0 (n 0x842110842213E44211F87E10C6318F8000 (n 0x842110842213E4421086319F87E10F8000 (n 0x8421108422109F4210887E10F83E0FFC00 (n 0x842110842210844211F87E10F83E0FFE10 (f 0x83E00FC001085F210844210884210F8000) z) (f 0x8421108422109F4210887E10F83E0FFE10)) (n 0x842110842213E44211F843F087E10F8000 (f 0x842110842213E442108633FF87E10F8000) (f 0x842110842213E44211F87E1087FF0F8000))) (n 0x842110842213FF42108843F087E10F8000 (n 0x842110842213E44211F87E10F8000FA108 (n 0x842110842213E44211F87E10F8000F83E0 (f 0x842110842213E44211F87E10C7F18F8000) z) (f 0x842110842213FF27FE44210887E10F8000)) (n 0x842110842213FF4210887E10A53F4F8000 (f 0x842110842213FF4210887E1087FF0F8000) (f 0x842110842213FF4210887E10A7FF4F8000)))) (n 0x84211085F213E4421086318C87E10F8000 (n 0x84211085F210844210887E10F83E0FFC00 (n 0x8421108424211F6319F87E10F8000F83E0 (n 0x842110842421086319F87E10F8000F83E0 (f 0x842110842213FF4210887E10F8000F93E4) z) (f 0x84211085F210844210887E10F83E0FA108)) (n 0x84211085F213E427C844210887E10F8000 (f 0x84211085F210844210887E10F83E0FFE10) (f 0x84211085F213E427FE44210887E10F8000))) (n 0x84211085F213E44210887E10A53F4F8000 (n 0x84211085F213E442108843F087E10F8000 (f 0x84211085F213E442108633EC87E10F8000) (f 0x84211085F213E44210887E1087FF0F8000)) (n 0x84211085F213E44210887E10A7FF4F8000 (f 0x84211085F213E44210887E10A7E94F8000) (f 0x84211085F213E44210887E10C6318F8000))))))

theorem d_7_7_12 : Dead 20 G 7 7 t_7_7_12 := u_7_7 _ (by decide +kernel)

def t_7_7_13 : BinaryTree ℕ := (n 0x842110BE2421086318C87E10F8000F801F (n 0x842110BE2210844211F87E10F8000F83E0 (n 0x842110BE2210844210887E10F8000F8BFF (n 0x84211085F213E44210887E10F8000FFC00 (n 0x84211085F213E44210887E10F8000F93E4 (n 0x84211085F213E44210887E10F8000F83E0 (f 0x84211085F213E44210887E10C7F18F8000) z) (f 0x84211085F213E44210887E10F8000FA108)) (n 0x84211085F421086318C87E10F8000F83E0 (f 0x84211085F213E44210887E10F8000FFE10) (f 0x842110BE221084421086319F87E10F8000))) (n 0x842110BE2210844211F843F087E10F8000 (n 0x842110BE2210844210887E10F801FFFE10 (n 0x842110BE2210844210887E10F801FFFC00 (f 0x842110BE2210844210887E10F8000FA11F) z) (f 0x842110BE2210844211F47D0887E10F8000)) (n 0x842110BE2210844211F87E10C6318F8000 (f 0x842110BE2210844211F87E1087FF0F8000) (f 0x842110BE2210844211F87E10C7F18F8000)))) (n 0x842110BE22109F4210887E10C7F18F8000 (n 0x842110BE22109F4210887E1087FF0F8000 (n 0x842110BE22109F421086319F87E10F8000 (n 0x842110BE22109F421086318C87E10F8000 (f 0x842110BE22109F27C844210887E10F8000) z) (f 0x842110BE22109F42108843F087E10F8000)) (n 0x842110BE22109F4210887E10A7E94F8000 (f 0x842110BE22109F4210887E108FE31F8000) (f 0x842110BE22109F4210887E10C6318F8000))) (n 0x842110BE22109F4210887E10F8000FFC00 (n 0x842110BE22109F4210887E10F8000F8BE2 (f 0x842110BE22109F4210887E10F8000F83E0) (f 0x842110BE22109F4210887E10F8000FA108)) (n 0x842110BE2213E44210887E10F8000F801F (f 0x842110BE22109F4210887E10F8000FFE10) (f 0x842110BE2421086318C6319F87E10F8000))))) (n 0x84212109F421085294A87E10F8000F83E0 (n 0x842121084421084211F87E10F8000F8BE2 (n 0x842110BFF210844210887E10F8000F8BE2 (n 0x842110BFF210844210887E1087FF0F8000 (n 0x842110BFF2108442108843F087E10F8000 (f 0x842110BE2421086319F8421087E10F8000) z) (f 0x842110BFF210844210887E10F8000F83E0)) (n 0x842121084213E4421085295F87E10F8000 (f 0x842121084213E4421084211F87E10F8842) (f 0x84212108431BE6421084211F87E10F8000))) (n 0x8421210844210887E10F8842F8BE2F8BFF (n 0x8421210844210887E10F8000F83E0F8BFF (n 0x842121084421085295F87E10F8000F83E0 (f 0x842121084421084211F87E10F8842F8BE2) z) (f 0x8421210844210887E10F8000F8BE2F8BFF)) (n 0x8421210844211F87E10F8000F83E0F8BE2 (f 0x8421210844211F5295F87E10F8000F83E0) (f 0x84212109F213E4421085294A87E10F8000)))) (n 0x843F10842213E44210887E10A53F4F8000 (n 0x8421213E431BE64210887E10F8000F801F (n 0x8421213E4213FF4210887E10F8000F8842 (n 0x8421213E4213FF421085294A87E10F8000 (f 0x84212109F4210887E10F8000F83E0F8BE2) z) (f 0x8421213E431BE6421084211F87E10F8000)) (n 0x8421213E4421085294A87E10F8000F801F (f 0x8421213E4421084211F87E10F8000F8842) (f 0x843F10842213E442108843F087E10F8000))) (n 0x843F10BE2213E4421088421087E10F8000 (n 0x843F10BE22108442108843F087E10F8000 (f 0x843F10842213E44210887E10C6318F8000) (f 0x843F10BE2210844210887E10C6318F8000)) (n 0x843F213E431BE6421088421087E10F8000 (f 0x843F10BE2421086318C8421087E10F8000) (f 0x87E10FC001085F210844210884210F8000))))))

theorem d_7_7_13 : Dead 20 G 7 7 t_7_7_13 := u_7_7 _ (by decide +kernel)

def t_7_7_14 : BinaryTree ℕ := (n 0xFC2110BE2210844210887E10F8000F801F (n 0x87E12109F421088421087E10F8000F8842 (n 0x87E110842421086319F8421087E10F8000 (n 0x87E1108422109F4210887E10C6318F8000 (n 0x87E110842210844211F87E10C6318F8000 (n 0x87E10FC2110852210844210884210F8000 (f 0x87E10FC2110842210844210884210F8010) z) (f 0x87E1108422109F42108843F087E10F8000)) (n 0x87E1108422109F4210887E10F8000FC210 (f 0x87E1108422109F4210887E10F8000F83E0) (f 0x87E110842213E44210887E10F8000F801F))) (n 0x87E11085F213E4421088421087E10F8000 (n 0x87E11085F210844210887E10F8000F83E0 (n 0x87E11085F210844210887E10C6318F8000 (f 0x87E11085F2108442108843F087E10F8000) z) (f 0x87E11085F210844210887E10F8000FC210)) (n 0x87E110BE2210844210887E10F8000F801F (f 0x87E11085F421086318C8421087E10F8000) (f 0x87E110BE22109F421088421087E10F8000)))) (n 0xFC211085F21084213E44210887E10F8000 (n 0xFC21108422109F4210884210F83E0FFC00 (n 0xFC001085F210844210884210F8000F83E0 (n 0x87F10FC3110842210844210884210F8000 (f 0x87F10FC2110842210844210884210F8000) z) (f 0xFC21108422109F213E44210887E10F8000)) (n 0xFC2110842213E4213FF4210887E10F8000 (f 0xFC21108422109F4210887E10F8000F83E0) (f 0xFC211085F10BE2210844210887E10F8000))) (n 0xFC211085F213E44210884210F8000FFC00 (n 0xFC211085F210844210887E10F8000F83E0 (f 0xFC211085F210844210884210F83E0FFC00) (f 0xFC211085F213E427C844210884210F8000)) (n 0xFC2110BE2210842109F4210887E10F8000 (f 0xFC2110BE210BFF210844210887E10F8000) (f 0xFC2110BE221084421084211F87E10F8000))))) (n 0x10842213E4294A5421084211F87E10F8000 (n 0xFC21210844210884210F83E0F8842F885F (n 0xFC21210842109F4210884210F83E0F8842 (n 0xFC2110BE22109F421088421087E10F8000 (n 0xFC2110BE22109F27C844210884210F8000 (f 0xFC2110BE2210844211F47D0884210F8000) z) (f 0xFC2110BE22109F4210884210F8000FFC00)) (n 0xFC21210844210884210F801FF83E0F8842 (f 0xFC21210842109F4210884210F8842F8BE2) (f 0xFC21210844210884210F801FF8842F8BE2))) (n 0x108422109F4210887E108FE31F8000F83E0 (n 0x1084210BE22109F4210887E108FE31F8000 (n 0xFC212109F318C64210884210F8000F83E0 (f 0xFC21210844210884210F8842F885FF8BE2) z) (f 0x108422109F213E44210887E108FE31F8000)) (n 0x10842213E4213FF4210887E108C631F8000 (f 0x10842213E4213FF421084A52987E10F8000) (f 0x10842213E4213FF4210887E108FE31F8000)))) (n 0x10BE210BFF210844210887E108C631F8000 (n 0x1085F10BE2210844210887E108FE31F8000 (n 0x10842213E4421084211F87E108C631F8000 (n 0x10842213E4297E54210887E10F8000F801F (f 0x10842213E4297E5421084211F87E10F8000) z) (f 0x10842213E4421084211F87E108FE31F8000)) (n 0x1085F210844210887E108FE31F8000F83E0 (f 0x1085F21084213E44210887E108FE31F8000) (f 0x1085F213E4297E5421088421087E10F8000))) (n 0x10BE221084421084211F87E108C631F8000 (n 0x10BE2210842109F4210887E108FE31F8000 (f 0x10BE210BFF210844210887E108FE31F8000) (f 0x10BE221084294A5421084211F87E10F8000)) (n 0x10BE2210844210887E108FE31F8000F801F (f 0x10BE221084421084211F87E108FE31F8000) (f 0x10BE22109F421088421087E108FE31F8000))))))

theorem d_7_7_14 : Dead 20 G 7 7 t_7_7_14 := u_7_7 _ (by decide +kernel)

def T_7_7 : List (ℕ × BinaryTree ℕ) := [(0x1F07C00087E121BE44210884210F8000, t_7_7_0), (0x1F0FC0010BE2210844210887E10F8000, t_7_7_1), (0x3E00081F07C0021084421088C210F8000, t_7_7_2), (0x3E007C001085F2108484210CA108F8000, t_7_7_3), (0x3E007C002109F4A53F5294A84210F8000, t_7_7_4), (0x3E007C004A53F5295F6319F84210F8000, t_7_7_5), (0x3E008421421086318C6319F87E10F8842, t_7_7_6), (0x3E0108422109F421088FE31F8000FFE10, t_7_7_7), (0x3E02109F294BF421085294A87E10F8000, t_7_7_8), (0x7C00084212109F4210887E10F8000F8BE2, t_7_7_9), (0x7C00108422109F213E4421088C210F8000, t_7_7_10), (0x7C002109F213E44A5295294A84210F8000, t_7_7_11), (0x84211085F213E44210887E10C6318F8000, t_7_7_12), (0x87E10FC001085F210844210884210F8000, t_7_7_13), (0x10BE22109F421088421087E108FE31F8000, t_7_7_14)]

theorem D_7_7 : ∀ p ∈ T_7_7, Dead 20 G 7 7 p.2 := dcons d_7_7_0 (dcons d_7_7_1 (dcons d_7_7_2 (dcons d_7_7_3 (dcons d_7_7_4 (dcons d_7_7_5 (dcons d_7_7_6 (dcons d_7_7_7 (dcons d_7_7_8 (dcons d_7_7_9 (dcons d_7_7_10 (dcons d_7_7_11 (dcons d_7_7_12 (dcons d_7_7_13 (dcons d_7_7_14 dnil))))))))))))))

def a_7_8 : List (List (ℕ × BinaryTree ℕ)) := [T_6_7]

theorem u_7_8 (t : BinaryTree ℕ) (hc : chunk 20 8 176 1 28 1 PR8 SN8 PX PY a_7_8 t = true) : Dead 20 G 7 8 t :=
  chunk_use (n := 6) (k := 6) hc rfl rfl hSN8 rfl hPR8 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 D_6_7)

def t_7_8_0 : BinaryTree ℕ := (n 0x1F07C00297E531BE64210884210C6318F8000 (n 0x1F003E010842421086318C8FE31F8000FFE10 (n 0x1F003E008421213E44210887E10F8842FFC00 (n 0x1F003E008421210844210887E10FA94AFFE10 (n 0x1F003E008421108426318CC7F18F8000FFE10 (n 0x1F003E007C006B5AD739CE84210C6318F8000 (n 0x1F003E003800421086318C842108C631F8000 (f 0x1F003E003800084216318C84210C6318F8000) z) (n 0x1F003E008421108426318CA7E94C7F18F8000 (f 0x1F003E0084211084221084C7F18FA108FFE10) z)) (n 0x1F003E008421210844210887E10F8BE2FFE10 (n 0x1F003E008421210844210887E10F8BE2FFC42 (f 0x1F003E008421210844210887E10F8BE2FFC00) z) (f 0x1F003E008421210844210887E10F8BE2FFE52))) (n 0x1F003E008421210845294AC7F18F8000FFE10 (n 0x1F003E0084212108442108A7E94C7F18F8842 (n 0x1F003E008421210844210887FF0F8842FFE10 (f 0x1F003E008421210844210887E10FA94AFFE52) z) (n 0x1F003E0084212108442108C7F18F8842FFE52 (f 0x1F003E0084212108442108C7F18F8842FFE10) z)) (n 0x1F003E0084212108487E10C7F18F8842FA108 (n 0x1F003E0084212108487E10C7F18F8000FA94A (f 0x1F003E008421210846318C87E10C7F18F8842) z) (f 0x1F003E0084212108487E10C7F18F8842FA94A)))) (n 0x1F003E00FC21210844210884210F8BE2FFC42 (n 0x1F003E0084216318C739CE87E10C7F18F8000 (n 0x1F003E008421421086318C87E10F8842FFE10 (n 0x1F003E008421421086318C87E10A7E94F8842 (f 0x1F003E008421213E44210887E10F8842FFE10) z) (n 0x1F003E0084216318C739CE87E10C6318F8000 (f 0x1F003E008421421086318C87E10F8842FFE52) z)) (n 0x1F003E0087E1210844210887E10F8842FFE10 (n 0x1F003E0087E1210844210887E10F8842FFC00 (f 0x1F003E0084216318C87E10C7F18F8000F8842) z) (f 0x1F003E00FC21210844210884210F8BE2FFC00))) (n 0x1F003E01084221084421088FFF1F8000FFE10 (n 0x1F003E00FC21213E44210884210F8842FFC00 (n 0x1F003E00FC21210844210887E10F8842F8BE2 (f 0x1F003E00FC21210844210887E10F8000F8BE2) z) (n 0x1F003E01084221084421088FE31F83E0FFE10 (f 0x1F003E00FFE1210844210884210F8842FFC00) z)) (n 0x1F003E010842294A56318C87E10C7F18F8000 (n 0x1F003E010842294A56318C87E10C6318F8000 (f 0x1F003E010842213E4421088FE31F8000FFE10) z) (f 0x1F003E010842421086318C87E10AFEB5F8000))))) (n 0x1F003E0421086318C739CE87E108FE31F8000 (n 0x1F003E0210844210887E108FE31F8000F8BE2 (n 0x1F003E021084294A55294A87E10C6318F8000 (n 0x1F003E0108426318C87E108FE31F8000FA108 (n 0x1F003E0108426318C6B5AD87E10C7F18F8000 (f 0x1F003E0108426318C6B5AD87E10C6318F8000) z) (n 0x1F003E021084294A54210887E10C7F18F8842 (f 0x1F003E010BE221084421088FE31F8000FFE10) z)) (n 0x1F003E021084421085294A8FE31F8000FFE10 (n 0x1F003E021084421085294A87E10AFEB5F8000 (f 0x1F003E021084294A55294A87E10C7F18F8000) z) (f 0x1F003E021084421086318C87E108FE31F8842))) (n 0x1F003E021084421088FE31C7F18F8000F8842 (n 0x1F003E0210844210887E108FE31F8842FA108 (n 0x1F003E0210844210887E108FE31F8842F8BE2 (f 0x1F003E0210844210887E108FE31F8000FA94A) z) (n 0x1F003E0210844210887E108FFF1F8000F8842 (f 0x1F003E0210844210887E108FE31F8842FA94A) z)) (n 0x1F003E0294A5318C64210887E10C7F18F8000 (n 0x1F003E0294A5318C64210887E10C6318F8000 (f 0x1F003E0213E44210887E108FE31F8000F8842) z) (f 0x1F003E0318C6421086318C87E108FE31F8000)))) (n 0x1F07C00087E1210844210887E10F8000F8BE2 (n 0x1F07C0008421213E44210884210F9BE6FFC00 (n 0x1F07C000842110842633EC84210F93E4FA108 (n 0x1F003E0421086B5AD739CE8421087E10F8000 (f 0x1F003E0421086318C87E108FE31F8000F8842) z) (n 0x1F07C0008421213E44210884210F8BE2FFC00 (f 0x1F07C000842110842633ECA53F4C6318F8000) z)) (n 0x1F07C000842127FE44210884210F8000F9BE6 (n 0x1F07C0008421213E44210887E10F8000F9BE6 (f 0x1F07C0008421213E44210887E10F8000F8BE2) z) (f 0x1F07C00087E1210844210884210F8BE2FFC00))) (n 0x1F07C0010842297E54210887E10F8000F93E4 (n 0x1F07C000FC21213E44210884210F8000F9BE6 (n 0x1F07C000FC21213E44210884210F8000F8BE2 (f 0x1F07C00087E1213E44210884210F8842FFC00) z) (n 0x1F07C0010842297E54210884210F93E4FFC00 (f 0x1F07C000FFE1210844210884210F8000F8BE2) z)) (n 0x1F07C00213E4297E54210887E10F8000F8842 (n 0x1F07C00213E4297E54210884210F8842FFC00 (f 0x1F07C00108422FFE54210884210F8000F93E4) z) (f 0x1F07C00213E42FFE54210884210F8000F8842)))))) (n 0x1F0842110BE2421086318C87E10A7E94F8000 (n 0x1F0842110842213E4633EC87E10F8000FA108 (n 0x1F0842110842213E44210887E10F93E4FFE10 (n 0x1F0842110842210844210887FF0F83E0FFE10 (n 0x1F07C00297E5421085294A84210F8000F93E4 (n 0x1F07C00297E531BE64210884210F8000FFC00 (f 0x1F07C00297E531BE64210884210F8000FA108) z) (n 0x1F07FE008421210844210884210F8BE2FFC00 (f 0x1F07C00297E542108633EC84210F8000F8842) z)) (n 0x1F0842110842213E44210887E10F93E4FA108 (n 0x1F0842110842213E44210887E10F83E0FFE10 (f 0x1F0842110842213E44210887E10F83E0FFC00) z) (f 0x1F0842110842213E44210887E10F93E4FFC00))) (n 0x1F0842110842213E442108C7F18F8000FFE10 (n 0x1F0842110842213E442108A7E94C7F18F8000 (n 0x1F0842110842213E44210887FF0F8000FFE10 (f 0x1F0842110842213E44210887E10FA108FFE10) z) (n 0x1F0842110842213E442108A7FF4F8000FFE10 (f 0x1F0842110842213E442108A7FF4C7F18F8000) z)) (n 0x1F0842110842213E4633EC87E10C6318F8000 (n 0x1F0842110842213E46318C87E10C7F18F8000 (f 0x1F0842110842213E46318C87E10C6318F8000) z) (f 0x1F0842110842213E4633EC87E10C7F18F8000)))) (n 0x1F0842110BE2210844210887E10F83E0FFE10 (n 0x1F084211084242108633EC87E10A7FF4F8000 (n 0x1F084211084227FE44210887E10F8000F93E4 (n 0x1F084211084227FE44210884210F93E4FFC00 (f 0x1F0842110842213E487E10C7F18F8000FA108) z) (n 0x1F084211084242108633EC87E10A53F4F8000 (f 0x1F0842110842421086318C87E10F83E0FFE10) z)) (n 0x1F08421108426318C87E10C7F18F8000F83E0 (n 0x1F08421108424210887E10A7FF4F8000F93E4 (f 0x1F084211084242108633EC87E10F8000F93E4) z) (f 0x1F0842110BE2210844210887E10F83E0FFC00))) (n 0x1F0842110BE22108442108C7F18F8000FFE10 (n 0x1F0842110BE2210844210887E10FA108FFE10 (n 0x1F0842110BE2210844210887E10F8BE2FFE10 (f 0x1F0842110BE2210844210887E10F8BE2FFC00) z) (n 0x1F0842110BE22108442108A7E94C7F18F8000 (f 0x1F0842110BE2210844210887FF0F8000FFE10) z)) (n 0x1F0842110BE2213E44210887E10F8000FFC00 (n 0x1F0842110BE22108487E10C7F18F8000FA108 (f 0x1F0842110BE2210846318C87E10C7F18F8000) z) (f 0x1F0842110BE2213E44210887E10F8000FFE10))))) (n 0x1F08421213E442108633EC87E10F8000F8842 (n 0x1F08421210844210887E10F83E0F8BE2FFE10 (n 0x1F0842121084421085294A87E10F83E0FFE10 (n 0x1F0842121084213E45294A87E10C6318F8000 (n 0x1F0842121084213E44210887E10C7F18F8842 (f 0x1F0842110BE2421086318C87E10F8000FFE10) z) (n 0x1F084212108431BE64210887E10C7F18F8000 (f 0x1F0842121084213E45294A87E10C7F18F8000) z)) (n 0x1F08421210844210887E10C7F18F8842F8BE2 (n 0x1F08421210844210887E10C7F18F8000F8BE2 (f 0x1F08421210844210887E1087FF0F8000F8BE2) z) (f 0x1F08421210844210887E10F83E0F8BE2FFC00))) (n 0x1F08421213E431BE64210887E10F8000FA108 (n 0x1F08421213E427FE44210887E10F8000F8842 (n 0x1F08421213E427FE44210884210F8842FFC00 (f 0x1F08421210845294A87E10C7F18F8000F83E0) z) (n 0x1F08421213E431BE64210887E10C7F18F8000 (f 0x1F08421213E431BE64210887E10C6318F8000) z)) (n 0x1F08421213E4421085294A87E10A7E94F8000 (n 0x1F08421213E431BE64210887E10F8000FFE10 (f 0x1F08421213E431BE64210887E10F8000FFC00) z) (f 0x1F08421213E4421085294A87E10F8000F93E4)))) (n 0x1F0FC2110842213E44210884210F93E4FFC00 (n 0x1F087E110842210844210887E10F83E0FFE10 (n 0x1F08421213E44210887E10C7F18F8000F8842 (n 0x1F08421213E44210887E10A7FF4F8000F8842 (f 0x1F08421213E44210887E1087FF0F8000F8842) z) (n 0x1F087E110842210844210887E10F83E0FFC00 (f 0x1F0842127FE431BE64210884210F8000FFC00) z)) (n 0x1F087E110BE2210844210887E10F8000FFE10 (n 0x1F087E110BE2210844210887E10F8000FFC00 (f 0x1F087E110842213E44210887E10F8000FFE10) z) (f 0x1F0FC2110842213E44210884210F83E0FFC00))) (n 0x1F0FC2110BE2210844210887E10F8000F8BE2 (n 0x1F0FC2110BE2210844210884210F8BE2FFC00 (n 0x1F0FC2110BE2210844210884210F83E0FFC00 (f 0x1F0FC2110842213E44210887E10F8000F93E4) z) (f 0x1F0FC2110BE2210844210887E10F8000F83E0)) (n 0x1F0FC21210844210887E10F8000F83E0F8BE2 (n 0x1F0FC21210844210884210F83E0F8BE2FFC00 (f 0x1F0FC2110BE2213E44210884210F8000FFC00) z) (f 0x1F0FC21213E431BE64210884210F8000FFC00)))))))

theorem d_7_8_0 : Dead 20 G 7 8 t_7_8_0 := u_7_8 _ (by decide +kernel)

def t_7_8_1 : BinaryTree ℕ := (n 0x3E008421108422109F42108C7F18F8000FFE10 (n 0x3E007C0010842294A56319F84210C631FF8000 (n 0x1F10BE221084421086318C87E108FE31F8000 (n 0x1F10842213E4297E54210887E10F8000FFE10 (n 0x1F10842213E4294A54210887E10C7F18F8000 (n 0x1F10842210844210887E108FE31F83E0FA108 (n 0x1F0FFE110BE2210844210884210F8000FFC00 (f 0x1F0FFE110842210844210884210F83E0FFC00) z) (n 0x1F1084221084421088FE31C7F18F8000F83E0 (f 0x1F10842210844210887E108FFF1F8000F83E0) z)) (n 0x1F10842213E4297E54210887E10F8000FA108 (n 0x1F10842213E4297E54210887E10C7F18F8000 (f 0x1F10842213E4297E54210887E10C6318F8000) z) (f 0x1F10842213E4297E54210887E10F8000FFC00))) (n 0x1F10842213E44210887E108FE31F8000F83E0 (n 0x1F10842213E4421086318C87E108FE31F8000 (n 0x1F10842213E4421084A52987E10A7FF4F8000 (f 0x1F10842213E42FFE54210884210F8000FFC00) z) (n 0x1F10842213E442108633EC87E108FE31F8000 (f 0x1F10842213E442108633EC87E108C631F8000) z)) (n 0x1F10842421086318C87E108FE31F8000F83E0 (n 0x1F10842213E44210887E108FE31F8000FA108 (f 0x1F10842213E44210887E108FE31F8000F93E4) z) (f 0x1F10BE221084294A54210887E10C7F18F8000)))) (n 0x3E0003FF0FC21210844210884210F8842FFC00 (n 0x1F210844210887E108FE31F8000F83E0F8BE2 (n 0x1F10BE2210844210887E108FE31F8000FA108 (n 0x1F10BE2210844210887E108FE31F8000F8BE2 (f 0x1F10BE2210844210887E108FE31F8000F83E0) z) (n 0x1F21084421085294A87E108FE31F8000F83E0 (f 0x1F21084213E4421085294A87E108FE31F8000) z)) (n 0x3E0003FF08421210844210887E10F8842FFE10 (n 0x3E0003FF08421210844210887E10F8842FFC42 (f 0x3E0003FF08421210844210887E10F8842FFC00) z) (f 0x3E0003FF08421210844210887E10F8842FFE52))) (n 0x3E007C00084211085F6318CA5294C6318F8000 (n 0x3E0003FF1084221084421088FE31F8000FFE10 (n 0x3E0003FF0FC21210844210887E10F8000F8842 (f 0x3E0003FF0FC21210844210884210F8842FFC42) z) (n 0x3E007C0008421108426319FA5294C6318F8000 (f 0x3E0003FF210844210887E108FE31F8000F8842) z)) (n 0x3E007C00084216319F739DF84210C631FF8000 (n 0x3E007C00084216319F739DF84210C6318F8000 (f 0x3E007C00084216318C739DF84210C6318F8000) z) (f 0x3E007C0010842294A56319F84210C6318F8000))))) (n 0x3E007C00318DF421086319F842108C631F8000 (n 0x3E007C0021084421085295F84210AD6B5F8000 (n 0x3E007C001085F294A56318C84210C6318F8000 (n 0x3E007C00108426319F6B5AD84210C6318F8000 (n 0x3E007C0010842421086319F84210AD6B5F8000 (f 0x3E007C0010842294BF6319F84210C6318F8000) z) (n 0x3E007C00108426319F6B5BF84210C631FF8000 (f 0x3E007C00108426319F6B5BF84210C6318F8000) z)) (n 0x3E007C0021084294A55295F84210C6318F8000 (n 0x3E007C001085F6318C6B5AD84210C6318F8000 (f 0x3E007C001085F421086318C84210AD6B5F8000) z) (f 0x3E007C0021084294A55295F84210C631FF8000))) (n 0x3E007C00294A5318DF4210884210C6318F8000 (n 0x3E007C002109F421085294A84210AD6B5F8000 (n 0x3E007C002109F294BF5294A84210C6318F8000 (f 0x3E007C002109F294A55294A84210C6318F8000) z) (n 0x3E007C00294A5318C64211F84210C631FF8000 (f 0x3E007C00294A5318C64211F84210C6318F8000) z)) (n 0x3E007C00318DF421084A52984210A5294F8000 (n 0x3E007C00318C6421084211F84210AD6B5F8000 (f 0x3E007C00294BF318DF4210884210C6318F8000) z) (f 0x3E007C00318DF421086318C842108C631F8000)))) (n 0x3E00842110842210844211FC7F1FF8000FFE10 (n 0x3E00842110842210844211F87E10FA108FFE10 (n 0x3E00842110842210844210887E10FA11FFFE10 (n 0x3E007C00421086319F739DF842108C631F8000 (f 0x3E007C00421086318C739DF842108C631F8000) z) (n 0x3E00842110842210844211F87E10F83E0FFE10 (f 0x3E008421108422108442108C7F18F801FFFE10) z)) (n 0x3E00842110842210844211FA7E94C7F18F8000 (n 0x3E00842110842210844211F87FF0F8000FFE10 (f 0x3E00842110842210844211F87E10FA11FFFE10) z) (f 0x3E00842110842210844211FC7F18F8000FFE10))) (n 0x3E008421108422108487E10C7F1FF8000FA11F (n 0x3E00842110842210846319F87E10C7F18F8000 (n 0x3E00842110842210846319F87E10C631FF8000 (f 0x3E00842110842210846319F87E10C6318F8000) z) (n 0x3E008421108422108487E10C7F18F8000FA11F (f 0x3E00842110842210846319F87E10C7F1FF8000) z)) (n 0x3E008421108422109F4210887FF0F8000FFE10 (n 0x3E008421108422109F4210887E10FA108FFE10 (f 0x3E008421108422109F4210887E10F83E0FFE10) z) (f 0x3E008421108422109F42108A7E94C7F18F8000)))))) (n 0x3E00842121084318DF4210887E10C7F18F8000 (n 0x3E0084211085F2108442108C7F18F8000FFE10 (n 0x3E00842110842421086319F87E10A7E94F8000 (n 0x3E00842110842213E44210887E10F801FFFC00 (n 0x3E008421108422109F6319F87E10C6318F8000 (n 0x3E008421108422109F6318C87E10C7F18F8000 (f 0x3E008421108422109F6318C87E10C6318F8000) z) (n 0x3E008421108422109F87E10C7F18F8000FA108 (f 0x3E008421108422109F6319F87E10C7F18F8000) z)) (n 0x3E00842110842213FF4210887E10F8000FFE10 (n 0x3E00842110842213E44211F87E10F8000FFE10 (f 0x3E00842110842213E44210887E10F801FFFE10) z) (f 0x3E00842110842421086318C87E10F801FFFE10))) (n 0x3E0084211085F210844210887E10F83E0FFC00 (n 0x3E008421108426318C6319F87E10C6318F8000 (n 0x3E008421108424211F6319F87E10F8000FFE10 (f 0x3E00842110842421086319F87E10F8000FFE10) z) (n 0x3E008421108426318C87E10C7F18F8000F801F (f 0x3E008421108426318C6319F87E10C7F18F8000) z)) (n 0x3E0084211085F210844210887FF0F8000FFE10 (n 0x3E0084211085F210844210887E10FA108FFE10 (f 0x3E0084211085F210844210887E10F83E0FFE10) z) (f 0x3E0084211085F2108442108A7E94C7F18F8000)))) (n 0x3E00842110BE22109F4210887E10F8000FFE10 (n 0x3E0084211085F421086318C87E10A7E94F8000 (n 0x3E0084211085F2108487E10C7F18F8000FA108 (n 0x3E0084211085F210846318C87E10C7F18F8000 (f 0x3E0084211085F210846318C87E10C6318F8000) z) (n 0x3E0084211085F213E44210887E10F8000FFE10 (f 0x3E0084211085F213E44210887E10F8000FFC00) z)) (n 0x3E00842110BE2210844210887E10F801FFFE10 (n 0x3E00842110BE2210844210887E10F801FFFC00 (f 0x3E0084211085F421086318C87E10F8000FFE10) z) (f 0x3E00842110BE2210844211F87E10F8000FFE10))) (n 0x3E00842121084318C64211F87E10C6318F8000 (n 0x3E008421210842109F4210887E10C7F18F8842 (n 0x3E00842110BFF210844210887E10F8000FFE10 (f 0x3E00842110BFF210844210887E10F8000FFC00) z) (n 0x3E008421210842109F5294A87E10C7F18F8000 (f 0x3E008421210842109F5294A87E10C6318F8000) z)) (n 0x3E00842121084318C64211F87E10C7F1FF8000 (n 0x3E00842121084318C64211F87E10C7F18F8000 (f 0x3E00842121084318C64211F87E10C631FF8000) z) (f 0x3E00842121084318DF4210887E10C6318F8000))))) (n 0x3E008421318C64211F6319F8421087E10F8000 (n 0x3E008421210844211F87E1087FF0F8000F8842 (n 0x3E00842121084421085295F87E10F8000FFE10 (n 0x3E00842121084421084211F87E10F8842FFE52 (n 0x3E00842121084421084211F87E10F8842FFE10 (f 0x3E00842121084421084211F87E10A7E94F8842) z) (n 0x3E00842121084421085295F87E10A7E94F8000 (f 0x3E00842121084421085294A87E10F801FFFE10) z)) (n 0x3E008421210844210887E10C7F18F8842F885F (n 0x3E008421210844210887E10C7F18F8000F885F (f 0x3E008421210844210887E1087FF0F8000F885F) z) (f 0x3E008421210844211F5295F87E10F8000FFE10))) (n 0x3E0084212109F421085294A87E10A7E94F8000 (n 0x3E008421210845294A87E10C7F18F8000F801F (n 0x3E008421210844211F87E10C7F1FF8000F8842 (f 0x3E008421210844211F87E10C7F18F8000F8842) z) (n 0x3E0084212109F318DF4210887E10C7F18F8000 (f 0x3E0084212109F318DF4210887E10C6318F8000) z)) (n 0x3E0084212109F4210887E10C7F18F8000F8842 (n 0x3E0084212109F4210887E1087FF0F8000F8842 (f 0x3E0084212109F421085294A87E10F8000FFE10) z) (f 0x3E008421318C6421084211F87E10A7E94F8000)))) (n 0x3E00FC211085F210844210884210F83E0FFC00 (n 0x3E0087E110842210844210887E10F801FFFC00 (n 0x3E008421421086318C739DF8421087E10F8000 (n 0x3E008421318DF421086319F8421087E10F8000 (f 0x3E008421318DF421086318C8421087E10F8000) z) (n 0x3E0084214211F6319F739DF8421087E10F8000 (f 0x3E008421421086319F739DF8421087E10F8000) z)) (n 0x3E0087E11085F210844210887E10F8000FFC00 (n 0x3E0087E1108422109F4210887E10F8000FFE10 (f 0x3E0087E110842210844210887E10F801FFFE10) z) (f 0x3E0087E11085F210844210887E10F8000FFE10))) (n 0x3E00FFE11085F210844210884210F8000FFC00 (n 0x3E00FC2110BE2210844210887E10F8000F801F (n 0x3E00FC211085F213E44210884210F8000FFC00 (f 0x3E00FC211085F210844210887E10F8000F83E0) z) (f 0x3E00FC2110BFF210844210884210F8000FFC00)) (n 0x3E01084221084294A54211F87E10C7F18F8000 (n 0x3E01084221084294A54211F87E10C631FF8000 (f 0x3E01084221084294A54211F87E10C6318F8000) z) (f 0x3E01084221084294A54211F87E10C7F1FF8000)))))))

theorem d_7_8_1 : Dead 20 G 7 8 t_7_8_1 := u_7_8 _ (by decide +kernel)

def t_7_8_2 : BinaryTree ℕ := (n 0x7C00087E110842213E44210884210F801FFFC00 (n 0x3FF07C0008421210844210887E10F8842F8BE2 (n 0x3E010842421086319F6B5BF8421087E10F8000 (n 0x3E0108422109F421086318C87E108FE31F8000 (n 0x3E010842210844211F87E108FE31F8000FA108 (n 0x3E01084221084421086319F87E108FE31F8000 (n 0x3E01084221084421084211F8FE31F8000FFE10 (f 0x3E01084221084421084211F87E10AFEB5F8000) z) (n 0x3E010842210844210887E108FFF1F8000F801F (f 0x3E010842210844210887E108FE31F8000FA11F) z)) (n 0x3E0108422109F294BF4210887E10C6318F8000 (n 0x3E0108422109F294A54210887E10C7F18F8000 (f 0x3E0108422109F294A54210887E10C6318F8000) z) (f 0x3E0108422109F294BF4210887E10C7F18F8000))) (n 0x3E010842294A54211F6319F8421087E10F8000 (n 0x3E0108422109F4210887E108FE31F8000FA108 (n 0x3E0108422109F4210887E108FE31F8000F83E0 (f 0x3E0108422109F421086319F87E108FE31F8000) z) (n 0x3E010842294A5421086319F8421087E10F8000 (f 0x3E010842213E44210887E108FE31F8000F801F) z)) (n 0x3E010842421086318C87E108FE31F8000F801F (n 0x3E010842421086318C6319F87E108FE31F8000 (f 0x3E010842294BF421086319F8421087E10F8000) z) (f 0x3E010842421086319F6B5AD8421087E10F8000)))) (n 0x3E021084294A5421085295F8421087E10F8000 (n 0x3E01085F210844210887E108FE31F8000FA108 (n 0x3E01085F21084294A54210887E10C7F18F8000 (n 0x3E01085F21084294A54210887E10C6318F8000 (f 0x3E0108424211F6319F6B5BF8421087E10F8000) z) (n 0x3E01085F210844210887E108FE31F8000F83E0 (f 0x3E01085F21084421086318C87E108FE31F8000) z)) (n 0x3E010BE2210844210887E108FE31F8000F801F (n 0x3E01085F421086318C6B5AD8421087E10F8000 (f 0x3E01085F294A5421086318C8421087E10F8000) z) (f 0x3E0210842109F421085294A87E108FE31F8000))) (n 0x3E021084421085294A87E108FE31F8000F801F (n 0x3E021084318C64211F4A53F8421087E10F8000 (n 0x3E021084318C6421084211F87E108FE31F8000 (f 0x3E021084294A54211F5295F8421087E10F8000) z) (n 0x3E021084421084211F87E108FE31F8000F8842 (f 0x3E021084318DF421084A5298421087E10F8000) z)) (n 0x3E02109F318DF421084A5298421087E10F8000 (n 0x3E02109F294BF421085294A8421087E10F8000 (f 0x3E02109F294A5421085294A8421087E10F8000) z) (f 0x3E0294A5318C6421084211F8421087E10F8000))))) (n 0x7C00084211085F42108633EC84210F8000F93E4 (n 0x7C00084211085F213E44210884210F83E0FFC00 (n 0x7C000842110842213E44211FA53F4C6318F8000 (n 0x3FF0FC210FFE1210844210884210F8000F8842 (n 0x3FF08421210844210887E1087FF0F8000F8842 (f 0x3FF07C000FC21210844210884210F8842F8BE2) z) (n 0x3FF10842210844210887E108FE31F8000F83E0 (f 0x3FF0FC2110842210844210887E10F8000F83E0) z)) (n 0x7C000842110842213FF42108A53F4C6318F8000 (n 0x7C000842110842213E4633FF84210C6318F8000 (f 0x7C000842110842213E46319F84210C6318F8000) z) (f 0x7C00084211084242108633FF84210A53F4F8000))) (n 0x7C00084211085F213E46318C84210C6318F8000 (n 0x7C00084211085F213E44210887E10F8000F83E0 (n 0x7C00084211085F213E44210884210F93E4FFC00 (f 0x7C00084211085F213E44210884210F93E4FA108) z) (n 0x7C00084211085F213E442108A53F4C6318F8000 (f 0x7C00084211085F213E44210887E10F8000F93E4) z)) (n 0x7C00084211085F27FE44210884210F8000F93E4 (n 0x7C00084211085F213E4633EC84210F8000FA108 (f 0x7C00084211085F213E4633EC84210C6318F8000) z) (f 0x7C00084211085F42108633EC84210A53F4F8000)))) (n 0x7C00084212109F213E45294A84210C6318F8000 (n 0x7C0008421210844210884210F8BE2F8BFFFFC00 (n 0x7C000842110BFF210844210887E10F8000F83E0 (n 0x7C000842110BE2213E44210887E10F8000F801F (f 0x7C000842110BE2213E44210884210F801FFFC00) z) (n 0x7C0008421210844210884210F83E0F8BFFFFC00 (f 0x7C000842110BFF210844210887E10F8000F8BE2) z)) (n 0x7C0008421210844210887E10F8000F8BE2F8BFF (n 0x7C0008421210844210887E10F8000F83E0F8BFF (f 0x7C0008421210844210884210F8BE2F8BFFFFC42) z) (f 0x7C0008421210844210887E10F8842F8BE2F8BFF))) (n 0x7C0008421213E4421085295F84210F8000F93E4 (n 0x7C0008421213E431BE64211F84210C6318F8000 (n 0x7C0008421213E4213FF4210887E10F8000F8842 (f 0x7C0008421213E4213FF4210884210F8842FFC00) z) (n 0x7C0008421213E4421084211F84210F8000F9BE6 (f 0x7C0008421213E431BFF4210884210F8000FA108) z)) (n 0x7C0008421213FF27FE44210884210F8000F8842 (n 0x7C0008421213E442108633FF84210F8000F8842 (f 0x7C0008421213E442108633EC84210F8000F885F) z) (f 0x7C000842131BE6421084211F84210A53F4F8000)))))) (n 0x8421108422109F213E44210887E10C7F18F8000 (n 0x7C0010842213E442108633FF842108C631F8000 (n 0x7C000FC2110BFF210844210884210F8000F83E0 (n 0x7C00087FF0FFE1210844210884210F8000F8842 (n 0x7C00087E11085F213E44210884210F8000FFC00 (n 0x7C00087E11085F210844210887E10F8000F83E0 (f 0x7C00087E11085F210844210884210F83E0FFC00) z) (n 0x7C00087E110BE2210844210887E10F8000F801F (f 0x7C00087E110BE2210844210884210F801FFFC00) z)) (n 0x7C000FC211085F213E44210884210F8000F93E4 (n 0x7C000FC211085F213E44210884210F8000F83E0 (f 0x7C000FC2110842210844210880210F8000F83E0) z) (f 0x7C000FC2110BE2213E44210884210F8000F801F))) (n 0x7C000FFE11085F210844210884210F8000F83E0 (n 0x7C000FC21210844210884210F8000F8BE2F8BFF (n 0x7C000FC21210844210884210F8000F83E0F8BFF (f 0x7C000FC2110BFF210844210884210F8000F8BE2) z) (n 0x7C000FC21213E4213FF4210884210F8000F8842 (f 0x7C000FC21210844210884210F8842F8BE2F8BFF) z)) (n 0x7C0010842213E4421084211F84210AD7F5F8000 (n 0x7C0010842213E4297E54211F84210C6318F8000 (f 0x7C000FFE110BE2210844210884210F8000F801F) z) (f 0x7C0010842213E4421086319F842108C631F8000)))) (n 0x7C00213E431BE6421084211F842108C631F8000 (n 0x7C001085F213E4421086318C842108C631F8000 (n 0x7C001085F213E4297E54210884210C6318F8000 (n 0x7C0010842297E5421084211F84210F8000F93E4 (f 0x7C0010842213FF297E54210884210F8000FA108) z) (n 0x7C001085F213E4297E54210884210F8000FFC00 (f 0x7C001085F213E4297E54210884210F8000FA108) z)) (n 0x7C00213E4297E5421084211F84210F8000F8842 (n 0x7C002109F213E4421085294A842108C631F8000 (f 0x7C001085F213E442108633EC842108C631F8000) z) (f 0x7C00213E4297E5421085294A84210F8000F801F))) (n 0x842110842210844210887E10F83E0F83FFFFE10 (n 0x84211084221084213E44211F87E10C7F18F8000 (n 0x84211084221084213E44211F87E10C6318F8000 (f 0x7FE0084211085F210844210884210F83E0FFC00) z) (n 0x842110842210844210887E10F83E0F83FFFFC00 (f 0x84211084221084421084211F87E10F83E0FFE10) z)) (n 0x842110842210844211F87E10C7F1FF8000F83E0 (n 0x842110842210844211F87E10C7F18F8000F83E0 (f 0x842110842210844211F87E1087FF0F8000F83E0) z) (f 0x8421108422109F213E44210887E10C6318F8000))))) (n 0x84211085F213E4421086318C8421087E10F8000 (n 0x842110842213E4421084211F87E10F8000F93E4 (n 0x842110842213E4213FF4210887E10F8000FFC00 (n 0x842110842213E4213FF4210887E10C6318F8000 (n 0x8421108422109F4210887E10C7F18F8000F83E0 (f 0x8421108422109F4210887E1087FF0F8000F83E0) z) (n 0x842110842213E4213FF4210887E10F8000FA108 (f 0x842110842213E4213FF4210887E10C7F18F8000) z)) (n 0x842110842213E4421084211F87E10A7E94F8000 (n 0x842110842213E4421084211F87E10A53F4F8000 (f 0x842110842213E4213FF4210887E10F8000FFE10) z) (f 0x842110842213E4421084211F87E10A7FF4F8000))) (n 0x84211085F21084213E44210887E10C6318F8000 (n 0x842110842213E442108633EC87E10F8000F801F (n 0x842110842213E4421086319F8421087E10F8000 (f 0x842110842213E4421084211F87E10F8000FFE10) z) (n 0x842110842213E44210887E1087FF0F8000F801F (f 0x842110842213E442108633FF8421087E10F8000) z)) (n 0x84211085F210844210887E10C7F18F8000F83E0 (n 0x84211085F210844210887E1087FF0F8000F83E0 (f 0x84211085F21084213E44210887E10C7F18F8000) z) (f 0x84211085F213E427FE44210884210F8000FFC00)))) (n 0xFC2110842210844210884210F83E0F83FFFFC00 (n 0x842110BE221084421084211F87E10F8000FFE10 (n 0x842110BE210BFF210844210887E10F8000FFE10 (n 0x842110BE210BFF210844210887E10F8000FFC00 (f 0x84211085F213E442108633EC8421087E10F8000) z) (n 0x842110BE221084421084211F87E10A7E94F8000 (f 0x842110BE2210842109F4210887E10C7F18F8000) z)) (n 0x84212109F213E4421085294A8421087E10F8000 (n 0x842110BE2210844210887E10C7F18F8000F801F (f 0x842110BE2210844210887E1087FF0F8000F801F) z) (f 0x8421213E431BE6421084211F8421087E10F8000))) (n 0x1084221084421084211F87E108FE31F8000F83E0 (n 0xFC2110BE210BFF210844210884210F8000FFC00 (n 0xFC2110842213E4213FF4210884210F8000FFC00 (f 0xFC2110842210844210887E10F8000F83E0F83FF) z) (f 0x1084221084213E4421084211F87E108FE31F8000)) (n 0x10842213E4297E5421084211F8421087E10F8000 (n 0x108422109F213E4421084A5298421087E10F8000 (f 0x10842210844210887E108FE31F8000F83E0F83FF) z) (f 0x1085F21084213E4421084A5298421087E10F8000)))))))

theorem d_7_8_2 : Dead 20 G 7 8 t_7_8_2 := u_7_8 _ (by decide +kernel)

def T_7_8 : List (ℕ × BinaryTree ℕ) := [(0x1F0FC21213E431BE64210884210F8000FFC00, t_7_8_0), (0x3E01084221084294A54211F87E10C7F1FF8000, t_7_8_1), (0x1085F21084213E4421084A5298421087E10F8000, t_7_8_2)]

theorem D_7_8 : ∀ p ∈ T_7_8, Dead 20 G 7 8 p.2 := dcons d_7_8_0 (dcons d_7_8_1 (dcons d_7_8_2 dnil))

def a_8_6 : List (List (ℕ × BinaryTree ℕ)) := [[], T_7_6, T_7_6, T_7_7]

theorem u_8_6 (t : BinaryTree ℕ) (hc : chunk 20 6 120 4 15 4 PR6 SN6 PX PY a_8_6 t = true) : Dead 20 G 8 6 t :=
  chunk_use (n := 4) (k := 7) hc rfl rfl hSN6 rfl hPR6 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 dnil D_7_6 D_7_7)

def t_8_6_0 : BinaryTree ℕ := (n 0x842110BE22109F4210887E10F8000 (f 0x84211085F213E44210887E10F8000) z)

theorem d_8_6_0 : Dead 20 G 8 6 t_8_6_0 := u_8_6 _ (by decide +kernel)

def T_8_6 : List (ℕ × BinaryTree ℕ) := [(0x842110BE22109F4210887E10F8000, t_8_6_0)]

theorem D_8_6 : ∀ p ∈ T_8_6, Dead 20 G 8 6 p.2 := dcons d_8_6_0 dnil

def a_8_7 : List (List (ℕ × BinaryTree ℕ)) := [T_7_6, T_7_7, T_7_7, T_7_8]

theorem u_8_7 (t : BinaryTree ℕ) (hc : chunk 20 7 140 3 21 4 PR7 SN7 PX PY a_8_7 t = true) : Dead 20 G 8 7 t :=
  chunk_use (n := 5) (k := 7) hc rfl rfl hSN7 rfl hPR7 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_7_6 D_7_7 D_7_8)

def t_8_7_0 : BinaryTree ℕ := (n 0x1F003E021084294A54210887E10F8842 (n 0x1F003E008421421086318C87E10F8842 (n 0x1F003E007C00290844210884210F8842 (n 0x100842110BE2210844210887E10F8000 (n 0x10003E00FC21210844210884210F8842 (f 0x10003E008421210844210887E10F8842) (f 0x100842110842213E44210887E10F8000)) (n 0x1F003E007C00210844A10884210F8842 (f 0x1F003E007C0021084421088C210F8842) z)) (n 0x1F003E008421210844210887E10F8800 (n 0x1F003E008000210844210887E10F8842 (f 0x1F003E007C004A5296318C84210F8842) z) (n 0x1F003E008421218844210887E10F8000 (f 0x1F003E008421210844290887E10F8000) z))) (n 0x1F003E00FC21421086318C84210F8842 (n 0x1F003E00FC21210844210887E10F8842 (n 0x1F003E00FC00210844210884210F8842 (f 0x1F003E0084215294A6318C87E10F8000) (f 0x1F003E00FC21210844210884210F8800)) (n 0x1F003E00FC21218844210884210F8000 (f 0x1F003E00FC21210844290884210F8000) z)) (n 0x1F003E010842210844A10887E10F8000 (n 0x1F003E01084221084421088FE10F8000 (f 0x1F003E00FC215294A6318C84210F8000) z) (n 0x1F003E0108424A5296318C87E10F8000 (f 0x1F003E010842290844210887E10F8000) z)))) (n 0x1F07C00087E1210844290884210F8000 (n 0x1F0080008421213E44210887E10F8000 (n 0x1F003E0210844210887E108FE31F8842 (n 0x1F003E02108442108842108FE31F8842 (f 0x1F003E021084421084A52987E10F8842) (f 0x1F003E0210844210887E108C631F8842)) (n 0x1F003E0294A5318C64210887E10F8000 (f 0x1F003E0210844A5295294A87E10F8000) z)) (n 0x1F07C0008421213E44290884210F8000 (n 0x1F07C0008421213E44210884210F8800 (f 0x1F00BE008421210844210887E10F8000) z) (n 0x1F07C00087E1210844210884210F8800 (f 0x1F07C000842121BE44210884210F8000) z))) (n 0x1F07C0010BE221084421088C210F8000 (n 0x1F07C0010842213E4421088C210F8000 (n 0x1F07C00087E15294A6318C84210F8000 (f 0x1F07C00087E1218844210884210F8000) z) (n 0x1F07C0010842293E44210884210F8000 (f 0x1F07C0010842213E44A10884210F8000) z)) (n 0x1F07C0010BE24A5296318C84210F8000 (n 0x1F07C0010BE2290844210884210F8000 (f 0x1F07C0010BE2210844A10884210F8000) z) (n 0x1F07C00213E44A5295294A84210F8000 (f 0x1F07C00213E4294A54210884210F8842) z)))))

theorem d_8_7_0 : Dead 20 G 8 7 t_8_7_0 := u_8_7 _ (by decide +kernel)

def t_8_7_1 : BinaryTree ℕ := (n 0x1F0FC0010842213E44210884210F8000 (n 0x1F084212108431BE64210887E10F8000 (n 0x1F084211085F213E44210887E10F8000 (n 0x1F0800010842213E44210887E10F8000 (n 0x1F07C00297E5318C64210884210F8000 (f 0x1F07C00294A531BE64210884210F8000) (f 0x1F07C00297E531BE64210884210F8000)) (n 0x1F083E010842210844210887E10F8000 (f 0x1F0800010BE2210844210887E10F8000) z)) (n 0x1F0842110BE2213E44210887E10F8000 (n 0x1F0842110BE22109F4210887E10F8000 (f 0x1F0842110BE2210844210887E10F8842) z) (n 0x1F0842121084213E44210887E10F8842 (f 0x1F0842110BE2421086318C87E10F8000) z))) (n 0x1F08421213E44210887E10F8000F8842 (n 0x1F08421213E4318C64210887E10F8000 (n 0x1F08421210844210887E10F83E0F8842 (f 0x1F08421210844210887E10F8000F8BE2) (f 0x1F08421210844210887E10F8842F8BE2)) (n 0x1F08421213E4421085294A87E10F8000 (f 0x1F08421213E431BE64210887E10F8000) z)) (n 0x1F087E10FC21210844210884210F8842 (n 0x1F0843F10BE2210844210887E10F8000 (f 0x1F0843F10842213E44210887E10F8000) z) (n 0x1F087E110BE2210844210887E10F8000 (f 0x1F087E110842213E44210887E10F8000) z)))) (n 0x1F10842213E44210887E108FE31F8000 (n 0x1F0FC21210844210884210F8842F8BE2 (n 0x1F0FC2110BE2210844210887E10F8000 (n 0x1F0FC2110842213E44210887E10F8000 (f 0x1F0FC0010BE2210844210884210F8000) (f 0x1F0FC2110BE2210844210884210F8842)) (n 0x1F0FC21210844210884210F83E0F8842 (f 0x1F0FC2121084213E44210884210F8842) z)) (n 0x1F10842213E4297E54210887E10F8000 (n 0x1F10842213E4294A54210887E10F8000 (f 0x1F0FC21213E4318C64210884210F8000) z) (n 0x1F10842213E44210887E108C631F8000 (f 0x1F10842213E4421084A52987E10F8000) z))) (n 0x3E0003FF0FC21210844210884210F8842 (n 0x1F10BE2210844210887E108C631F8000 (n 0x1F10BE221084421084A52987E10F8000 (f 0x1F10BE221084294A54210887E10F8000) z) (n 0x3E0003FF08421210844210887E10F8842 (f 0x1F10BE2210844210887E108FE31F8000) z)) (n 0x3E00081008421210844210887E10F8000 (n 0x3E000800084212109F4210887E10F8000 (f 0x3E00080008421210844211F87E10F8000) z) (n 0x3E007C0008421210844210884210F8852 (f 0x3E00081F08421210844210887E10F8000) z)))))

theorem d_8_7_1 : Dead 20 G 8 7 t_8_7_1 := u_8_7 _ (by decide +kernel)

def t_8_7_2 : BinaryTree ℕ := (n 0x3E007C00108424A53F6319F84210F8000 (n 0x3E007C0008431210844210884210F8842 (n 0x3E007C0008421218844211F84210F8000 (n 0x3E007C0008421210944210884210F8842 (n 0x3E007C0008421210844211F84210F8800 (f 0x3E007C0008421210844211884210F8842) (f 0x3E007C0008421210844291F84210F8000)) (n 0x3E007C00084212109F4290884210F8000 (f 0x3E007C00084212109F4210884210F8800) z)) (n 0x3E007C00084215294A6319F84210F8000 (n 0x3E007C00084214211F6318C84210F8842 (f 0x3E007C00084212189F4210884210F8000) z) (n 0x3E007C00084215295F6319F84210F8000 (f 0x3E007C00084215295F6318C84210F8000) z))) (n 0x3E007C00108422109F421088C210F8000 (n 0x3E007C000843F5294A6318C84210F8000 (n 0x3E007C000843F210844290884210F8000 (f 0x3E007C000843F210844210884210F8800) (f 0x3E007C000843F218844210884210F8000)) (n 0x3E007C0010842210844A11F84210F8000 (f 0x3E007C0010842210844211F8C210F8000) z)) (n 0x3E007C00108422909F4210884210F8000 (n 0x3E007C0010842290844211F84210F8000 (f 0x3E007C00108422109F4A10884210F8000) z) (n 0x3E007C00108424A53F6318C84210F8000 (f 0x3E007C00108424A5296319F84210F8000) z)))) (n 0x3E007C00294BF318C64210884210F8000 (n 0x3E007C00210844A53F5294A84210F8000 (n 0x3E007C001085F4A5296318C84210F8000 (n 0x3E007C001085F210844A10884210F8000 (f 0x3E007C001085F21084421088C210F8000) (f 0x3E007C001085F290844210884210F8000)) (n 0x3E007C00210844A5295295F84210F8000 (f 0x3E007C00210844211F4A52984210F8842) z)) (n 0x3E007C002109F4A5295294A84210F8000 (n 0x3E007C002109F294A54210884210F8842 (f 0x3E007C00210844A53F5295F84210F8000) z) (n 0x3E007C00294A5318DF4210884210F8000 (f 0x3E007C00294A5318C64211F84210F8000) z))) (n 0x3E00842110842210844210887E10F8010 (n 0x3E008000108422109F4210887E10F8000 (n 0x3E00800010842210844211F87E10F8000 (f 0x3E007C00294BF318DF4210884210F8000) z) (n 0x3E00801F10842210844210887E10F8000 (f 0x3E0080001085F210844210887E10F8000) z)) (n 0x3E008421108422109F4211F87E10F8000 (n 0x3E00842110842210944210887E10F8000 (f 0x3E00842110842210844211887E10F8000) z) (n 0x3E00842110842213FF4210887E10F8000 (f 0x3E00842110842213E44211F87E10F8000) z)))))

theorem d_8_7_2 : Dead 20 G 8 7 t_8_7_2 := u_8_7 _ (by decide +kernel)

def t_8_7_3 : BinaryTree ℕ := (n 0x3E0084212109F421085294A87E10F8000 (n 0x3E008421210842109F4210887E10F8842 (n 0x3E0084211085F2109F4210887E10F8000 (n 0x3E00842110852210844210887E10F8000 (n 0x3E008421108424211F6318C87E10F8000 (f 0x3E00842110842421086319F87E10F8000) (f 0x3E008421108424211F6319F87E10F8000)) (n 0x3E0084211085F210844211F87E10F8000 (f 0x3E0084211085F210844210887E10F8842) z)) (n 0x3E00842110BE2210844211F87E10F8000 (n 0x3E0084211085F421086318C87E10F8000 (f 0x3E0084211085F213E44210887E10F8000) z) (n 0x3E00842110BFF210844210887E10F8000 (f 0x3E00842110BE22109F4210887E10F8000) z))) (n 0x3E008421210844210887E10F8842F885F (n 0x3E00842121084421085295F87E10F8000 (n 0x3E00842121084318DF4210887E10F8000 (f 0x3E00842121084318C64211F87E10F8000) (f 0x3E00842121084421084211F87E10F8842)) (n 0x3E008421210844210887E10F801FF8842 (f 0x3E008421210844210887E10F8000F885F) z)) (n 0x3E008421210844211F87E10F8000F8842 (n 0x3E008421210844211F5295F87E10F8000 (f 0x3E008421210844211F5294A87E10F8000) z) (n 0x3E0084212109F318DF4210887E10F8000 (f 0x3E0084212109F318C64210887E10F8000) z)))) (n 0x3E00FC2110842210844211884210F8000 (n 0x3E0087E1108422109F4210887E10F8000 (n 0x3E00843F108422109F4210887E10F8000 (n 0x3E00843F0FC21210844210884210F8842 (f 0x3E0084212109F4210887E10F8000F8842) (f 0x3E00843F10842210844211F87E10F8000)) (n 0x3E0087E110842210844211F87E10F8000 (f 0x3E00843F1085F210844210887E10F8000) z)) (n 0x3E00FC00108422109F4210884210F8000 (n 0x3E00FC0010842210844211F84210F8000 (f 0x3E0087E11085F210844210887E10F8000) z) (n 0x3E00FC2110842210844210884210F8010 (f 0x3E00FC001085F210844210884210F8000) z))) (n 0x3E00FC211085F210844210884210F8842 (n 0x3E00FC21108422109F4210887E10F8000 (n 0x3E00FC2110842210944210884210F8000 (f 0x3E00FC2110842210844211F87E10F8000) z) (n 0x3E00FC2110852210844210884210F8000 (f 0x3E00FC21108424211F6318C84210F8000) z)) (n 0x3E00FC2121084421084211F84210F8842 (n 0x3E00FC21210842109F4210884210F8842 (f 0x3E00FC211085F210844210887E10F8000) z) (n 0x3E00FC21210844210884210F8842F885F (f 0x3E00FC21210844210884210F801FF8842) z)))))

theorem d_8_7_3 : Dead 20 G 8 7 t_8_7_3 := u_8_7 _ (by decide +kernel)

def t_8_7_4 : BinaryTree ℕ := (n 0x81F07C00087E1210844210884210F8000 (n 0x3E01085F21084294A54210887E10F8000 (n 0x3E010842210844211F87E108FE31F8000 (n 0x3E010842210844211F4A52987E10F8000 (n 0x3E00FC212109F318C64210884210F8000 (f 0x3E00FC21210844211F5294A84210F8000) (f 0x3E01084221084294A54211F87E10F8000)) (n 0x3E010842210844211F87E108C631F8000 (f 0x3E010842210844211F4A53F87E10F8000) z)) (n 0x3E0108422109F421084A52987E10F8000 (n 0x3E0108422109F294BF4210887E10F8000 (f 0x3E0108422109F294A54210887E10F8000) z) (n 0x3E0108422109F4210887E108FE31F8000 (f 0x3E0108422109F4210887E108C631F8000) z))) (n 0x3FF0842110842213E44210887E10F8000 (n 0x3F007C0008421210844210884210F8842 (n 0x3E01085F210844210887E108C631F8000 (f 0x3E01085F21084421084A52987E10F8000) (f 0x3E01085F210844210887E108FE31F8000)) (n 0x3F00FC2110842210844210884210F8000 (f 0x3F00842110842210844210887E10F8000) z)) (n 0x80007C000843F213E44210884210F8000 (n 0x3FF087E110842210844210887E10F8000 (f 0x3FF0842110BE2210844210887E10F8000) z) (n 0x81F07C0008421213E44210884210F8000 (f 0x80007C00087E12109F4210884210F8000) z)))) (n 0x7C000842110842213F44210884210F8000 (n 0x7C000801F10BE2210844210884210F8000 (n 0x7C00080001085F213E44210884210F8000 (n 0xBE007C00084212109F4210884210F8000 (f 0xBE007C0008421210844211F84210F8000) (f 0xBE007C000843F210844210884210F8000)) (n 0x7C000801F10842213E44210884210F8000 (f 0x7C000800010BE22109F4210884210F8000) z)) (n 0x7C00083E01085F210844210884210F8000 (n 0x7C00083E0108422109F4210884210F8000 (f 0x7C00083E010842210844211F84210F8000) z) (n 0x7C000842110842213E44211884210F8000 (f 0x7C000842110842213E44210884210F8010) z))) (n 0x7C000842110BE22109F4210887E10F8000 (n 0x7C000842110BE2210844210884210F8010 (n 0x7C00084211085F213E44210887E10F8000 (f 0x7C000842110852213E44210884210F8000) z) (n 0x7C000842110BE2210944210884210F8000 (f 0x7C000842110BE2210844211884210F8000) z)) (n 0x7C000842110BE2421086319F84210F8000 (n 0x7C000842110BE2213FF4210884210F8000 (f 0x7C000842110BE2213E44211F84210F8000) z) (n 0x7C000842110BF2210844210884210F8000 (f 0x7C000842110BE24211F6318C84210F8000) z)))))

theorem d_8_7_4 : Dead 20 G 8 7 t_8_7_4 := u_8_7 _ (by decide +kernel)

def t_8_7_5 : BinaryTree ℕ := (n 0x7C000843F210844210884210F83E0F8842 (n 0x7C0008421213E44210884210F8000F885F (n 0x7C00084212109F31BE64210884210F8000 (n 0x7C0008421210844210884210F885FF8BE2 (n 0x7C0008421210844210884210F801FF8BE2 (f 0x7C000842110BFF213E44210884210F8000) (f 0x7C0008421210844210884210F83E0F885F)) (n 0x7C00084212109F213E44210884210F8842 (f 0x7C0008421210844211F84210F83E0F8842) z)) (n 0x7C0008421213E4318DF4210884210F8000 (n 0x7C00084212109F4210884210F83E0F8842 (f 0x7C00084212109F4210884210F8000F8BE2) z) (n 0x7C0008421213E4421085295F84210F8000 (f 0x7C0008421213E431BFF4210884210F8000) z))) (n 0x7C000843F1085F213E44210884210F8000 (n 0x7C000843110842213E44210884210F8000 (n 0x7C0008421213E44211F5294A84210F8000 (f 0x7C0008421213E44210884210F801FF8842) (f 0x7C0008421213FF31BE64210884210F8000)) (n 0x7C000843F087E1210844210884210F8842 (f 0x7C000843110BE2210844210884210F8000) z)) (n 0x7C000843F10BE2421086318C84210F8000 (n 0x7C000843F10BE2213E44210884210F8000 (f 0x7C000843F10BE22109F4210884210F8000) z) (n 0x7C000843F210844210884210F8000F8BE2 (f 0x7C000843F2108431BE64210884210F8000) z)))) (n 0x7C00087E11085F2109F4210884210F8000 (n 0x7C00087E110842210944210884210F8000 (n 0x7C000843F213E44210884210F8000F8842 (n 0x7C000843F213E431BE64210884210F8000 (f 0x7C000843F213E4318C64210884210F8000) (f 0x7C000843F213E4421085294A84210F8000)) (n 0x7C00087E110842210844211884210F8000 (f 0x7C00087E110842210844210884210F8010) z)) (n 0x7C00087E110842421086319F84210F8000 (n 0x7C00087E110842213FF4210884210F8000 (f 0x7C00087E110842213E44211F84210F8000) z) (n 0x7C00087E110852210844210884210F8000 (f 0x7C00087E1108424211F6318C84210F8000) z))) (n 0x7C00087E121084318DF4210884210F8000 (n 0x7C00087E110BE2210844211F84210F8000 (n 0x7C00087E11085F421086318C84210F8000 (f 0x7C00087E11085F213E44210884210F8000) z) (n 0x7C00087E110BFF210844210884210F8000 (f 0x7C00087E110BE22109F4210884210F8000) z)) (n 0x7C00087E1210844210884210F801FF8842 (n 0x7C00087E1210844210884210F8000F885F (f 0x7C00087E121084421085295F84210F8000) z) (n 0x7C00087E12109F318C64210884210F8000 (f 0x7C00087E1210844211F5294A84210F8000) z)))))

theorem d_8_7_5 : Dead 20 G 8 7 t_8_7_5 := u_8_7 _ (by decide +kernel)

def t_8_7_6 : BinaryTree ℕ := (n 0x7C0010BE22109F42108842108C631F8000 (n 0x7C0010842213E44211F4A52984210F8000 (n 0x7C000FC211085F213E44210884210F8000 (n 0x7C00087F110842210844210884210F8000 (n 0x7C00087E12109F421085294A84210F8000 (f 0x7C00087E12109F318DF4210884210F8000) (f 0x7C00087E12109F4210884210F8000F8842)) (n 0x7C00087FF10BE2210844210884210F8000 (f 0x7C00087FF10842213E44210884210F8000) z)) (n 0x7C0010842213E4294BF4210884210F8000 (n 0x7C00108422109F297E54210884210F8000 (f 0x7C000FC2110BE22109F4210884210F8000) z) (n 0x7C0010842213E4421084A53F84210F8000 (f 0x7C0010842213E4297FF4210884210F8000) z))) (n 0x7C0010BE221084294BF4210884210F8000 (n 0x7C001085F213E4297E54210884210F8000 (n 0x7C001085F21084297E54210884210F8000 (f 0x7C0010842213FF297E54210884210F8000) (f 0x7C001085F213E4294A54210884210F8000)) (n 0x7C001085F213E442108842108C631F8000 (f 0x7C001085F213E4421084A52984210F8000) z)) (n 0x7C0010BE22109F294A54210884210F8000 (n 0x7C0010BE2210844211F4A52984210F8000 (f 0x7C0010BE221084421084A53F84210F8000) z) (n 0x7C0010BE22109F421084A52984210F8000 (f 0x7C0010BE22109F294BF4210884210F8000) z)))) (n 0x84211085F213E4421088421087E10F8000 (n 0x842110842213E4213FF4210887E10F8000 (n 0x842110842210844211F87E10F8000F83E0 (n 0x84211084210BE22109F4210887E10F8000 (f 0x8421108421085F213E44210887E10F8000) (f 0x842110842210844210887E10F801FF83E0)) (n 0x8421108422109F4210887E10F8000F83E0 (f 0x8421108422109F213E44210887E10F8000) z)) (n 0x84211085F10BE2210844210887E10F8000 (n 0x842110842213E44210887E10F8000F801F (f 0x842110842213E4421084211F87E10F8000) z) (n 0x84211085F210844210887E10F8000F83E0 (f 0x84211085F21084213E44210887E10F8000) z))) (n 0x843F10BE221084421088421087E10F8000 (n 0x842110BE2210844210887E10F8000F801F (n 0x842110BE2210842109F4210887E10F8000 (f 0x842110BE210BFF210844210887E10F8000) (f 0x842110BE221084421084211F87E10F8000)) (n 0x843F10842213E4421088421087E10F8000 (f 0x842110BE22109F421088421087E10F8000) z)) (n 0xFC2110842210844210884210F801FF83E0 (n 0x87E11085F21084421088421087E10F8000 (f 0x87E1108422109F421088421087E10F8000) z) (n 0xFC211085F10BE2210844210884210F8000 (f 0xFC21108422109F213E44210884210F8000) z)))))

theorem d_8_7_6 : Dead 20 G 8 7 t_8_7_6 := u_8_7 _ (by decide +kernel)

def T_8_7 : List (ℕ × BinaryTree ℕ) := [(0x1F07C00213E44A5295294A84210F8000, t_8_7_0), (0x3E007C0008421210844210884210F8852, t_8_7_1), (0x3E00842110842213FF4210887E10F8000, t_8_7_2), (0x3E00FC21210844210884210F8842F885F, t_8_7_3), (0x7C000842110BF2210844210884210F8000, t_8_7_4), (0x7C00087E12109F318C64210884210F8000, t_8_7_5), (0xFC211085F10BE2210844210884210F8000, t_8_7_6)]

theorem D_8_7 : ∀ p ∈ T_8_7, Dead 20 G 8 7 p.2 := dcons d_8_7_0 (dcons d_8_7_1 (dcons d_8_7_2 (dcons d_8_7_3 (dcons d_8_7_4 (dcons d_8_7_5 (dcons d_8_7_6 dnil))))))

def a_8_8 : List (List (ℕ × BinaryTree ℕ)) := [T_7_7, T_7_8, T_7_8]

theorem u_8_8 (t : BinaryTree ℕ) (hc : chunk 20 8 160 2 28 3 PR8 SN8 PX PY a_8_8 t = true) : Dead 20 G 8 8 t :=
  chunk_use (n := 6) (k := 7) hc rfl rfl hSN8 rfl hPR8 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 D_7_7 D_7_8)

def t_8_8_0 : BinaryTree ℕ := (n 0x10087E10FC2110842210844210884210F8000 (n 0x10003E010842210844210887E108FE31F8000 (n 0x10003E007C001084221084421088C210F8000 (n 0x10003E007C0008421210845294AC6318F8000 (n 0x10003E007C0008421210844210887E10F8842 (f 0x10003E007C0008421108426318CC6318F8000) (f 0x10003E007C0008421210844290884210F8000)) (n 0x10003E007C000FC21210844210884210F8842 (f 0x10003E007C0008421218844210884210F8000) z)) (n 0x10003E007C00294A5318C64210884210F8000 (n 0x10003E007C0010842290844210884210F8000 (f 0x10003E007C0010842210844A10884210F8000) (f 0x10003E007C00210844A5295294A84210F8000)) (n 0x10003E00FC21210844210884210F8000F8842 (f 0x10003E00FC2110842210844210887E10F8000) z))) (n 0x1007C0008421213E431BE64210884210F8000 (n 0x1007C000842110BE2213E44210884210F8000 (n 0x1007C000842110BE2210844210887E10F8000 (f 0x1007C000842110BE2210844210884210F8842) (f 0x1007C000842110BE22108442108C6318F8000)) (n 0x1007C0008421210844210884210F8842F8BE2 (f 0x1007C000842110BE2421086318C84210F8000) z)) (n 0x1007C00087E1210844210884210F8000F8842 (n 0x1007C00087E110BE2210844210884210F8000 (f 0x1007C00087E110842213E44210884210F8000) z) (n 0x1007C0010842213E4297E54210884210F8000 (f 0x1007C000FC2110BE2210844210884210F8000) z)))) (n 0x1F003E007C0008000210844290884210F8000 (n 0x1F003E0008000FC21210844210887E10F8000 (n 0x1F003E00080007C0021084421088C210F8000 (n 0x1F0010007C000842110BE26318C84210F8000 (f 0x11003E010842210844210887E108FE31F8000) (f 0x1F0030007C0008421108426318C84210F8000)) (n 0x1F003E00080007C00290844210884210F8000 (f 0x1F003E00080007C00210844A10884210F8000) z)) (n 0x1F003E00380008421210844210884210F8000 (n 0x1F003E00180007C00294A54210884210F8000 (f 0x1F003E000800210844210887E108FE31F8000) z) (n 0x1F003E007C0008000210844210887E10F8842 (f 0x1F003E00380008421421086318C84210F8000) z))) (n 0x1F003E007C0008421210844210887E10F8800 (n 0x1F003E007C0008421108426318C84310F8000 (n 0x1F003E007C0008421108426310884210F8000 (f 0x1F003E007C0008000218844210884210F8000) (f 0x1F003E007C0008421108426318C84210F8100)) (n 0x1F003E007C0008421210844210884A10F8842 (f 0x1F003E007C0008421210844210884A10F8800) z)) (n 0x1F003E007C0008421210844290884210F8842 (n 0x1F003E007C0008421210844290884210F8800 (f 0x1F003E007C0008421210844290884210F8000) z) (n 0x1F003E007C0008421210844290887E10F8000 (f 0x1F003E007C0008421210844290884A10F8000) z)))))

theorem d_8_8_0 : Dead 20 G 8 8 t_8_8_0 := u_8_8 _ (by decide +kernel)

def t_8_8_1 : BinaryTree ℕ := (n 0x1F003E007C000843F210844290884210F8000 (n 0x1F003E007C00084212189F4210884210F8000 (n 0x1F003E007C0008421218844210884210F8800 (n 0x1F003E007C00084212109F4290884210F8000 (n 0x1F003E007C0008421210844291F84210F8000 (f 0x1F003E007C0008421210844290A84210F8000) (f 0x1F003E007C0008421210844390884210F8000)) (n 0x1F003E007C0008421218844210884210F8000 (f 0x1F003E007C0008421213E44290884210F8000) z)) (n 0x1F003E007C0008421218844211F84210F8000 (n 0x1F003E007C0008421218844210884A10F8000 (f 0x1F003E007C0008421218844210884210F8842) (f 0x1F003E007C0008421218844210887E10F8000)) (n 0x1F003E007C0008421218864210884210F8000 (f 0x1F003E007C0008421218844290884210F8000) z))) (n 0x1F003E007C0008421421086398C84210F8000 (n 0x1F003E007C0008421318C642108A4210F8000 (n 0x1F003E007C000842121BE44210884210F8000 (f 0x1F003E007C0008421218C44210884210F8000) (f 0x1F003E007C0008421238844210884210F8000)) (n 0x1F003E007C0008421421086318C87E10F8842 (f 0x1F003E007C0008421318C66210884210F8000) z)) (n 0x1F003E007C000842147D086318C84210F8842 (n 0x1F003E007C0008421429086398C84210F8000 (f 0x1F003E007C0008421429086318C84210F8000) z) (n 0x1F003E007C00084216318C84210F8842FA94A (f 0x1F003E007C00084215294A6318C84210F8842) z)))) (n 0x1F003E007C000FC21218844210884210F8000 (n 0x1F003E007C0008C21210844210884210F8842 (n 0x1F003E007C0008800210844210884210F8000 (n 0x1F003E007C00087E1210844290884210F8000 (f 0x1F003E007C000843F218844210884210F8000) (f 0x1F003E007C00087E1218844210884210F8000)) (n 0x1F003E007C0008C21210844210884210F8800 (f 0x1F003E007C0008800210844210884210F8842) z)) (n 0x1F003E007C000FC21210844210884210F8800 (n 0x1F003E007C0008C21218844210884210F8000 (f 0x1F003E007C0008C21210844290884210F8000) (f 0x1F003E007C000FC00210844210884210F8842)) (n 0x1F003E007C000FC21210844290884210F8000 (f 0x1F003E007C000FC21210844210887E10F8842) z))) (n 0x1F003E007C00108422108442108AC210F8000 (n 0x1F003E007C001084221084421088C210F8842 (n 0x1F003E007C001084221084421088C210F8000 (f 0x1F003E007C000FC21421086318C84210F8842) (f 0x1F003E007C001084221084421088C210F8421)) (n 0x1F003E007C001084221084421088FE10F8000 (f 0x1F003E007C001084221084421088C610F8000) z)) (n 0x1F003E007C0010842210844A10884210F8000 (n 0x1F003E007C0010842210844211F8C210F8000 (f 0x1F003E007C00108422108442108CC210F8000) z) (n 0x1F003E007C0010842210844A10884210F8842 (f 0x1F003E007C0010842210844A10884210F8421) z)))))

theorem d_8_8_1 : Dead 20 G 8 8 t_8_8_1 := u_8_8 _ (by decide +kernel)

def t_8_8_2 : BinaryTree ℕ := (n 0x1F003E007C00108424210884210A9084F8000 (n 0x1F003E007C0010842290844210887E10F8000 (n 0x1F003E007C00108422109F421088C210F8000 (n 0x1F003E007C0010842210844A11F84210F8000 (n 0x1F003E007C0010842210844A1088C210F8000 (f 0x1F003E007C0010842210844A10887E10F8000) (f 0x1F003E007C0010842210844A10984210F8000)) (n 0x1F003E007C00108422108484210CA108F8000 (f 0x1F003E007C0010842210846A10884210F8000) z)) (n 0x1F003E007C0010842290844210884210F8000 (n 0x1F003E007C0010842213E4421088C210F8000 (f 0x1F003E007C00108422109F4A10884210F8000) (f 0x1F003E007C0010842213E44A10884210F8000)) (n 0x1F003E007C0010842290844210884210F8842 (f 0x1F003E007C0010842290844210884210F8421) z))) (n 0x1F003E007C0010842293E44210884210F8000 (n 0x1F003E007C0010842290854210884210F8000 (n 0x1F003E007C0010842290844211F84210F8000 (f 0x1F003E007C001084229084421088C210F8000) (f 0x1F003E007C0010842290844A10884210F8000)) (n 0x1F003E007C0010842290A44210884210F8000 (f 0x1F003E007C00108422909F4210884210F8000) z)) (n 0x1F003E007C0010842421086318C8C210F8000 (n 0x1F003E007C0010842294A54310884210F8000 (f 0x1F003E007C0010842294A54210884210F9000) z) (n 0x1F003E007C0010842421086B18C84210F8000 (f 0x1F003E007C0010842421086908484210F8000) z)))) (n 0x1F003E007C0018842290844210884210F8000 (n 0x1F003E007C0010BE221084421088C210F8000 (n 0x1F003E007C001085F21084421088C210F8000 (n 0x1F003E007C00108424A1086B18C84210F8000 (f 0x1F003E007C00108424A1086318C84210F8000) (f 0x1F003E007C00108426318C8C631C6318F8000)) (n 0x1F003E007C001085F290844210884210F8000 (f 0x1F003E007C001085F210844A10884210F8000) z)) (n 0x1F003E007C0011842294A54210884210F8000 (n 0x1F003E007C0010BE2290844210884210F8000 (f 0x1F003E007C0010BE2210844A10884210F8000) z) (n 0x1F003E007C0018842210844A10884210F8000 (f 0x1F003E007C001884221084421088C210F8000) z))) (n 0x1F003E007C0021084421084FD2984210F8842 (n 0x1F003E007C0021084318C6421088C210F8000 (n 0x1F003E007C0021084294A54290884210F8000 (f 0x1F003E007C0021084294A54210887E10F8842) (f 0x1F003E007C00210842FCA54210884210F8842)) (n 0x1F003E007C0021084421084A52987E10F8842 (f 0x1F003E007C0021084318C64A10884210F8000) z)) (n 0x1F003E007C002108442108842108FE31F8842 (n 0x1F003E007C0021084421086B5AD84210F8842 (f 0x1F003E007C0021084421085294A8C210F8000) z) (n 0x1F003E007C00210844210887E108FE31F8842 (f 0x1F003E007C00210844210887E108C631F8842) z)))))

theorem d_8_8_2 : Dead 20 G 8 8 t_8_8_2 := u_8_8 _ (by decide +kernel)

def t_8_8_3 : BinaryTree ℕ := (n 0x1F003E007C0021884421084A52984210F8000 (n 0x1F003E007C00210844A529739CE84210F8000 (n 0x1F003E007C00210844A1085294A84210F8000 (n 0x1F003E007C0021084429084A52984210F8000 (n 0x1F003E007C0021084421088C631F8842FC210 (f 0x1F003E007C0021084421088C210F8000F8842) (f 0x1F003E007C0021084421088C631F8842FCA52)) (n 0x1F003E007C002108442908842108C631F8000 (f 0x1F003E007C0021084429084AD2984210F8000) z)) (n 0x1F003E007C00210844A5295294A87E10F8000 (n 0x1F003E007C00210844A10884210F8000F8842 (f 0x1F003E007C00210844A1085A94A84210F8000) (f 0x1F003E007C00210844A5295294A84210F8842)) (n 0x1F003E007C00210844A5296318C84210F8842 (f 0x1F003E007C00210844A5295295F84210F8000) z))) (n 0x1F003E007C00210845294A6B5AD84210F8000 (n 0x1F003E007C00210844A53F5294A84210F8000 (n 0x1F003E007C00210844A52984210F8842FA108 (f 0x1F003E007C00210844A52984210F8000FA94A) (f 0x1F003E007C00210844A52984210F8842FA94A)) (n 0x1F003E007C00210844FD295294A84210F8000 (f 0x1F003E007C00210844A53F5295F84210F8000) z)) (n 0x1F003E007C00213E44A5295294A84210F8000 (n 0x1F003E007C002109F4A5295294A84210F8000 (f 0x1F003E007C00210845294A84210CE739F8000) z) (n 0x1F003E007C002188429CA54210884210F8000 (f 0x1F003E007C0021884294A54210884210F8000) z)))) (n 0x1F003E007C00294A542108739CE84210F8000 (n 0x1F003E007C00290844210884210F8000F8842 (n 0x1F003E007C0029084318C64210884210F8000 (n 0x1F003E007C0028000318C64210884210F8000 (f 0x1F003E007C002188442108842108C631F8000) (f 0x1F003E007C0028421318C64210884210F8000)) (n 0x1F003E007C0029084421085294A84210F8000 (f 0x1F003E007C0029084398C64210884210F8000) z)) (n 0x1F003E007C00294A5318DF4210884210F8000 (n 0x1F003E007C00294A5318C64210887E10F8000 (f 0x1F003E007C00294A5318C64210884210F8842) (f 0x1F003E007C00294A5318C64211F84210F8000)) (n 0x1F003E007C00294A5421086318C84210F8842 (f 0x1F003E007C00294A531BE64210884210F8000) z))) (n 0x1F003E007C00297E531BE64210884210F8000 (n 0x1F003E007C00294BF318C64210884210F8000 (n 0x1F003E007C00294A54210884210F8842F9084 (f 0x1F003E007C00294A54210884210F8000F98C6) (f 0x1F003E007C00294A54210884210F8842F98C6)) (n 0x1F003E007C00297E5318C64210884210F8000 (f 0x1F003E007C00294BF318DF4210884210F8000) z)) (n 0x1F003E007C00318C64210884210AD6B5F8000 (n 0x1F003E007C00318C6421086B5AD84210F8000 (f 0x1F003E007C002FCA5318C64210884210F8000) z) (n 0x1F003E007C00421086B5AD739CE84210F8000 (f 0x1F003E007C00421086318C6B5AD84210F8842) z)))))

theorem d_8_8_3 : Dead 20 G 8 8 t_8_8_3 := u_8_8 _ (by decide +kernel)

def t_8_8_4 : BinaryTree ℕ := (n 0x1F003E008421210844210887E10F8842FA94A (n 0x1F003E00842117C42218844210884210F8000 (n 0x1F003E0084210FC21210844290884210F8000 (n 0x1F003E007C005294A6318C6B5AD84210F8000 (n 0x1F003E007C004A5296318C739CE84210F8000 (f 0x1F003E007C004A5295294A6318C84210F8000) (f 0x1F003E007C004A5296318C84210F8000F8842)) (n 0x1F003E0084210FC21210844210887E10F8842 (f 0x1F003E007D0008421108426318C84210F8000) z)) (n 0x1F003E008421108426318C87E10F8000FA108 (n 0x1F003E008421108426318C87E10C6318F8000 (f 0x1F003E0084210FC21218844210884210F8000) (f 0x1F003E008421108426318C87E10C7F18F8000)) (n 0x1F003E00842117C42210844290884210F8000 (f 0x1F003E00842117C42210844210887E10F8842) z))) (n 0x1F003E008421210844210887E10A7E94F8842 (n 0x1F003E0084212108442108739CE87E10F8000 (n 0x1F003E008421210844210847D0887E10F8842 (f 0x1F003E0084212108427C844210887E10F8842) (f 0x1F003E00842121084421086318C87E10F8842)) (n 0x1F003E008421210844210887E1097E52F8842 (f 0x1F003E008421210844210887E108FE31F8842) z)) (n 0x1F003E008421210844210887E10F8000FA94A (n 0x1F003E008421210844210887E10F8000F8BE2 (f 0x1F003E008421210844210887E10C7F18F8842) z) (n 0x1F003E008421210844210887E10F8842FA108 (f 0x1F003E008421210844210887E10F8842F8BE2) z)))) (n 0x1F003E00842127C00318C64210884210F8000 (n 0x1F003E008421210844290884210F8000FFC00 (n 0x1F003E008421210844210887E10F8842FFE10 (n 0x1F003E008421210844210887E10F8842FFC00 (f 0x1F003E008421210844210887E10F8842FC210) (f 0x1F003E008421210844210887E10F8842FFC42)) (n 0x1F003E00842121084429088421087E10F8000 (f 0x1F003E008421210844210887E10F8842FFE52) z)) (n 0x1F003E008421213E44210887E10F8000F8842 (n 0x1F003E008421210845294A87E10C6318F8000 (f 0x1F003E0084212108447D085294A87E10F8000) (f 0x1F003E008421210845294A87E10C7F18F8000)) (n 0x1F003E008421218844210884210F8000FFC00 (f 0x1F003E00842121884421088421087E10F8000) z))) (n 0x1F003E0088000FC21210844210884210F8000 (n 0x1F003E008421421086318C739CE87E10F8000 (n 0x1F003E008421318C6421086318C87E10F8000 (f 0x1F003E00842127C84318C64210887E10F8000) (f 0x1F003E008421318C64210887E10A7E94F8000)) (n 0x1F003E0087E1210844210887E10F8000F8842 (f 0x1F003E008421421086318C87E10F8000F8842) z)) (n 0x1F003E00FC001084221084421088C210F8000 (n 0x1F003E00FC0010842210844210887E10F8000 (f 0x1F003E0088000FC21210844210884210F8842) z) (n 0x1F003E00FC0010842210844A10884210F8000 (f 0x1F003E00FC001084221084421088FE10F8000) z)))))

theorem d_8_8_4 : Dead 20 G 8 8 t_8_8_4 := u_8_8 _ (by decide +kernel)

def t_8_8_5 : BinaryTree ℕ := (n 0x1F003E00FC21210844210884210F8000F8800 (n 0x1F003E00FC2117C42210844210884210F8842 (n 0x1F003E00FC2110842290844210884210F8000 (n 0x1F003E00FC2110842210844210887E10F8842 (n 0x1F003E00FC0018842210844210884210F8000 (f 0x1F003E00FC0010842290844210884210F8000) (f 0x1F003E00FC00210844210884210F8000F8842)) (n 0x1F003E00FC2110842210844A10884210F8000 (f 0x1F003E00FC211084221084421088C210F8000) z)) (n 0x1F003E00FC21108426318C84210F8000FA108 (n 0x1F003E00FC21108424A5296318C84210F8000 (f 0x1F003E00FC2110842421086318C87E10F8000) (f 0x1F003E00FC21108424FD296318C84210F8000)) (n 0x1F003E00FC2110BE2210844210887E10F8000 (f 0x1F003E00FC211085F210844210887E10F8000) z))) (n 0x1F003E00FC2121084421084FD2984210F8842 (n 0x1F003E00FC21210842FCA54210884210F8842 (n 0x1F003E00FC211FC63210844210884210F8842 (f 0x1F003E00FC2118842210844210884210F8000) (f 0x1F003E00FC212108427C844210884210F8842)) (n 0x1F003E00FC21210844210847D0884210F8842 (f 0x1F003E00FC2121084318C64210887E10F8000) z)) (n 0x1F003E00FC212108442108739CE84210F8000 (n 0x1F003E00FC2121084421086318C84210F8842 (f 0x1F003E00FC2121084421085294A87E10F8000) z) (n 0x1F003E00FC212108442108842108FE31F8842 (f 0x1F003E00FC2121084421088421087E10F8842) z)))) (n 0x1F003E00FC21210844210884210F8842FFC42 (n 0x1F003E00FC21210844210884210F8842FA108 (n 0x1F003E00FC21210844210884210F8842F8C63 (n 0x1F003E00FC21210844210884210F8000FA94A (f 0x1F003E00FC21210844210884210F8000F98C6) (f 0x1F003E00FC21210844210884210F8421F8842)) (n 0x1F003E00FC21210844210884210F8842F98C6 (f 0x1F003E00FC21210844210884210F8842F9084) z)) (n 0x1F003E00FC21210844210884210F8842FCA52 (n 0x1F003E00FC21210844210884210F8842FC210 (f 0x1F003E00FC21210844210884210F8842FA94A) z) (n 0x1F003E00FC21210844210884210F8842FFC21 (f 0x1F003E00FC21210844210884210F8842FFC00) z))) (n 0x1F003E00FC21294A5318C64210884210F8000 (n 0x1F003E00FC21210844A5295294A84210F8000 (n 0x1F003E00FC21210844210887E10F8000F8842 (f 0x1F003E00FC21210844210884210F8842FFC63) (f 0x1F003E00FC212108447D085294A84210F8000)) (n 0x1F003E00FC2127C84318C64210884210F8000 (f 0x1F003E00FC21210844FD295294A84210F8000) z)) (n 0x1F003E00FC21421086318C739CE84210F8000 (n 0x1F003E00FC21318C6421086318C84210F8000 (f 0x1F003E00FC212FCA5318C64210884210F8000) z) (n 0x1F003E010842210842FCA54210887E10F8000 (f 0x1F003E00FC21421086318C84210F8000F8842) z)))))

theorem d_8_8_5 : Dead 20 G 8 8 t_8_8_5 := u_8_8 _ (by decide +kernel)

def t_8_8_6 : BinaryTree ℕ := (n 0x1F003E021084294A5421085294A87E10F8000 (n 0x1F003E010842210844A1088421087E10F8000 (n 0x1F003E010842210844210887E10AFEB5F8000 (n 0x1F003E010842210844210887E108FE31F8000 (n 0x1F003E010842210844210887E108C7F1F8000 (f 0x1F003E010842210844210887E108C210F8000) (f 0x1F003E010842210844210887E108FE10F8000)) (n 0x1F003E010842210844210887E108FFF1F8000 (f 0x1F003E010842210844210887E108FE31F8842) z)) (n 0x1F003E01084221084421088FE31C7F18F8000 (n 0x1F003E01084221084421088FE3197E52F8000 (f 0x1F003E01084221084421088C2108FE10F8000) (f 0x1F003E01084221084421088FE31A7E94F8000)) (n 0x1F003E01084221084421088FE31F8000FFE10 (f 0x1F003E01084221084421088FE31F8000FC210) z))) (n 0x1F003E010842421086318C6B5AD87E10F8000 (n 0x1F003E010842213E44210887E108FE31F8000 (n 0x1F003E0108422109F4210887E108FE31F8000 (f 0x1F003E010842210844A52987E10C6318F8000) (f 0x1F003E010842213E44210887E108C631F8000)) (n 0x1F003E010842294A5421086318C87E10F8000 (f 0x1F003E01084229084421088421087E10F8000) z)) (n 0x1F003E01085F210844210887E108FE31F8000 (n 0x1F003E010842421086318C87E108FE31F8000 (f 0x1F003E010842421086318C87E108C631F8000) z) (n 0x1F003E010BE2210844210887E108FE31F8000 (f 0x1F003E010BE2210844210887E108C631F8000) z)))) (n 0x1F00BE007C0008421210844210884A10F8000 (n 0x1F003E0210844A5295294A8421087E10F8000 (n 0x1F003E021084421088421087E108FE31F8842 (n 0x1F003E021084421085294A87E108C631F8000 (f 0x1F003E021084318C64210887E108FE31F8000) (f 0x1F003E021084421085294A87E108FE31F8000)) (n 0x1F003E0210844210887E108FE31F8000F8842 (f 0x1F003E02108442108842108FE31F8000F8842) z)) (n 0x1F00800087E10FC21210844210884210F8000 (n 0x1F0080007C00087E1213E44210884210F8000 (f 0x1F003E0294A5318C6421088421087E10F8000) (f 0x1F0080007C00213E4297E54210884210F8000)) (n 0x1F00BE007C0008421210844210884210F8842 (f 0x1F00BE007C0008421210844210884210F8800) z))) (n 0x1F00BE007C00087E1210844210884210F8000 (n 0x1F00BE007C0008421218844210884210F8000 (n 0x1F00BE007C0008421210844290884210F8000 (f 0x1F00BE007C0008421210844210887E10F8000) (f 0x1F00BE007C0008421213E44210884210F8000)) (n 0x1F00BE007C0008421421086318C84210F8000 (f 0x1F00BE007C000842121BE44210884210F8000) z)) (n 0x1F02BE007C0008421210844210884210F8000 (n 0x1F00BE007C000FC21210844210884210F8000 (f 0x1F00BE007C0008FE1210844210884210F8000) z) (n 0x1F07C000800010BE2210844210887E10F8000 (f 0x1F07C000800010BE2210844210884210F8842) z)))))

theorem d_8_8_6 : Dead 20 G 8 8 t_8_8_6 := u_8_8 _ (by decide +kernel)

def t_8_8_7 : BinaryTree ℕ := (n 0x1F07C000842110BE2213E44210887E10F8000 (n 0x1F07C0008421087E1218844210884210F8000 (n 0x1F07C00083E010842213E44210884210F8000 (n 0x1F07C0008020210844210884210F8842F8BE2 (n 0x1F07C0008000210844210884210F8842F8BE2 (f 0x1F07C000800010BE2213E44210884210F8000) (f 0x1F07C0008000213E431BE64210884210F8000)) (n 0x1F07C00083E010842210844A10884210F8000 (f 0x1F07C00083E01084221084421088C210F8000) z)) (n 0x1F07C00083E018BE2210844210884210F8000 (n 0x1F07C00083E010842293E44210884210F8000 (f 0x1F07C00083E010842290844210884210F8000) (f 0x1F07C00083E010BE2210844210884210F8000)) (n 0x1F07C0008421087E1210844290884210F8000 (f 0x1F07C00083E0210844210884210F8000F8842) z))) (n 0x1F07C000842110BE2210844210884A10F8000 (n 0x1F07C000842110BE2210844210884210F8800 (n 0x1F07C0008421108426318C84210F83E0FA108 (f 0x1F07C000842110842210844210884210F8300) (f 0x1F07C000842110BE2210844210884210F8100)) (n 0x1F07C000842110BE2210844210884310F8000 (f 0x1F07C000842110BE2210844210884210FA000) z)) (n 0x1F07C000842110BE2210844290884210F8000 (n 0x1F07C000842110BE2210844210887E10F8842 (f 0x1F07C000842110BE2210844210886210F8000) z) (n 0x1F07C000842110BE2211844210884210F8000 (f 0x1F07C000842110BE22109F4210887E10F8000) z)))) (n 0x1F07C0008421210844210884210F8800F8BE0 (n 0x1F07C000842110BE25294A6318C84210F8000 (n 0x1F07C000842110BE2421086318C87E10F8000 (n 0x1F07C000842110BE2230844210884210F8000 (f 0x1F07C000842110BE2218844210884210F8000) (f 0x1F07C000842110BE2421086318C84210F8842)) (n 0x1F07C000842110BE247D086318C84210F8000 (f 0x1F07C000842110BE242108633EC84210F8000) z)) (n 0x1F07C000842121084213E44290884210F8000 (n 0x1F07C000842112BE2210844210884210F8000 (f 0x1F07C000842110BE26318C84210C6318F8000) (f 0x1F07C000842121084213E44210887E10F8842)) (n 0x1F07C00084212108431BE64210887E10F8000 (f 0x1F07C00084212108431BE64210884210F8842) z))) (n 0x1F07C0008421210844210884210F8BE2FFC00 (n 0x1F07C0008421210844210884210F885FF8BE2 (n 0x1F07C0008421210844210884210F8842F93E4 (f 0x1F07C0008421210844210884210F8842F8BE2) (f 0x1F07C0008421210844210884210F8842F9BE6)) (n 0x1F07C0008421210844210884210F8BE2FA94A (f 0x1F07C0008421210844210884210F8BE2FA108) z)) (n 0x1F07C0008421210844210887E10F83E0F8842 (n 0x1F07C0008421210844210887E10F8000F8BE2 (f 0x1F07C0008421210844210884210F8BE2FFC42) z) (n 0x1F07C0008421210844290884210F8000F83E0 (f 0x1F07C0008421210844210887E10F8842F8BE2) z)))))

theorem d_8_8_7 : Dead 20 G 8 8 t_8_8_7 := u_8_8 _ (by decide +kernel)

def t_8_8_8 : BinaryTree ℕ := (n 0x1F07C000843F213E431BE64210884210F8000 (n 0x1F07C0008421213E45294A6318C84210F8000 (n 0x1F07C0008421213E44210884210F8000F8BE2 (n 0x1F07C0008421213E431BE64210884210F8000 (n 0x1F07C0008421213E421BE44210884210F8000 (f 0x1F07C0008421213E4218844210884210F8000) (f 0x1F07C0008421213E427C844210884210F8842)) (n 0x1F07C0008421213E4421086318C84210F8842 (f 0x1F07C0008421213E431BE64210887E10F8000) z)) (n 0x1F07C0008421213E44210884210F8842FA108 (n 0x1F07C0008421213E44210884210F8000F9BE6 (f 0x1F07C0008421213E44210884210F8000F98C6) (f 0x1F07C0008421213E44210884210F8842F9084)) (n 0x1F07C0008421213E44210887E10F8000F8842 (f 0x1F07C0008421213E44210884210F8842FFC00) z))) (n 0x1F07C000842131BE642108633EC84210F8000 (n 0x1F07C000842127FE431BE64210884210F8000 (n 0x1F07C0008421218844210884210F8000F83E0 (f 0x1F07C00084212188421BE44210884210F8000) (f 0x1F07C000842127C8431BE64210884210F8000)) (n 0x1F07C000842131BE6421086318C84210F8000 (f 0x1F07C0008421297E531BE64210884210F8000) z)) (n 0x1F07C0008421421086318C84210F8842F8BE2 (n 0x1F07C0008421421086318C84210F8000F8BE2 (f 0x1F07C000842131BE64210884210A53F4F8000) z) (n 0x1F07C000843F10BE2213E44210884210F8000 (f 0x1F07C000843F10BE2210844210887E10F8000) z)))) (n 0x1F07C00087E110BE2213E44210884210F8000 (n 0x1F07C00087E1108424A5296318C84210F8000 (n 0x1F07C00087E110842210844A10884210F8000 (n 0x1F07C00087E10FC21210844210884210F8842 (f 0x1F07C000852110BE2210844210884210F8000) (f 0x1F07C00087E11084221084421088C210F8000)) (n 0x1F07C00087E11084242108633EC84210F8000 (f 0x1F07C00087E110842290844210884210F8000) z)) (n 0x1F07C00087E11085F213E44210884210F8000 (n 0x1F07C00087E1108426318C84210F8000FA108 (f 0x1F07C00087E1108426318C84210C6318F8000) z) (n 0x1F07C00087E110BE22109F4210884210F8000 (f 0x1F07C00087E110BE2210844210887E10F8000) z))) (n 0x1F07C00087E1210844210884210F8842F9084 (n 0x1F07C00087E1210844210884210F8000F8BE2 (n 0x1F07C00087E12108431BE64210884210F8000 (f 0x1F07C00087E110BE2421086318C84210F8000) (f 0x1F07C00087E1210844210884210F8000F8800)) (n 0x1F07C00087E1210844210884210F8421F8842 (f 0x1F07C00087E1210844210884210F8000F98C6) z)) (n 0x1F07C00087E1210844A5295294A84210F8000 (n 0x1F07C00087E1210844210884210F8842FC210 (f 0x1F07C00087E1210844210884210F8842FA108) z) (n 0x1F07C00087E1213E4318C64210884210F8000 (f 0x1F07C00087E12109F4210884210F8000F8842) z)))))

theorem d_8_8_8 : Dead 20 G 8 8 t_8_8_8 := u_8_8 _ (by decide +kernel)

def t_8_8_9 : BinaryTree ℕ := (n 0x1F07C001084221084280004210884210F83E0 (n 0x1F07C000FC2121084213E44210884210F8842 (n 0x1F07C000A42110BE2210844210884210F8000 (n 0x1F07C00087E1294A5318C64210884210F8000 (n 0x1F07C00087E1213E4421085294A84210F8000 (f 0x1F07C00087E1213E431BE64210884210F8000) (f 0x1F07C00087E1213E44210884210F8000F8842)) (n 0x1F07C00087E1421086318C84210F8000F8842 (f 0x1F07C00087E1297E5318C64210884210F8000) z)) (n 0x1F07C000FC2110BE22109F4210884210F8000 (n 0x1F07C000FC2110BE2210844210884210F8842 (f 0x1F07C000FC0010BE2210844210884210F8000) (f 0x1F07C000FC2110BE2210844210887E10F8000)) (n 0x1F07C000FC2110BE2421086318C84210F8000 (f 0x1F07C000FC2110BE2213E44210884210F8000) z))) (n 0x1F07C000FFE110BE2210844210884210F8000 (n 0x1F07C000FC21210844210884210F8842F8BE2 (n 0x1F07C000FC21210844210884210F8000F8BE2 (f 0x1F07C000FC212108431BE64210884210F8000) (f 0x1F07C000FC21210844210884210F83E0F8842)) (n 0x1F07C000FC21213E44210884210F8000F8842 (f 0x1F07C000FC21213E431BE64210884210F8000) z)) (n 0x1F07C001084210BE2290844210884210F8000 (n 0x1F07C001084210BE2210844A10884210F8000 (f 0x1F07C001084210BE221084421088C210F8000) z) (n 0x1F07C001084221084213E44A10884210F8000 (f 0x1F07C001084221084213E4421088C210F8000) z)))) (n 0x1F07C0010842213E44A5296318C84210F8000 (n 0x1F07C0010842213E4297E54210884210F8000 (n 0x1F07C0010842213E4290844210884210F8000 (n 0x1F07C001084221084421088C631F83E0FC210 (f 0x1F07C001084221084421088C210F8000F83E0) (f 0x1F07C0010842210844A10884210F8000F83E0)) (n 0x1F07C0010842213E4294A54210887E10F8000 (f 0x1F07C0010842213E4293E44210884210F8000) z)) (n 0x1F07C0010842213E442108842108C7F1F8000 (n 0x1F07C0010842213E42FCA54210884210F8000 (f 0x1F07C0010842213E4297E54210887E10F8000) (f 0x1F07C0010842213E42FFE54210884210F8000)) (n 0x1F07C0010842213E4421088C631C6318F8000 (f 0x1F07C0010842213E44210884210AD7F5F8000) z))) (n 0x1F07C0010842297E54210884210F8000F9084 (n 0x1F07C0010842297E531BE64210884210F8000 (n 0x1F07C0010842290844210884210F8000F83E0 (f 0x1F07C001084229084293E44210884210F8000) (f 0x1F07C0010842290A44210884210F8000F83E0)) (n 0x1F07C0010842297E54210884210A53F4F8000 (f 0x1F07C0010842297E542108633EC84210F8000) z)) (n 0x1F07C0010BE221084294A54210884210F8842 (n 0x1F07C001085F213E4297E54210884210F8000 (f 0x1F07C0010842297E54210884210F8000F93E4) z) (n 0x1F07C0010BE221084297E54210884210F8000 (f 0x1F07C0010BE221084294A54210887E10F8000) z)))))

theorem d_8_8_9 : Dead 20 G 8 8 t_8_8_9 := u_8_8 _ (by decide +kernel)

def t_8_8_10 : BinaryTree ℕ := (n 0x1F07C002108442108842108C631F8842F8BE2 (n 0x1F07C0010BE2213E442108842108C631F8000 (n 0x1F07C0010BE2210844210887E108C631F8000 (n 0x1F07C0010BE22108442108842108C631F8842 (n 0x1F07C0010BE221084421084A52984210F8842 (f 0x1F07C0010BE2210842FCA54210884210F8000) (f 0x1F07C0010BE221084421084A52987E10F8000)) (n 0x1F07C0010BE22108442108842108FE31F8000 (f 0x1F07C0010BE22108442108842108C7F1F8000) z)) (n 0x1F07C0010BE2213E4294A54210884210F8000 (n 0x1F07C0010BE221084421088C631C6318F8000 (f 0x1F07C0010BE2210844210887E108FE31F8000) (f 0x1F07C0010BE2210844A5295294A84210F8000)) (n 0x1F07C0010BE2213E4421084A52984210F8000 (f 0x1F07C0010BE2213E4297E54210884210F8000) z))) (n 0x1F07C0021084213E44A5295294A84210F8000 (n 0x1F07C0010BE2421086318C6B5AD84210F8000 (n 0x1F07C0010BE2294A531BE64210884210F8000 (f 0x1F07C0010BE2294A5318C64210884210F8000) (f 0x1F07C0010BE2294A5421086318C84210F8000)) (n 0x1F07C0021084213E4421084A52984210F8842 (f 0x1F07C0010BE2421086318C842108C631F8000) z)) (n 0x1F07C0021084297E531BE64210884210F8000 (n 0x1F07C0021084294A54210884210F8842F8BE2 (f 0x1F07C0021084294A54210884210F83E0F8842) z) (n 0x1F07C0021084421084A52984210F8842F8BE2 (f 0x1F07C0021084297E54210884210F8000F8842) z)))) (n 0x1F07C00294A5318C64210884210F8000F83E0 (n 0x1F07C00213E4297E5421085294A84210F8000 (n 0x1F07C00213E4294A5421085294A84210F8000 (n 0x1F07C00213E4294A5318C64210884210F8000 (f 0x1F07C00210844A5295294A84210F8000F83E0) (f 0x1F07C00213E4294A531BE64210884210F8000)) (n 0x1F07C00213E4297E531BE64210884210F8000 (f 0x1F07C00213E4297E5318C64210884210F8000) z)) (n 0x1F07C00213E431BE642108842108C631F8000 (n 0x1F07C00213E431BE6421084A52984210F8000 (f 0x1F07C00213E4297E54210884210F8000F8842) z) (n 0x1F07C00294A5318C631BE64210884210F8000 (f 0x1F07C00294A5297E5318C64210884210F8000) z))) (n 0x1F0842110842210844210887E10F83E0FFE10 (n 0x1F084210FC2110BE2210844210887E10F8000 (n 0x1F083E00FC0010842210844210884210F8000 (f 0x1F07D000842110BE2210844210884210F8000) (f 0x1F083E00FC2110842210844210884210F8000)) (n 0x1F0842110842210844210887E10F83E0FFC00 (f 0x1F0842110842210844210887E10F83E0FA108) z)) (n 0x1F0842110842213E4421086318C87E10F8000 (n 0x1F0842110842213E427FE44210887E10F8000 (f 0x1F0842110842213E427C844210887E10F8000) z) (n 0x1F0842110842213E442108843F087E10F8000 (f 0x1F0842110842213E442108633EC87E10F8000) z)))))

theorem d_8_8_10 : Dead 20 G 8 8 t_8_8_10 := u_8_8 _ (by decide +kernel)

def t_8_8_11 : BinaryTree ℕ := (n 0x1F0842110BE2210844210887E10F8000FA108 (n 0x1F0842110BE22108427C844210887E10F8000 (n 0x1F0842110842213E44210887E10F8000F83E0 (n 0x1F0842110842213E44210887E10A7FF4F8000 (n 0x1F0842110842213E44210887E10A53F4F8000 (f 0x1F0842110842213E44210887E1087FF0F8000) (f 0x1F0842110842213E44210887E10A7E94F8000)) (n 0x1F0842110842213E44210887E10C7F18F8000 (f 0x1F0842110842213E44210887E10C6318F8000) z)) (n 0x1F0842110842213E44210887E10F8000FFE10 (n 0x1F0842110842213E44210887E10F8000FA108 (f 0x1F0842110842213E44210887E10F8000F93E4) (f 0x1F0842110842213E44210887E10F8000FFC00)) (n 0x1F0842110BE217C42210844210887E10F8000 (f 0x1F0842110842421086318C87E10F8000F83E0) z))) (n 0x1F0842110BE2210844210887E1097E52F8000 (n 0x1F0842110BE22108442108843F087E10F8000 (n 0x1F0842110BE221084421086318C87E10F8000 (f 0x1F0842110BE2210844210847D0887E10F8000) (f 0x1F0842110BE221084421088421087E10F8842)) (n 0x1F0842110BE2210844210887E108FE31F8000 (f 0x1F0842110BE2210844210887E1087FF0F8000) z)) (n 0x1F0842110BE2210844210887E10C7F18F8000 (n 0x1F0842110BE2210844210887E10C6318F8000 (f 0x1F0842110BE2210844210887E10A7E94F8000) z) (n 0x1F0842110BE2210844210887E10F8000F8BE2 (f 0x1F0842110BE2210844210887E10F8000F83E0) z)))) (n 0x1F087E10FC21210844210884210F8000F8842 (n 0x1F0842121084421088421087E10F8842F8BE2 (n 0x1F0842110BE2421086318C8421087E10F8000 (n 0x1F0842110BE2210844210887E10F8000FFE10 (f 0x1F0842110BE2210844210887E10F8000FFC00) (f 0x1F0842110BE2213E4421088421087E10F8000)) (n 0x1F0842121084421085294A87E10F8000F83E0 (f 0x1F0842121084213E4421085294A87E10F8000) z)) (n 0x1F087E10FC2110842421086318C84210F8000 (n 0x1F08421213E431BE6421088421087E10F8000 (f 0x1F08421210844210887E10F8000F83E0F8BE2) (f 0x1F087E10FC0010842210844210884210F8000)) (n 0x1F087E10FC2121084421085294A84210F8000 (f 0x1F087E10FC2121084318C64210884210F8000) z))) (n 0x1F087E110842421086318C8421087E10F8000 (n 0x1F087E110842210844210887E10F8000F83E0 (n 0x1F087E1108422108442108843F087E10F8000 (f 0x1F087E1108422108442108842108FE31F8000) (f 0x1F087E110842210844210887E10C6318F8000)) (n 0x1F087E110842213E4421088421087E10F8000 (f 0x1F087E110842210844210887E10F8000FC210) z)) (n 0x1F0FC0010842210844210884210F8000F83E0 (n 0x1F087E121084421088421087E10F8000F8842 (f 0x1F087E110BE221084421088421087E10F8000) z) (n 0x1F0FC211084221084213E44210887E10F8000 (f 0x1F0FC211084210BE2210844210887E10F8000) z)))))

theorem d_8_8_11 : Dead 20 G 8 8 t_8_8_11 := u_8_8 _ (by decide +kernel)

def t_8_8_12 : BinaryTree ℕ := (n 0x210003E007C001084221084421088C631F8000 (n 0x1F0FC2121084213E4421085294A84210F8000 (n 0x1F0FC2110842213E44210884210F8000FFC00 (n 0x1F0FC2110842213E427C844210884210F8000 (n 0x1F0FC2110842210844210884210F83E0FFC00 (f 0x1F0FC211084221084297E54210884210F8000) (f 0x1F0FC2110842210844210887E10F8000F83E0)) (n 0x1F0FC2110842213E44210884210F8000F9084 (f 0x1F0FC2110842213E4421086318C84210F8000) z)) (n 0x1F0FC2110BE221084421088421087E10F8000 (n 0x1F0FC2110BE22108427C844210884210F8000 (f 0x1F0FC2110BE217C42210844210884210F8000) (f 0x1F0FC2110BE2210844210847D0884210F8000)) (n 0x1F0FC2110BE2210844210884210F8000FFC00 (f 0x1F0FC2110BE2210844210884210F8000F8842) z))) (n 0x1F10842210844210887E108FE31F8000F83E0 (n 0x1F0FC21210844210884210F8000F8842F8BE2 (n 0x1F0FC2121084318C64210884210F8000F83E0 (f 0x1F0FC2121084213E44210884210F8000F8842) (f 0x1F0FC21210844210884210F8000F83E0F8842)) (n 0x1F1084221084213E44210887E108FE31F8000 (f 0x1F1084210BE2210844210887E108FE31F8000) z)) (n 0x100003E007C00084211085F6318C84210F8000 (n 0x1F10BE221084421088421087E108FE31F8000 (f 0x1F10842213E4297E5421088421087E10F8000) z) (n 0x10007C000842110BFF210844210884210F8000 (f 0x100003FF07C0008421108426318C84210F8000) z)))) (n 0x3E0003FF10842210844210887E108C631F8000 (n 0x3E0003FF07C0010842210844A10884210F8000 (n 0x3E0003FF07C0008421218844210884210F8000 (n 0x3E0003FF07C0008421210844210887E10F8842 (f 0x30007C00084211085F210844210884210F8000) (f 0x3E0003FF07C0008421210844290884210F8000)) (n 0x3E0003FF07C001084221084421088C210F8000 (f 0x3E0003FF07C000FC21210844210884210F8842) z)) (n 0x3E0003FF08421210844210887E10F8000F8842 (n 0x3E0003FF07C00210844A5295294A84210F8000 (f 0x3E0003FF07C0010842290844210884210F8000) (f 0x3E0003FF07C00294A5318C64210884210F8000)) (n 0x3E0003FF0FC21210844210884210F8000F8842 (f 0x3E0003FF0FC2110842210844210887E10F8000) z))) (n 0x3E00080007C00210844211F4A53F84210F8000 (n 0x3E00080007C00084214211F6319F84210F8000 (n 0x3E00080007C0008421210844210884210F8010 (f 0x3E0003FF10842210844210887E108FE31F8000) (f 0x3E00080007C00084212109F4211F84210F8000)) (n 0x3E00080007C000843F2109F4210884210F8000 (f 0x3E00080007C000843F210844211F84210F8000) z)) (n 0x3E00080007C002109F42108842108C631F8000 (n 0x3E00080007C002109F294BF4210884210F8000 (f 0x3E00080007C002109F294A54210884210F8000) z) (n 0x3E00080008421210844211F8421087E10F8000 (f 0x3E00080008421210844210884210F801FFFC00) z)))))

theorem d_8_8_12 : Dead 20 G 8 8 t_8_8_12 := u_8_8 _ (by decide +kernel)

def t_8_8_13 : BinaryTree ℕ := (n 0x3E00081F07C0021084294A54210884210F8000 (n 0x3E00081F07C0008421210844211F84210F8000 (n 0x3E0008100842121084421088421087E10F8000 (n 0x3E0008000843F21084421088421087E10F8000 (n 0x3E000800084212109F4210884210F8000FFC00 (f 0x3E000800084212109F421088421087E10F8000) (f 0x3E0008000843F0FC21210844210884210F8000)) (n 0x3E00081007C0008421210844210887E10F8000 (f 0x3E00081007C0008421210844210884210F8000) z)) (n 0x3E00081F07C0008421210844210884210F8842 (n 0x3E00081F07C0008421210844210884210F8000 (f 0x3E00081F07C0008000210844210884210F8000) (f 0x3E00081F07C0008421210844210884210F8800)) (n 0x3E00081F07C0008421210844210887E10F8000 (f 0x3E00081F07C0008421210844210884A10F8000) z))) (n 0x3E00081F07C0008421421086318C84210F8000 (n 0x3E00081F07C0008421213E44210884210F8000 (n 0x3E00081F07C0008421210844291F84210F8000 (f 0x3E00081F07C0008421210844290884210F8000) (f 0x3E00081F07C00084212109F4210884210F8000)) (n 0x3E00081F07C00084212189F4210884210F8000 (f 0x3E00081F07C0008421218844210884210F8000) z)) (n 0x3E00081F07C0008C21210844210884210F8000 (n 0x3E00081F07C00087E1210844210884210F8000 (f 0x3E00081F07C000843F210844210884210F8000) z) (n 0x3E00081F07C000FC21210844210884210F8000 (f 0x3E00081F07C0008C3F210844210884210F8000) z)))) (n 0x3E007C0008000108424211F6319F84210F8000 (n 0x3E00100007C001085F294A54210884210F8000 (n 0x3E00081F08421210844210884210F8000FFC00 (n 0x3E00081F07C002108442108842108C631F8000 (f 0x3E00081F07C0021084421084A52984210F8000) (f 0x3E00081F0842121084421088421087E10F8000)) (n 0x3E000BFF07C0008421210844210884210F8000 (f 0x3E00085F07C0008421210844210884210F8000) z)) (n 0x3E00281F07C0008421210844210884210F8000 (n 0x3E00181F07C0008421210844210884210F8000 (f 0x3E00101F07C0010842294A54210884210F8000) z) (n 0x3E007C0008000108422109F4211F84210F8000 (f 0x3E007C000800010842210844210884210F8010) z))) (n 0x3E007C00080001085F210844211F84210F8000 (n 0x3E007C00080001085F210844210884210F8842 (n 0x3E007C00080001085F210844210884210F8000 (f 0x3E007C000800010852210844210884210F8000) (f 0x3E007C00080001085F210844210884210F8421)) (n 0x3E007C00080001085F21084421088C210F8000 (f 0x3E007C00080001085F210844210887E10F8000) z)) (n 0x3E007C00080001085F213E44210884210F8000 (n 0x3E007C00080001085F2109F4210884210F8000 (f 0x3E007C00080001085F210844A10884210F8000) z) (n 0x3E007C00080001085F421086318C84210F8000 (f 0x3E007C00080001085F290844210884210F8000) z)))))

theorem d_8_8_13 : Dead 20 G 8 8 t_8_8_13 := u_8_8 _ (by decide +kernel)

def t_8_8_14 : BinaryTree ℕ := (n 0x3E007C00084210843F218844210884210F8000 (n 0x3E007C000801F10842210844211F84210F8000 (n 0x3E007C0008000210844211F5295F84210F8000 (n 0x3E007C000800021084421085295F84210F8000 (n 0x3E007C00080001885F210844210884210F8000 (f 0x3E007C000800010BFF210844210884210F8000) (f 0x3E007C000800021084318DF4210884210F8000)) (n 0x3E007C0008000210844210884210F8842F885F (f 0x3E007C0008000210844210884210F8000F885F) z)) (n 0x3E007C0008001210844210884210F8842F885F (n 0x3E007C00080011085F210844210884210F8000 (f 0x3E007C00080002109F318DF4210884210F8000) (f 0x3E007C0008001210844210884210F8000F885F)) (n 0x3E007C000801F1084221084421088C210F8000 (f 0x3E007C000801010842210844210884210F8000) z))) (n 0x3E007C000801F1885F210844210884210F8000 (n 0x3E007C000801F10842290844210884210F8000 (n 0x3E007C000801F10842210844A11F84210F8000 (f 0x3E007C000801F10842210844A10884210F8000) (f 0x3E007C000801F108422109F4210884210F8000)) (n 0x3E007C000801F1085F210844210884210F8000 (f 0x3E007C000801F108422909F4210884210F8000) z)) (n 0x3E007C00083E01085F210844210884210F8000 (n 0x3E007C00080201085F210844210884210F8000 (f 0x3E007C000801F210844210884210F8000F8842) z) (n 0x3E007C00084210843F210844290884210F8000 (f 0x3E007C00084001085F210844210884210F8000) z)))) (n 0x3E007C000842110842210944211F84210F8000 (n 0x3E007C00084211084221084421088421FF8010 (n 0x3E007C000842110842210844210884210F8012 (n 0x3E007C000842110842210844210880210F8000 (f 0x3E007C00084211081F210844210884210F8000) (f 0x3E007C000842110842210844210884210F8010)) (n 0x3E007C000842110842210844210884210F8852 (f 0x3E007C000842110842210844210884210F8210) z)) (n 0x3E007C000842110842210844211F84210F8010 (n 0x3E007C0008421108422108442108C6318F8010 (f 0x3E007C000842110842210844210887E10F8010) (f 0x3E007C000842110842210844211884210F8010)) (n 0x3E007C000842110842210944211884210F8000 (f 0x3E007C000842110842210944210884210F8010) z))) (n 0x3E007C000842110842213E44210884210F8010 (n 0x3E007C0008421108422109F4211F87E10F8000 (n 0x3E007C0008421108422109F42108A4210F8000 (f 0x3E007C0008421108422109F4210884210F8010) (f 0x3E007C0008421108422109F4211884210F8000)) (n 0x3E007C0008421108422109F84210C2108F8000 (f 0x3E007C0008421108422109F6210884210F8000) z)) (n 0x3E007C0008421108424210884210A1094F8000 (n 0x3E007C000842110842421086318C84210F8010 (f 0x3E007C000842110842213FF4211F84210F8000) z) (n 0x3E007C000842110842421186319C84210F8000 (f 0x3E007C0008421108424210884210A109FF8000) z)))))

theorem d_8_8_14 : Dead 20 G 8 8 t_8_8_14 := u_8_8 _ (by decide +kernel)

def t_8_8_15 : BinaryTree ℕ := (n 0x3E007C00084211085F210844210884210F8000 (n 0x3E007C000842110852210844210884210F8852 (n 0x3E007C0008421108426319F84210C6318F8000 (n 0x3E007C0008421108424211F633FF84210F8000 (n 0x3E007C0008421108424211F6319F87E10F8000 (f 0x3E007C0008421108424211F6319F84210F8000) (f 0x3E007C0008421108424211F633EC84210F8000)) (n 0x3E007C0008421108425295F6319F84210F8000 (f 0x3E007C0008421108424A53F6319F84210F8000) z)) (n 0x3E007C000842110852210844210884210F8000 (n 0x3E007C0008421108426319F84210F8000FA108 (f 0x3E007C0008421108426319F84210C631FF8000) (f 0x3E007C0008421108426319F84210F8000FA11F)) (n 0x3E007C000842110852210844210884210F8842 (f 0x3E007C000842110852210844210884210F8010) z))) (n 0x3E007C000842110852213E44210884210F8000 (n 0x3E007C000842110852210844211F84210F8000 (n 0x3E007C0008421108522108442108C6318F8000 (f 0x3E007C000842110852210844210887E10F8000) (f 0x3E007C000842110852210844211884210F8000)) (n 0x3E007C0008421108522109F4210884210F8000 (f 0x3E007C000842110852210944210884210F8000) z)) (n 0x3E007C000842110856210844210884210F8000 (n 0x3E007C000842110853210844210884210F8000 (f 0x3E007C000842110852421086318C84210F8000) z) (n 0x3E007C00084211085F210004210884210F8000 (f 0x3E007C00084211085A210844210884210F8000) z)))) (n 0x3E007C00084211085F210844210887E10F8842 (n 0x3E007C00084211085F210844210884210F9000 (n 0x3E007C00084211085F210844210884210F8100 (n 0x3E007C00084211085F210844210884210F8010 (f 0x3E007C00084211085F210844210884210F8002) (f 0x3E007C00084211085F210844210884210F8040)) (n 0x3E007C00084211085F210844210884210F8800 (f 0x3E007C00084211085F210844210884210F8200) z)) (n 0x3E007C00084211085F210844210884A10F8000 (n 0x3E007C00084211085F210844210884310F8000 (f 0x3E007C00084211085F210844210884210FA000) (f 0x3E007C00084211085F210844210884610F8000)) (n 0x3E007C00084211085F210844210886210F8000 (f 0x3E007C00084211085F210844210885210F8000) z))) (n 0x3E007C00084211085F210844211884210F8000 (n 0x3E007C00084211085F210844210984210F8000 (n 0x3E007C00084211085F2108442108A4210F8000 (f 0x3E007C00084211085F21084421088C210F8000) (f 0x3E007C00084211085F2108442108C4210F8000)) (n 0x3E007C00084211085F210844210C84210F8000 (f 0x3E007C00084211085F210844210A84210F8000) z)) (n 0x3E007C00084211085F210844290884210F8000 (n 0x3E007C00084211085F210844230884210F8000 (f 0x3E007C00084211085F210844211F87E10F8000) z) (n 0x3E007C00084211085F210844A10884210F8000 (f 0x3E007C00084211085F210844310884210F8000) z)))))

theorem d_8_8_15 : Dead 20 G 8 8 t_8_8_15 := u_8_8 _ (by decide +kernel)

def t_8_8_16 : BinaryTree ℕ := (n 0x3E007C00084211085F47D086318C84210F8000 (n 0x3E007C00084211085F213E44211F84210F8000 (n 0x3E007C00084211085F2109F4210887E10F8000 (n 0x3E007C00084211085F210864210884210F8000 (n 0x3E007C00084211085F2108484210C2108F8000 (f 0x3E007C00084211085F210846210884210F8000) (f 0x3E007C00084211085F210854210884210F8000)) (n 0x3E007C00084211085F210944210884210F8000 (f 0x3E007C00084211085F2108C4210884210F8000) z)) (n 0x3E007C00084211085F211844210884210F8000 (n 0x3E007C00084211085F210A44210884210F8000 (f 0x3E007C00084211085F2109F4211F84210F8000) (f 0x3E007C00084211085F210C44210884210F8000)) (n 0x3E007C00084211085F213E44210887E10F8000 (f 0x3E007C00084211085F212844210884210F8000) z))) (n 0x3E007C00084211085F421086318C87E10F8000 (n 0x3E007C00084211085F290844210884210F8000 (n 0x3E007C00084211085F218844210884210F8000 (f 0x3E007C00084211085F213FF4210884210F8000) (f 0x3E007C00084211085F230844210884210F8000)) (n 0x3E007C00084211085F421086318C84210F8842 (f 0x3E007C00084211085F421086108484210F8000) z)) (n 0x3E007C00084211085F4210884210A1084F8000 (n 0x3E007C00084211085F42108633EC84210F8000 (f 0x3E007C00084211085F421086319F84210F8000) z) (n 0x3E007C00084211085F4211F6319F84210F8000 (f 0x3E007C00084211085F4211F6318C84210F8000) z)))) (n 0x3E007C000842110BE24211F6318C84210F8000 (n 0x3E007C0008421108DF210844210884210F8000 (n 0x3E007C00084211085F6318C84210C6318F8000 (n 0x3E007C00084211085F5294A6318C84210F8000 (f 0x3E007C00084211085F4A5296318C84210F8000) (f 0x3E007C00084211085F5295F6318C84210F8000)) (n 0x3E007C00084211087F210844210884210F8000 (f 0x3E007C00084211085F6318C84210F8000FA108) z)) (n 0x3E007C000842110A5F210844210884210F8000 (n 0x3E007C000842110A52210844210884210F8000 (f 0x3E007C00084211095F210844210884210F8000) z) (n 0x3E007C000842110BE22109F4211F84210F8000 (f 0x3E007C000842110BE2210844210884210F8010) z))) (n 0x3E007C000842110BFF2109F4210884210F8000 (n 0x3E007C000842110BFF210844210884210F8842 (n 0x3E007C000842110BF2210844210884210F8000 (f 0x3E007C000842110BE24211F6319F84210F8000) (f 0x3E007C000842110BFF210844210884210F8000)) (n 0x3E007C000842110BFF210844211F84210F8000 (f 0x3E007C000842110BFF210844210887E10F8000) z)) (n 0x3E007C000842110BFF421086318C84210F8000 (n 0x3E007C000842110BFF213FF4210884210F8000 (f 0x3E007C000842110BFF213E44210884210F8000) z) (n 0x3E007C00084211285F210844210884210F8000 (f 0x3E007C00084211185F210844210884210F8000) z)))))

theorem d_8_8_16 : Dead 20 G 8 8 t_8_8_16 := u_8_8 _ (by decide +kernel)

def t_8_8_17 : BinaryTree ℕ := (n 0x3E007C0008421210844210884210F8000F881F (n 0x3E007C000842121084421084211F87E10F8842 (n 0x3E007C000842121084318C64210884210F8010 (n 0x3E007C0008421210842109F4290884210F8000 (n 0x3E007C000842120000318DF4210884210F8000 (f 0x3E007C00084211885F210844210884210F8000) (f 0x3E007C0008421210842109F4210887E10F8842)) (n 0x3E007C0008421210843085F4210884210F8000 (f 0x3E007C0008421210842189F4210884210F8000) z)) (n 0x3E007C000842121084318DF4210887E10F8000 (n 0x3E007C000842121084318DF4210884210F8000 (f 0x3E007C000842121084318D64210884210F8000) (f 0x3E007C000842121084318DF4210884210F8842)) (n 0x3E007C00084212108431BFF4210884210F8000 (f 0x3E007C000842121084318DF4211F84210F8000) z))) (n 0x3E007C000842121084421085295F87E10F8000 (n 0x3E007C000842121084421085295A84210F8000 (n 0x3E007C000842121084421085085F84210F8000 (f 0x3E007C000842121084421084291F84210F8000) (f 0x3E007C000842121084421085294A84210F8010)) (n 0x3E007C000842121084421085295F84210F8842 (f 0x3E007C000842121084421085295F84210F8000) z)) (n 0x3E007C00084212108442108739DF84210F8000 (n 0x3E007C000842121084421086319F84210F8842 (f 0x3E007C0008421210844210852BFF84210F8000) z) (n 0x3E007C00084212108442108842109085FF8000 (f 0x3E007C000842121084421088421090852F8000) z)))) (n 0x3E007C0008421210844210884210F885FF8BE2 (n 0x3E007C0008421210844210884210F8010F8852 (n 0x3E007C0008421210844210884210F8000F98DF (n 0x3E007C0008421210844210884210F8000F885F (f 0x3E007C0008421210844210884210F8000F8852) (f 0x3E007C0008421210844210884210F8000F8BFF)) (n 0x3E007C0008421210844210884210F8010F8842 (f 0x3E007C0008421210844210884210F8000FA95F) z)) (n 0x3E007C0008421210844210884210F8842F8BFF (n 0x3E007C0008421210844210884210F8842F8852 (f 0x3E007C0008421210844210884210F8800F881F) (f 0x3E007C0008421210844210884210F8842F885F)) (n 0x3E007C0008421210844210884210F8842FA95F (f 0x3E007C0008421210844210884210F8842F98DF) z))) (n 0x3E007C0008421210844210887E10F8842F885F (n 0x3E007C0008421210844210884210F885FFFC42 (n 0x3E007C0008421210844210884210F885FFCA52 (f 0x3E007C0008421210844210884210F885FFC210) (f 0x3E007C0008421210844210884210F885FFFC00)) (n 0x3E007C0008421210844210887E10F801FF8842 (f 0x3E007C0008421210844210887E10F8000F885F) z)) (n 0x3E007C0008421210844211F4291F84210F8000 (n 0x3E007C0008421210844211F4290884210F8000 (f 0x3E007C000842121084421185295A84210F8000) z) (n 0x3E007C0008421210844211F5295F84210F8000 (f 0x3E007C0008421210844211F47D0884210F8842) z)))))

theorem d_8_8_17 : Dead 20 G 8 8 t_8_8_17 := u_8_8 _ (by decide +kernel)

def t_8_8_18 : BinaryTree ℕ := (n 0x3E007C00084212109F421085295F84210F8000 (n 0x3E007C0008421210845295F6319F84210F8000 (n 0x3E007C0008421210844211F84210F8842FA108 (n 0x3E007C0008421210844211F84210F8000F885F (n 0x3E007C0008421210844211F52BFF84210F8000 (f 0x3E007C0008421210844211F5295F87E10F8000) (f 0x3E007C0008421210844211F739DF84210F8000)) (n 0x3E007C0008421210844211F84210F8000FA95F (f 0x3E007C0008421210844211F84210F8000F8BE2) z)) (n 0x3E007C00084212108447D085295F84210F8000 (n 0x3E007C000842121084429084291F84210F8000 (f 0x3E007C0008421210844211F84210F8842FC210) (f 0x3E007C0008421210844290884210F8000F801F)) (n 0x3E007C0008421210844A53F5295F84210F8000 (f 0x3E007C00084212108447D1F5295F84210F8000) z))) (n 0x3E007C00084212109F27C844210884210F8842 (n 0x3E007C0008421210944210884210F8000F8842 (n 0x3E007C0008421210845295F84210C631FF8000 (f 0x3E007C0008421210845295F84210C6318F8000) (f 0x3E007C000842121094318D64210884210F8000)) (n 0x3E007C00084212109F2189F4210884210F8000 (f 0x3E007C00084212109F218844210884210F8000) z)) (n 0x3E007C00084212109F318DF4210887E10F8000 (n 0x3E007C00084212109F318DF4210884210F8000 (f 0x3E007C00084212109F318C64211F84210F8000) z) (n 0x3E007C00084212109F31BFF4210884210F8000 (f 0x3E007C00084212109F318DF4211F84210F8000) z)))) (n 0x3E007C00084212109F4211F5295F84210F8000 (n 0x3E007C00084212109F4210884210F8000FA94A (n 0x3E007C00084212109F4210884210F8000F8BE2 (n 0x3E007C00084212109F42108739DF84210F8000 (f 0x3E007C00084212109F421086318C84210F8842) (f 0x3E007C00084212109F4210884210F8000F885F)) (n 0x3E007C00084212109F4210884210F8000F98DF (f 0x3E007C00084212109F4210884210F8000F98C6) z)) (n 0x3E007C00084212109F4210884210F8842FFC00 (n 0x3E007C00084212109F4210884210F8842FC210 (f 0x3E007C00084212109F4210884210F8842F9084) z) (n 0x3E007C00084212109F4211F5294A84210F8000 (f 0x3E007C00084212109F4210887E10F8000F8842) z))) (n 0x3E007C0008421213E4421085295F84210F8000 (n 0x3E007C00084212109F5294A84210C6318F8000 (n 0x3E007C00084212109F5294A6318C84210F8000 (f 0x3E007C00084212109F4211F84210F8000F8842) (f 0x3E007C00084212109F5294A6319F84210F8000)) (n 0x3E007C0008421213E431BFF4210884210F8000 (f 0x3E007C0008421213E4318DF4210884210F8000) z)) (n 0x3E007C0008421213E44211F84210F8000F8842 (n 0x3E007C0008421213E44211F5295F84210F8000 (f 0x3E007C0008421213E44210884210F8000F885F) z) (n 0x3E007C0008421213FF31BFF4210884210F8000 (f 0x3E007C0008421213FF318DF4210884210F8000) z)))))

theorem d_8_8_18 : Dead 20 G 8 8 t_8_8_18 := u_8_8 _ (by decide +kernel)

def t_8_8_19 : BinaryTree ℕ := (n 0x3E007C00084214211F6319F84210F8000F8842 (n 0x3E007C0008421421085295F6318C84210F8000 (n 0x3E007C0008421294A5318DF4210884210F8000 (n 0x3E007C0008421218844210884210F8000F801F (n 0x3E007C0008421218842189F4210884210F8000 (f 0x3E007C0008421213FF4210884210F8000F8842) (f 0x3E007C000842121884421084211F84210F8000)) (n 0x3E007C000842127C9F318DF4210884210F8000 (f 0x3E007C000842127C84318DF4210884210F8000) z)) (n 0x3E007C0008421318DF421086319F84210F8000 (n 0x3E007C0008421318C64211F6319F84210F8000 (f 0x3E007C0008421294BF318DF4210884210F8000) (f 0x3E007C0008421318DF421086318C84210F8000)) (n 0x3E007C0008421318DF4210884210A529FF8000 (f 0x3E007C0008421318DF4210884210A5294F8000) z))) (n 0x3E007C0008421421086319F84210F8000F8842 (n 0x3E007C0008421421086318C84210F8000F885F (n 0x3E007C0008421421086318C6319F84210F8842 (f 0x3E007C0008421421085295F6319F84210F8000) (f 0x3E007C0008421421086318C739DF84210F8000)) (n 0x3E007C0008421421086319F739DF84210F8000 (f 0x3E007C0008421421086318C84210F8842F885F) z)) (n 0x3E007C00084214211F5295F6318C84210F8000 (n 0x3E007C00084214211F5294A6319F84210F8000 (f 0x3E007C00084214211F5294A6318C84210F8000) z) (n 0x3E007C00084214211F6319F739DF84210F8000 (f 0x3E007C00084214211F5295F6319F84210F8000) z)))) (n 0x3E007C000843F0FC21210844210884210F8842 (n 0x3E007C000843110842210844211884210F8000 (n 0x3E007C00084251085F210844210884210F8000 (n 0x3E007C00084215294A6318C6319F84210F8000 (f 0x3E007C00084215294A5295F6318C84210F8000) (f 0x3E007C00084231085F210844210884210F8000)) (n 0x3E007C000843110842210844210884210F8010 (f 0x3E007C00084291085F210844210884210F8000) z)) (n 0x3E007C000843110852210844210884210F8000 (n 0x3E007C000843110842210944210884210F8000 (f 0x3E007C000843110842210844211F84210F8000) (f 0x3E007C0008431108422109F4210884210F8000)) (n 0x3E007C0008431210844210884210F8000F8842 (f 0x3E007C00084311085F210844210884210F8000) z))) (n 0x3E007C000843F108422109F4211F84210F8000 (n 0x3E007C000843F10842210844A10884210F8000 (n 0x3E007C000843F1084221084421088C210F8000 (f 0x3E007C000843F10842210844210884210F8010) (f 0x3E007C000843F10842210844211884210F8000)) (n 0x3E007C000843F10842210944210884210F8000 (f 0x3E007C000843F108422108484210C2108F8000) z)) (n 0x3E007C000843F10842290844210884210F8000 (n 0x3E007C000843F10842213FF4210884210F8000 (f 0x3E007C000843F10842213E44211F84210F8000) z) (n 0x3E007C000843F108424210884210A1084F8000 (f 0x3E007C000843F10842421086319F84210F8000) z)))))

theorem d_8_8_19 : Dead 20 G 8 8 t_8_8_19 := u_8_8 _ (by decide +kernel)

def t_8_8_20 : BinaryTree ℕ := (n 0x3E007C000843F210844210884210F8842FA108 (n 0x3E007C000843F10BE22109F4210884210F8000 (n 0x3E007C000843F10852210844210884210F8000 (n 0x3E007C000843F108424A53F6318C84210F8000 (n 0x3E007C000843F108424211F6319F84210F8000 (f 0x3E007C000843F108424211F6318C84210F8000) (f 0x3E007C000843F108424A5296318C84210F8000)) (n 0x3E007C000843F108426318C84210F8000FA108 (f 0x3E007C000843F108426318C84210C6318F8000) z)) (n 0x3E007C000843F1085F213E44210884210F8000 (n 0x3E007C000843F1085F210844211F84210F8000 (f 0x3E007C000843F1085F210844210887E10F8000) (f 0x3E007C000843F1085F2109F4210884210F8000)) (n 0x3E007C000843F10BE2210844211F84210F8000 (f 0x3E007C000843F1085F421086318C84210F8000) z))) (n 0x3E007C000843F210844210884210F8000F885F (n 0x3E007C000843F21084421085295F84210F8000 (n 0x3E007C000843F21084318C64211F84210F8000 (f 0x3E007C000843F10BFF210844210884210F8000) (f 0x3E007C000843F21084318DF4210884210F8000)) (n 0x3E007C000843F210844210884210F8000F8800 (f 0x3E007C000843F21084421088421090842F8000) z)) (n 0x3E007C000843F210844210884210F8000FA94A (n 0x3E007C000843F210844210884210F8000F98C6 (f 0x3E007C000843F210844210884210F8000F8BE2) z) (n 0x3E007C000843F210844210884210F8842F9084 (f 0x3E007C000843F210844210884210F8421F8842) z)))) (n 0x3E007C000843F294BF318C64210884210F8000 (n 0x3E007C000843F210845294A84210C6318F8000 (n 0x3E007C000843F210844211F84210F8000F8842 (n 0x3E007C000843F210844211F5294A84210F8000 (f 0x3E007C000843F210844210884210F8842FC210) (f 0x3E007C000843F210844211F5295F84210F8000)) (n 0x3E007C000843F210844A53F5294A84210F8000 (f 0x3E007C000843F210844A5295294A84210F8000) z)) (n 0x3E007C000843F2109F4210884210F8000F8842 (n 0x3E007C000843F2109F318DF4210884210F8000 (f 0x3E007C000843F2109F318C64210884210F8000) (f 0x3E007C000843F2109F421085294A84210F8000)) (n 0x3E007C000843F294A5318C64210884210F8000 (f 0x3E007C000843F213E44210884210F8000F8842) z))) (n 0x3E007C00087E110842210844210884210F8010 (n 0x3E007C00084A11085F210844210884210F8000 (n 0x3E007C000843F421086318C84210F8000F8842 (f 0x3E007C000843F318C64210884210A5294F8000) (f 0x3E007C00084611085F210844210884210F8000)) (n 0x3E007C00086211085F210844210884210F8000 (f 0x3E007C00085211085F210844210884210F8000) z)) (n 0x3E007C00087E1108424211F6319F84210F8000 (n 0x3E007C00087E1108424211F6318C84210F8000 (f 0x3E007C00087E1108422109F4211F84210F8000) z) (n 0x3E007C00087E11085F210844210887E10F8000 (f 0x3E007C00087E110852210844210884210F8000) z)))))

theorem d_8_8_20 : Dead 20 G 8 8 t_8_8_20 := u_8_8 _ (by decide +kernel)

def t_8_8_21 : BinaryTree ℕ := (n 0x3E007C000FC2110852210844210884210F8000 (n 0x3E007C00087FF108422109F4210884210F8000 (n 0x3E007C00087E121084421085295F84210F8000 (n 0x3E007C00087E11085F421086318C84210F8000 (n 0x3E007C00087E11085F2109F4210884210F8000 (f 0x3E007C00087E11085F210844211F84210F8000) (f 0x3E007C00087E11085F213E44210884210F8000)) (n 0x3E007C00087E121084318DF4210884210F8000 (f 0x3E007C00087E110BFF210844210884210F8000) z)) (n 0x3E007C00087E12109F318DF4210884210F8000 (n 0x3E007C00087E1210844211F5295F84210F8000 (f 0x3E007C00087E1210844210884210F8000F885F) (f 0x3E007C00087E1210844211F84210F8000F8842)) (n 0x3E007C00087FF10842210844211F84210F8000 (f 0x3E007C00087E12109F4210884210F8000F8842) z))) (n 0x3E007C000A4211085F210844210884210F8000 (n 0x3E007C00087FF210844210884210F8000F8842 (n 0x3E007C00087FF1085F210844210884210F8000 (f 0x3E007C00087FF10842213FF4210884210F8000) (f 0x3E007C00087FF10BFF210844210884210F8000)) (n 0x3E007C00094211085F210844210884210F8000 (f 0x3E007C0008C211085F210844210884210F8000) z)) (n 0x3E007C000FC2110842210844210884210F8010 (n 0x3E007C000FC001085F210844210884210F8000 (f 0x3E007C000C4211085F210844210884210F8000) z) (n 0x3E007C000FC21108424211F6319F84210F8000 (f 0x3E007C000FC21108422109F4211F84210F8000) z)))) (n 0x3E007C000FC21210844210884210F801FF8842 (n 0x3E007C000FC2110BFF210844210884210F8000 (n 0x3E007C000FC211085F2109F4210884210F8000 (n 0x3E007C000FC211085F210844210887E10F8000 (f 0x3E007C000FC211085F210844210884210F8842) (f 0x3E007C000FC211085F210844211F84210F8000)) (n 0x3E007C000FC211085F421086318C84210F8000 (f 0x3E007C000FC211085F213E44210884210F8000) z)) (n 0x3E007C000FC2121084421084211F84210F8842 (n 0x3E007C000FC2121084318DF4210884210F8000 (f 0x3E007C000FC21210842109F4210884210F8842) z) (n 0x3E007C000FC21210844210884210F8000F885F (f 0x3E007C000FC2121084421085295F84210F8000) z))) (n 0x3E007C00108421085F21084421088C210F8000 (n 0x3E007C000FC212109F4210884210F8000F8842 (n 0x3E007C000FC21210844211F5295F84210F8000 (f 0x3E007C000FC21210844210884210F8842F885F) (f 0x3E007C000FC212109F318DF4210884210F8000)) (n 0x3E007C000FFE11085F210844210884210F8000 (f 0x3E007C000FC3F1085F210844210884210F8000) z)) (n 0x3E007C0010842210842109F421088C210F8000 (n 0x3E007C00108421085F290844210884210F8000 (f 0x3E007C00108421085F210844A10884210F8000) z) (n 0x3E007C001084221084294A54210884210F8010 (f 0x3E007C0010842210842109F4A10884210F8000) z)))))

theorem d_8_8_21 : Dead 20 G 8 8 t_8_8_21 := u_8_8 _ (by decide +kernel)

def t_8_8_22 : BinaryTree ℕ := (n 0x3E007C0010842210844A53F84210F8000FA11F (n 0x3E007C0010842210844211F4A53F84210F8000 (n 0x3E007C00108422108442108842108843FF8000 (n 0x3E007C001084221084421088421088011F8000 (n 0x3E007C001084221084421084211F8C210F8000 (f 0x3E007C001084221084294BF4211F84210F8000) (f 0x3E007C001084221084421084A52984210F8010)) (n 0x3E007C001084221084421088421088431F8000 (f 0x3E007C00108422108442108842108801FF8000) z)) (n 0x3E007C00108422108442118842108C631F8000 (n 0x3E007C001084221084421088C210F8000F801F (f 0x3E007C00108422108442108842108C631F8010) (f 0x3E007C001084221084421184A53984210F8000)) (n 0x3E007C0010842210844211F4A11F84210F8000 (f 0x3E007C0010842210844211F4A10884210F8000) z))) (n 0x3E007C0010842210844A10984210F8000F801F (n 0x3E007C0010842210844211F8C631C6318F8000 (n 0x3E007C0010842210844211F6B5BF84210F8000 (f 0x3E007C0010842210844211F4A7FF84210F8000) (f 0x3E007C0010842210844211F842108C210F8000)) (n 0x3E007C0010842210844A10884210F8000F801F (f 0x3E007C0010842210844A1084A11F84210F8000) z)) (n 0x3E007C0010842210844A53F84210C6318F8000 (n 0x3E007C0010842210844A53F6319F84210F8000 (f 0x3E007C0010842210844A53F5295F84210F8000) z) (n 0x3E007C0010842210844A53F84210F8000FA108 (f 0x3E007C0010842210844A53F84210C631FF8000) z)))) (n 0x3E007C00108422109F294BF4211F84210F8000 (n 0x3E007C00108422109F290844210884210F8000 (n 0x3E007C00108422109542108842108C631F8000 (n 0x3E007C001084221094294B54210884210F8000 (f 0x3E007C001084221094294A54210884210F8000) (f 0x3E007C00108422109442108842108C631F8000)) (n 0x3E007C00108422109F284214210884210F8000 (f 0x3E007C00108422109F280004210884210F8000) z)) (n 0x3E007C00108422109F294A54211F84210F8000 (n 0x3E007C00108422109F294A54210884210F8842 (f 0x3E007C00108422109F2909F4210884210F8000) (f 0x3E007C00108422109F294A54210887E10F8000)) (n 0x3E007C00108422109F294BF4210887E10F8000 (f 0x3E007C00108422109F294BF4210884210F8000) z))) (n 0x3E007C00108422109F421086B5BF84210F8000 (n 0x3E007C00108422109F2FCBF4210884210F8000 (n 0x3E007C00108422109F297FF4210884210F8000 (f 0x3E007C00108422109F297E54210884210F8000) (f 0x3E007C00108422109F2FCA54210884210F8000)) (n 0x3E007C00108422109F421086B5AD84210F8000 (f 0x3E007C00108422109F421084A53F84210F8000) z)) (n 0x3E007C00108422109F42108842108C210F8000 (n 0x3E007C00108422109F421088421088421F8000 (f 0x3E007C00108422109F421088421088000F8000) z) (n 0x3E007C00108422109F42108842108C7F1F8000 (f 0x3E007C00108422109F42108842108C63FF8000) z)))))

theorem d_8_8_22 : Dead 20 G 8 8 t_8_8_22 := u_8_8 _ (by decide +kernel)

def t_8_8_23 : BinaryTree ℕ := (n 0x3E007C0010842294A5318DF4210884210F8000 (n 0x3E007C00108422109F4A52984210C6318F8000 (n 0x3E007C00108422109F421088C631A5294F8000 (n 0x3E007C00108422109F4210884210CE739F8000 (n 0x3E007C00108422109F4210884210AD6B5F8000 (f 0x3E007C00108422109F42108842108FE31F8000) (f 0x3E007C00108422109F4210884210AD6BFF8000)) (n 0x3E007C00108422109F4210887E108FE31F8000 (f 0x3E007C00108422109F4210887E108C631F8000) z)) (n 0x3E007C00108422109F4211F842108C631F8000 (n 0x3E007C00108422109F4211F4A52984210F8000 (f 0x3E007C00108422109F421088C631F8000FC210) (f 0x3E007C00108422109F4211F4A53F84210F8000)) (n 0x3E007C00108422109F4A5296319F84210F8000 (f 0x3E007C00108422109F4A5296318C84210F8000) z))) (n 0x3E007C0010842213FF297FF4210884210F8000 (n 0x3E007C0010842213FF294A54210884210F8000 (n 0x3E007C0010842213E44211F4A53F84210F8000 (f 0x3E007C00108422109F4A52984210F8000FA108) (f 0x3E007C0010842213E44211F842108C631F8000)) (n 0x3E007C0010842213FF297E54210884210F8000 (f 0x3E007C0010842213FF294BF4210884210F8000) z)) (n 0x3E007C001084229084421084211F84210F8000 (n 0x3E007C0010842290842909F4210884210F8000 (f 0x3E007C0010842213FF42108842108C631F8000) z) (n 0x3E007C0010842290854210884210F8000F801F (f 0x3E007C0010842290844210884210F8000F801F) z)))) (n 0x3E007C00108424211F4A5296318C84210F8000 (n 0x3E007C0010842294BF4210884210A529FF8000 (n 0x3E007C0010842294BF318DF4210884210F8000 (n 0x3E007C0010842294A54210884210F8000F909F (f 0x3E007C0010842294A5421086319F84210F8000) (f 0x3E007C0010842294A54211F6319F84210F8000)) (n 0x3E007C0010842294BF4210884210A5294F8000 (f 0x3E007C0010842294BF421086319F84210F8000) z)) (n 0x3E007C0010842421086319F6B5AD84210F8000 (n 0x3E007C0010842294BF4210884210F8000F909F (f 0x3E007C0010842294BF4210884210F8000F9084) (f 0x3E007C0010842421084A53F6319F84210F8000)) (n 0x3E007C0010842421086319F842108C631F8000 (f 0x3E007C0010842421086319F6B5BF84210F8000) z))) (n 0x3E007C00108424A5294A53F6318C84210F8000 (n 0x3E007C00108424211F6318C842108C631F8000 (n 0x3E007C00108424211F4A53F6318C84210F8000 (f 0x3E007C00108424211F4A5296319F84210F8000) (f 0x3E007C00108424211F4A53F6319F84210F8000)) (n 0x3E007C00108424211F6319F842108C631F8000 (f 0x3E007C00108424211F6319F6B5BF84210F8000) z)) (n 0x3E007C001085221084294A54210884210F8000 (n 0x3E007C00108424A5296318C84210F8000F801F (f 0x3E007C00108424A5296318C6319F84210F8000) z) (n 0x3E007C00108522108442108842108C631F8000 (f 0x3E007C001085221084421084A52984210F8000) z)))))

theorem d_8_8_23 : Dead 20 G 8 8 t_8_8_23 := u_8_8 _ (by decide +kernel)

def t_8_8_24 : BinaryTree ℕ := (n 0x3E007C001085F210844210884210AD6B5F8000 (n 0x3E007C001085F21084421084A52984210F8842 (n 0x3E007C001085F21084294A54211F84210F8000 (n 0x3E007C001085F21084290844210884210F8000 (n 0x3E007C001085F21084280004210884210F8000 (f 0x3E007C00108532108442108842108C631F8000) (f 0x3E007C001085F21084284214210884210F8000)) (n 0x3E007C001085F21084294A54210887E10F8000 (f 0x3E007C001085F21084294A54210884210F8842) z)) (n 0x3E007C001085F21084421084800084210F8000 (n 0x3E007C001085F21084297E54210884210F8000 (f 0x3E007C001085F21084294BF4210884210F8000) (f 0x3E007C001085F210842FCA54210884210F8000)) (n 0x3E007C001085F21084421084A10884210F8000 (f 0x3E007C001085F21084421084842184210F8000) z))) (n 0x3E007C001085F21084421088421088421F8000 (n 0x3E007C001085F21084421084FD2984210F8000 (n 0x3E007C001085F21084421084A53F84210F8000 (f 0x3E007C001085F21084421084A52987E10F8000) (f 0x3E007C001085F21084421084A7E984210F8000)) (n 0x3E007C001085F21084421088421088000F8000 (f 0x3E007C001085F21084421086B5AD84210F8000) z)) (n 0x3E007C001085F2108442108842108C63FF8000 (n 0x3E007C001085F2108442108842108C631F8842 (f 0x3E007C001085F2108442108842108C210F8000) z) (n 0x3E007C001085F2108442108842108FE31F8000 (f 0x3E007C001085F2108442108842108C7F1F8000) z)))) (n 0x3E007C001085F210844A5296318C84210F8000 (n 0x3E007C001085F21084421088C631F8000FC210 (n 0x3E007C001085F21084421088C63194A52F8000 (n 0x3E007C001085F210844210887E108C631F8000 (f 0x3E007C001085F210844210884210CE739F8000) (f 0x3E007C001085F210844210887E108FE31F8000)) (n 0x3E007C001085F21084421088C631C6318F8000 (f 0x3E007C001085F21084421088C631A5294F8000) z)) (n 0x3E007C001085F210844211F842108C631F8000 (n 0x3E007C001085F210844211F4A53F84210F8000 (f 0x3E007C001085F210844211F4A52984210F8000) z) (n 0x3E007C001085F210844A5295295F84210F8000 (f 0x3E007C001085F210844A5295294A84210F8000) z))) (n 0x3E007C001085F213E4294A54210884210F8000 (n 0x3E007C001085F2109F294BF4210884210F8000 (n 0x3E007C001085F210844A52984210F8000FA108 (f 0x3E007C001085F210844A52984210C6318F8000) (f 0x3E007C001085F2109F294A54210884210F8000)) (n 0x3E007C001085F2109F42108842108C631F8000 (f 0x3E007C001085F2109F421084A52984210F8000) z)) (n 0x3E007C001085F213E442108842108C631F8000 (n 0x3E007C001085F213E4421084A52984210F8000 (f 0x3E007C001085F213E4297E54210884210F8000) z) (n 0x3E007C001085F294A5318DF4210884210F8000 (f 0x3E007C001085F294A5318C64210884210F8000) z)))))

theorem d_8_8_24 : Dead 20 G 8 8 t_8_8_24 := u_8_8 _ (by decide +kernel)

def t_8_8_25 : BinaryTree ℕ := (n 0x3E007C0021084318DF42108842108C631F8000 (n 0x3E007C0010BFF2108442108842108C631F8000 (n 0x3E007C0010BE2210844211F4A53F84210F8000 (n 0x3E007C001085F421084A5296318C84210F8000 (n 0x3E007C001085F294A54210884210A5294F8000 (f 0x3E007C001085F294A5421086318C84210F8000) (f 0x3E007C001085F294A54210884210F8000F9084)) (n 0x3E007C001085F421086318C842108C631F8000 (f 0x3E007C001085F421086318C6B5AD84210F8000) z)) (n 0x3E007C0010BE22109F42108842108C631F8000 (n 0x3E007C0010BE22109F294A54210884210F8000 (f 0x3E007C0010BE2210844211F842108C631F8000) (f 0x3E007C0010BE22109F294BF4210884210F8000)) (n 0x3E007C0010BFF21084421084A52984210F8000 (f 0x3E007C0010BFF21084294A54210884210F8000) z))) (n 0x3E007C0021084294A54210884210F8842F885F (n 0x3E007C0021084294A5421084211F84210F8842 (n 0x3E007C00210842109F4A5295294A84210F8000 (f 0x3E007C00210842109F421084A52984210F8842) (f 0x3E007C0021084294A5318DF4210884210F8000)) (n 0x3E007C0021084294A54210884210F8000F885F (f 0x3E007C0021084294A5421085295F84210F8000) z)) (n 0x3E007C0021084294BF4210884210F8000F8842 (n 0x3E007C0021084294BF318DF4210884210F8000 (f 0x3E007C0021084294A54211F5295F84210F8000) z) (n 0x3E007C0021084318DF421084A52984210F8000 (f 0x3E007C0021084318C64211F4A53F84210F8000) z)))) (n 0x3E007C00210844211F5294A842108C631F8000 (n 0x3E007C002108442108842108C631F8000F885F (n 0x3E007C0021084421084A53F5295F84210F8000 (n 0x3E007C0021084421084A52984210F8000F885F (f 0x3E007C0021084421084A5295295F84210F8000) (f 0x3E007C0021084421084A52984210F8842F885F)) (n 0x3E007C0021084421085295F842108C631F8000 (f 0x3E007C0021084421084A53F84210F8000F8842) z)) (n 0x3E007C00210844211F4A53F5294A84210F8000 (n 0x3E007C00210844211F4A5295294A84210F8000 (f 0x3E007C002108442108842108C631F8842F885F) (f 0x3E007C00210844211F4A5295295F84210F8000)) (n 0x3E007C00210844211F4A53F84210F8000F8842 (f 0x3E007C00210844211F4A53F5295F84210F8000) z))) (n 0x3E007C002109F294A5421085294A84210F8000 (n 0x3E007C00210844A5295294A84210F8000F801F (n 0x3E007C00210844A5294A53F5294A84210F8000 (f 0x3E007C00210844211F5295F842108C631F8000) (f 0x3E007C00210844A5295294A5295F84210F8000)) (n 0x3E007C002109F294A5318DF4210884210F8000 (f 0x3E007C002109F294A5318C64210884210F8000) z)) (n 0x3E007C002109F294BF318DF4210884210F8000 (n 0x3E007C002109F294BF318C64210884210F8000 (f 0x3E007C002109F294A54210884210F8000F8842) z) (n 0x3E007C002109F294BF4210884210F8000F8842 (f 0x3E007C002109F294BF421085294A84210F8000) z)))))

theorem d_8_8_25 : Dead 20 G 8 8 t_8_8_25 := u_8_8 _ (by decide +kernel)

def t_8_8_26 : BinaryTree ℕ := (n 0x3E00801F1084221084421088421087E10F8000 (n 0x3E007C100842110842210944210884210F8000 (n 0x3E007C00294A5294BF318C64210884210F8000 (n 0x3E007C002109F421084A52984210F8000F8842 (n 0x3E007C002109F318DF421084A52984210F8000 (f 0x3E007C002109F318C642108842108C631F8000) (f 0x3E007C002109F318DF42108842108C631F8000)) (n 0x3E007C002109F42108842108C631F8000F8842 (f 0x3E007C002109F421085294A842108C631F8000) z)) (n 0x3E007C100842110842210844210884210F8010 (n 0x3E007C00294A5318C6421084211F84210F8000 (f 0x3E007C00294A5318C6318DF4210884210F8000) (f 0x3E007C00294A5318C64210884210F8000F801F)) (n 0x3E007C100842110842210844211F84210F8000 (f 0x3E007C100842110842210844211884210F8000) z))) (n 0x3E0080000FC001085F210844210884210F8000 (n 0x3E007C20084211085F210844210884210F8000 (n 0x3E007C100842110852210844210884210F8000 (f 0x3E007C1008421108422109F4210884210F8000) (f 0x3E007C10084211085F210844210884210F8000)) (n 0x3E007E00084211085F210844210884210F8000 (f 0x3E007D00084211085F210844210884210F8000) z)) (n 0x3E0080001085F21084421088421087E10F8000 (n 0x3E008000108422109F421088421087E10F8000 (f 0x3E00800010842210844211F8421087E10F8000) z) (n 0x3E00801F0FC2110842210844210884210F8000 (f 0x3E00801F0FC0010842210844210884210F8000) z)))) (n 0x3E00842110842210844211F47D0887E10F8000 (n 0x3E00842110842210844210887E10F8000F83FF (n 0x3E0084210FC211085F210844210887E10F8000 (n 0x3E0084210FC2110842210844210884210F8010 (f 0x3E0084210FC001085F210844210884210F8000) (f 0x3E0084210FC2110852210844210884210F8000)) (n 0x3E0084211084221084421088421087E10F8010 (f 0x3E0084211084221084421086319F87E10F8000) z)) (n 0x3E00842110842210844210887E10F801FFFC00 (n 0x3E00842110842210844210887E10F801FFC210 (f 0x3E00842110842210844210887E10F8000FA11F) z) (n 0x3E0084211084221084421188421087E10F8000 (f 0x3E00842110842210844210887E10F801FFFE10) z))) (n 0x3E00842110842210844211F87E10C631FF8000 (n 0x3E00842110842210844211F87E1087E1FF8000 (n 0x3E00842110842210844211F8421F87E10F8000 (f 0x3E00842110842210844211F6319F87E10F8000) (f 0x3E00842110842210844211F843F087E10F8000)) (n 0x3E00842110842210844211F87E10C6318F8000 (f 0x3E00842110842210844211F87E1087FF0F8000) z)) (n 0x3E00842110842210844211F87E10F8000F83E0 (n 0x3E00842110842210844211F87E10C7F1FF8000 (f 0x3E00842110842210844211F87E10C7F18F8000) z) (n 0x3E00842110842210844211F87E10F8000FA11F (f 0x3E00842110842210844211F87E10F8000FA108) z)))))

theorem d_8_8_26 : Dead 20 G 8 8 t_8_8_26 := u_8_8 _ (by decide +kernel)

def t_8_8_27 : BinaryTree ℕ := (n 0x3E00842110842421086318C87E10F8000F801F (n 0x3E008421108422109F4210887E10A7E94F8000 (n 0x3E008421108422109F421086319F87E10F8000 (n 0x3E008421108422109F27C004210884210F8000 (n 0x3E00842110842210844211F87E10F8000FFE10 (f 0x3E00842110842210844211F87E10F8000FC210) (f 0x3E0084211084221094421088421087E10F8000)) (n 0x3E008421108422109F421086318C87E10F8000 (f 0x3E008421108422109F27C844210887E10F8000) z)) (n 0x3E008421108422109F4210887E1087E1FF8000 (n 0x3E008421108422109F421088421F87E10F8000 (f 0x3E008421108422109F421088421087C00F8000) (f 0x3E008421108422109F42108843F087E10F8000)) (n 0x3E008421108422109F4210887E108FE31F8000 (f 0x3E008421108422109F4210887E1087FF0F8000) z))) (n 0x3E008421108422109F4210887E10F8000FFE10 (n 0x3E008421108422109F4210887E10F8000FA108 (n 0x3E008421108422109F4210887E10C7F18F8000 (f 0x3E008421108422109F4210887E10C6318F8000) (f 0x3E008421108422109F4210887E10F8000F83E0)) (n 0x3E008421108422109F4210887E10F8000FFC00 (f 0x3E008421108422109F4210887E10F8000FC210) z)) (n 0x3E00842110842213E44211F8421087E10F8000 (n 0x3E00842110842213E44210887E10F8000F801F (f 0x3E008421108422109F4211F8421087E10F8000) z) (n 0x3E00842110842421086318C6319F87E10F8000 (f 0x3E00842110842213FF421088421087E10F8000) z)))) (n 0x3E0084211085F2108442108843F087E10F8000 (n 0x3E0084211085F2108427C844210887E10F8000 (n 0x3E0084211085221084421088421087E10F8000 (n 0x3E008421108424211F6318C8421087E10F8000 (f 0x3E00842110842421086319F8421087E10F8000) (f 0x3E008421108424211F6319F8421087E10F8000)) (n 0x3E0084211085F2108427C004210884210F8000 (f 0x3E0084211085F17C42210844210887E10F8000) z)) (n 0x3E0084211085F21084421088421087C00F8000 (n 0x3E0084211085F210844210847D0887E10F8000 (f 0x3E0084211085F210844210847C0084210F8000) (f 0x3E0084211085F21084421086318C87E10F8000)) (n 0x3E0084211085F21084421088421F87E10F8000 (f 0x3E0084211085F21084421088421087E10F8842) z))) (n 0x3E0084211085F210844210887E10C7F18F8000 (n 0x3E0084211085F210844210887E1097E52F8000 (n 0x3E0084211085F210844210887E1087FF0F8000 (f 0x3E0084211085F210844210887E1087E1FF8000) (f 0x3E0084211085F210844210887E108FE31F8000)) (n 0x3E0084211085F210844210887E10C6318F8000 (f 0x3E0084211085F210844210887E10A7E94F8000) z)) (n 0x3E0084211085F210844210887E10F8000FC210 (n 0x3E0084211085F210844210887E10F8000FA108 (f 0x3E0084211085F210844210887E10F8000F83E0) z) (n 0x3E0084211085F210844210887E10F8000FFE10 (f 0x3E0084211085F210844210887E10F8000FFC00) z)))))

theorem d_8_8_27 : Dead 20 G 8 8 t_8_8_27 := u_8_8 _ (by decide +kernel)

def t_8_8_28 : BinaryTree ℕ := (n 0x3E0084311084221084421088421087E10F8000 (n 0x3E00842121084421085294A87E10F8000F801F (n 0x3E00842110BE22109F421088421087E10F8000 (n 0x3E0084211085F421086318C8421087E10F8000 (n 0x3E0084211085F2109F421088421087E10F8000 (f 0x3E0084211085F210844211F8421087E10F8000) (f 0x3E0084211085F213E4421088421087E10F8000)) (n 0x3E00842110BE2210844211F8421087E10F8000 (f 0x3E00842110BE2210844210887E10F8000F801F) z)) (n 0x3E00842121084318C64211F8421087E10F8000 (n 0x3E008421210842109F421085294A87E10F8000 (f 0x3E00842110BFF21084421088421087E10F8000) (f 0x3E00842121084318C6421084211F87E10F8000)) (n 0x3E00842121084421084211F87E10F8000F8842 (f 0x3E00842121084318DF421088421087E10F8000) z))) (n 0x3E0084212109F318C6421088421087E10F8000 (n 0x3E008421210844211F5294A8421087E10F8000 (n 0x3E00842121084421088421087E10F8000F885F (f 0x3E00842121084421085295F8421087E10F8000) (f 0x3E00842121084421088421087E10F8842F885F)) (n 0x3E008421210844211F8421087E10F8000F8842 (f 0x3E008421210844211F5295F8421087E10F8000) z)) (n 0x3E0084212109F421088421087E10F8000F8842 (n 0x3E0084212109F421085294A8421087E10F8000 (f 0x3E0084212109F318DF421088421087E10F8000) z) (n 0x3E0084310FC3110842210844210884210F8000 (f 0x3E0084310FC2110842210844210884210F8000) z)))) (n 0x3E00843F10842213E4421088421087E10F8000 (n 0x3E00843F108422108442108842108FE31F8000 (n 0x3E00843F0FC2121084421085294A84210F8000 (n 0x3E00843F0FC2110842421086318C84210F8000 (f 0x3E00843F0FC0010842210844210884210F8000) (f 0x3E00843F0FC2121084318C64210884210F8000)) (n 0x3E00843F1084221084421088421087C00F8000 (f 0x3E00843F0FC21210844210884210F8000F8842) z)) (n 0x3E00843F10842210844210887E10F8000FC210 (n 0x3E00843F108422108442108843F087E10F8000 (f 0x3E00843F1084221084421088421F87E10F8000) (f 0x3E00843F10842210844210887E10C6318F8000)) (n 0x3E00843F108422109F421088421087E10F8000 (f 0x3E00843F10842210844211F8421087E10F8000) z))) (n 0x3E0087E110842210844210887E10F8000F801F (n 0x3E00843F21084318C6421088421087E10F8000 (n 0x3E00843F1085F21084421088421087E10F8000 (f 0x3E00843F10842421086318C8421087E10F8000) (f 0x3E00843F10BE221084421088421087E10F8000)) (n 0x3E00843F21084421088421087E10F8000F8842 (f 0x3E00843F21084421085294A8421087E10F8000) z)) (n 0x3E0087E11085F21084421088421087E10F8000 (n 0x3E0087E1108422109F421088421087E10F8000 (f 0x3E0087E110842210844211F8421087E10F8000) z) (n 0x3E0087FF1084221084421088421087E10F8000 (f 0x3E0087FF0FC2110842210844210884210F8000) z)))))

theorem d_8_8_28 : Dead 20 G 8 8 t_8_8_28 := u_8_8 _ (by decide +kernel)

def t_8_8_29 : BinaryTree ℕ := (n 0x3E00FC21210842109F4210884210F8000F8842 (n 0x3E00FC21108422109F27C844210884210F8000 (n 0x3E00FC211084221084421086319F84210F8000 (n 0x3E00FC211084221084294BF4210884210F8000 (n 0x3E00FC21108421085F210844210887E10F8000 (f 0x3E00FC0010842210844210884210F8000F801F) (f 0x3E00FC2110842210842109F4210887E10F8000)) (n 0x3E00FC211084221084421084A53F84210F8000 (f 0x3E00FC211084221084421084211F87E10F8000) z)) (n 0x3E00FC2110842210844211F47D0884210F8000 (n 0x3E00FC2110842210844210884210F801FFFC00 (f 0x3E00FC2110842210844210884210F8000F8010) (f 0x3E00FC2110842210844210887E10F8000F801F)) (n 0x3E00FC2110842210844211F84210F8000FA108 (f 0x3E00FC2110842210844211F8421087E10F8000) z))) (n 0x3E00FC211085F2108427C844210884210F8000 (n 0x3E00FC21108422109F4210884210F8000FFC00 (n 0x3E00FC21108422109F421088421087E10F8000 (f 0x3E00FC21108422109F421086318C84210F8000) (f 0x3E00FC21108422109F4210884210F8000F9084)) (n 0x3E00FC211085F17C42210844210884210F8000 (f 0x3E00FC2110842421086318C6319F84210F8000) z)) (n 0x3E00FC211085F210844210884210F8000F8842 (n 0x3E00FC211085F21084421088421087E10F8000 (f 0x3E00FC211085F210844210847D0884210F8000) z) (n 0x3E00FC21210842109F421085294A84210F8000 (f 0x3E00FC211085F210844210884210F8000FFC00) z)))) (n 0x3E010842210844210887E108FE31F8000F801F (n 0x3E01084221084294A5421084211F87E10F8000 (n 0x3E00FC21210844210884210F8000F8842F885F (n 0x3E00FC2121084421084211F84210F8000F8842 (f 0x3E00FC2121084318C6421084211F84210F8000) (f 0x3E00FC21210844210884210F8000F801FF8842)) (n 0x3E010842210842109F4210887E108FE31F8000 (f 0x3E0108421085F210844210887E108FE31F8000) z)) (n 0x3E01084221084421084211F87E108C631F8000 (n 0x3E01084221084294BF421088421087E10F8000 (f 0x3E01084221084294A54211F8421087E10F8000) z) (n 0x3E01084221084421084A53F8421087E10F8000 (f 0x3E01084221084421084211F87E108FE31F8000) z))) (n 0x3E0108422109F421084A5298421087E10F8000 (n 0x3E010842210844211F8421087E108FE31F8000 (n 0x3E010842210844211F4A53F8421087E10F8000 (f 0x3E010842210844211F4A5298421087E10F8000) (f 0x3E010842210844211F8421087E108C631F8000)) (n 0x3E0108422109F294BF421088421087E10F8000 (f 0x3E0108422109F294A5421088421087E10F8000) z)) (n 0x3E01085F21084294A5421088421087E10F8000 (n 0x3E0108422109F421088421087E108FE31F8000 (f 0x3E0108422109F421088421087E108C631F8000) z) (n 0x3E01085F21084421088421087E108C631F8000 (f 0x3E01085F21084421084A5298421087E10F8000) z)))))

theorem d_8_8_29 : Dead 20 G 8 8 t_8_8_29 := u_8_8 _ (by decide +kernel)

def t_8_8_30 : BinaryTree ℕ := (n 0x3F007C000843110842210844210884210F8000 (n 0x3F007C000842110842210844211F84210F8000 (n 0x3F007C000842110842210844210884210F8000 (n 0x3E407C00084211085F210844210884210F8000 (n 0x3E107C00084211085F210844210884210F8000 (f 0x3E01085F21084421088421087E108FE31F8000) (f 0x3E207C00084211085F210844210884210F8000)) (n 0x3F007C000800010842210844210884210F8000 (f 0x3F00080007C0008421210844210884210F8000) z)) (n 0x3F007C000842110842210844210887E10F8000 (n 0x3F007C000842110842210844210884210F8842 (f 0x3F007C000842110842210844210884210F8010) (f 0x3F007C00084211084221084421088421FF8000)) (n 0x3F007C000842110842210844211884210F8000 (f 0x3F007C0008421108422108442108C6318F8000) z))) (n 0x3F007C00084211085F210844210884210F8000 (n 0x3F007C000842110842213F44210884210F8000 (n 0x3F007C0008421108422109F4210884210F8000 (f 0x3F007C000842110842210944210884210F8000) (f 0x3F007C000842110842213E44210884210F8000)) (n 0x3F007C000842110852210844210884210F8000 (f 0x3F007C000842110842421086318C84210F8000) z)) (n 0x3F007C000842121084318C64210884210F8000 (n 0x3F007C000842110BF2210844210884210F8000 (f 0x3F007C000842110BE2210844210884210F8000) z) (n 0x3F007C0008421210844210884210F8000F8842 (f 0x3F007C000842121084421085294A84210F8000) z)))) (n 0x3F407C000842110842210844210884210F8000 (n 0x3F007C00108422108442108842108C631F8000 (n 0x3F007C000FC2110842210844210884210F8000 (n 0x3F007C00087E110842210844210884210F8000 (f 0x3F007C000843F10842210844210884210F8000) (f 0x3F007C00087F110842210844210884210F8000)) (n 0x3F007C001084221084421084A52984210F8000 (f 0x3F007C001084221084294A54210884210F8000) z)) (n 0x3F107C000842110842210844210884210F8000 (n 0x3F0084210FC2110842210844210884210F8000 (f 0x3F007C100842110842210844210884210F8000) (f 0x3F0084211084221084421088421087E10F8000)) (n 0x3F207C000842110842210844210884210F8000 (f 0x3F107C00108422108442108842108C631F8000) z))) (n 0x3FF07C0008421210844210884210F8842F8BE2 (n 0x3FF07C000842110BE2210844210887E10F8000 (n 0x3FF07C000842110842210844210884310F8000 (f 0x3FF07C000842110842210844210884210F8100) (f 0x3FF07C000842110BE2210844210884210F8842)) (n 0x3FF07C000842110BE2421086318C84210F8000 (f 0x3FF07C000842110BE2213E44210884210F8000) z)) (n 0x3FF07C00087E110842421086318C84210F8000 (n 0x3FF07C00087E110842213E44210884210F8000 (f 0x3FF07C0008421213E431BE64210884210F8000) z) (n 0x3FF07C00087E1210844210884210F8000F8842 (f 0x3FF07C00087E110BE2210844210884210F8000) z)))))

theorem d_8_8_30 : Dead 20 G 8 8 t_8_8_30 := u_8_8 _ (by decide +kernel)

def t_8_8_31 : BinaryTree ℕ := (n 0x7C0008000083E01085F210844210884210F8000 (n 0x80007C000843F210844210884210F8000F83E0 (n 0x3FF087E10FC2110842210844210884210F8000 (n 0x3FF08421108422108442108843F087E10F8000 (n 0x3FF07C0010842213E4297E54210884210F8000 (f 0x3FF07C000FC2110BE2210844210884210F8000) (f 0x3FF07D000842110842210844210884210F8000)) (n 0x3FF0842110842210844210887E10F8000F83E0 (f 0x3FF0842110842210844210887E1087FF0F8000) z)) (n 0x80007C00084212109F4210884210F8000F83E0 (n 0x7E007C00084211085F210844210884210F8000 (f 0x3FF0FC210FFE110842210844210884210F8000) (f 0x80007C00084212109F213E44210884210F8000)) (n 0x80007C000843F087E1210844210884210F8000 (f 0x80007C0008421213E4213FF4210884210F8000) z))) (n 0xBE000BFF07C0008421210844210884210F8000 (n 0x81F07C000842110BE2210844210884210F8000 (n 0x81F00BE007C0008421210844210884210F8000 (f 0x80007C00087E1087FF210844210884210F8000) (f 0x81F07C0008421087E1210844210884210F8000)) (n 0x81F07C0008421210844210884210F8000F83E0 (f 0x81F07C000842121084213E44210884210F8000) z)) (n 0x13E007C00084211085F210844210884210F8000 (n 0xBE007C000842121084421084211F84210F8000 (f 0xBE007C00084211085F210844210884210F8000) z) (n 0x7C0007FE00842110BFF210844210884210F8000 (f 0x23E007C00084211085F210844210884210F8000) z)))) (n 0x7C00083E0084211085F210844210884210F8000 (n 0x7C000800010BE210BFF210844210884210F8000 (n 0x7C00080001085F10BE2210844210884210F8000 (n 0x7C0008000108422109F213E44210884210F8000 (f 0x7C0008000087E11085F210844210884210F8000) (f 0x7C000800010842213E4213FF4210884210F8000)) (n 0x7C00080001085F210844210884210F8000F83E0 (f 0x7C00080001085F21084213E44210884210F8000) z)) (n 0x7C00080201085F210844210884210F8000F83E0 (n 0x7C000801F087E110842210844210884210F8000 (f 0x7C000801F083E010842210844210884210F8000) (f 0x7C000801F10842210844210884210F8000F83E0)) (n 0x7C00083E0083FF10842210844210884210F8000 (f 0x7C000803F10842210844210884210F8000F83E0) z))) (n 0x7C0008421087E110842210844210884210F8010 (n 0x7C00084210843F10BE2213E44210884210F8000 (n 0x7C00083E010842210844210884210F8000F801F (f 0x7C00083E00843F10842210844210884210F8000) (f 0x7C00084210843F10BE2210844210884210F8842)) (n 0x7C00084210843F213E431BE64210884210F8000 (f 0x7C00084210843F210844210884210F8842F8BE2) z)) (n 0x7C0008421087E11085F2109F4210884210F8000 (n 0x7C0008421087E11085F210844210884210F8842 (f 0x7C0008421087E110852210844210884210F8000) z) (n 0x7C0008421087E11085F421086318C84210F8000 (f 0x7C0008421087E11085F213E44210884210F8000) z)))))

theorem d_8_8_31 : Dead 20 G 8 8 t_8_8_31 := u_8_8 _ (by decide +kernel)

def t_8_8_32 : BinaryTree ℕ := (n 0x7C0008421108422109F42108803E084210F8000 (n 0x7C000842110842210844210880210F8000F83E0 (n 0x7C0008421087F110842210844210884210F8000 (n 0x7C0008421087E1210844210884210F8000F885F (n 0x7C0008421087E121084318DF4210884210F8000 (f 0x7C0008421087E110BFF210844210884210F8000) (f 0x7C0008421087E121084421085295F84210F8000)) (n 0x7C0008421087E12109F318DF4210884210F8000 (f 0x7C0008421087E1210844210884210F8842F885F) z)) (n 0x7C000842110842203E02109F4210884210F8000 (n 0x7C00084211084210BE2210844210884210F8010 (f 0x7C0008421103E01085F210844210884210F8000) (f 0x7C00084211084210BF2210844210884210F8000)) (n 0x7C00084211084221084213F44210884210F8000 (f 0x7C00084211084221084213E44210884210F8010) z))) (n 0x7C000842110842210844211F84210F83E0FC210 (n 0x7C000842110842210844210884210F8010F83F0 (n 0x7C000842110842210844210884210F8000F83F0 (f 0x7C0008421108422108442108803F084210F8000) (f 0x7C000842110842210844210884210F8010F83E0)) (n 0x7C000842110842210844211F84210F83E0FA11F (f 0x7C000842110842210844211F84210F801FF83E0) z)) (n 0x7C000842110842210944210884210F8000F83E0 (n 0x7C00084211084221094213F44210884210F8000 (f 0x7C00084211084221094213E44210884210F8000) z) (n 0x7C0008421108422109F297E54210884210F8000 (f 0x7C0008421108422109F213E44210887E10F8000) z)))) (n 0x7C000842110842213E44210884210F801FF83E0 (n 0x7C000842110842213E4213F44210884210F8000 (n 0x7C0008421108422109F4210884210F83E0FFC00 (n 0x7C0008421108422109F4210884210F801FF83E0 (f 0x7C0008421108422109F4210884210F8000F93E4) (f 0x7C0008421108422109F4210884210F83E0FC210)) (n 0x7C0008421108422109F4211F84210F8000F83E0 (f 0x7C0008421108422109F4210887E10F8000F83E0) z)) (n 0x7C000842110842213E442108423FF84210F8000 (n 0x7C000842110842213E4213FF4210887E10F8000 (f 0x7C000842110842213E4213FF4210884210F8000) z) (n 0x7C000842110842213E442108633FF84210F8000 (f 0x7C000842110842213E4421086319F84210F8000) z))) (n 0x7C000842110842213FF297E54210884210F8000 (n 0x7C000842110842213E44211F84210F8000F83E0 (n 0x7C000842110842213E44211F84210843F0F8000 (f 0x7C000842110842213E44211F423E884210F8000) (f 0x7C000842110842213E44211F84210C6318F8000)) (n 0x7C000842110842213FF27FE44210884210F8000 (f 0x7C000842110842213E44211F84210F8000FA108) z)) (n 0x7C000842110842213FF4210884210F8000F83E0 (n 0x7C000842110842213FF4210884210A53F4F8000 (f 0x7C000842110842213FF4210884210843F0F8000) z) (n 0x7C000842110842421086319F84210F8000F83E0 (f 0x7C000842110842213FF4210884210F8000F93E4) z)))))

theorem d_8_8_32 : Dead 20 G 8 8 t_8_8_32 := u_8_8 _ (by decide +kernel)

def t_8_8_33 : BinaryTree ℕ := (n 0x7C00084211085F210844210884210F83E0FFC00 (n 0x7C00084211085F21084213E44210887E10F8000 (n 0x7C00084211085F10BE2210844210887E10F8000 (n 0x7C00084211085221084213E44210884210F8000 (n 0x7C00084211085210BE2210844210884210F8000 (f 0x7C0008421108424211F6319F84210F8000F83E0) (f 0x7C00084211085210BF2210844210884210F8000)) (n 0x7C00084211085F10BE2210844210884210F8842 (f 0x7C000842110852210844210884210F8000F83E0) z)) (n 0x7C00084211085F18FE3210844210884210F8000 (n 0x7C00084211085F10BE2213E44210884210F8000 (f 0x7C00084211085F10BE22109F4210884210F8000) (f 0x7C00084211085F10BE2421086318C84210F8000)) (n 0x7C00084211085F21084213E44210884210F8842 (f 0x7C00084211085F203E0210844210884210F8000) z))) (n 0x7C00084211085F210844210884210F8000F93E4 (n 0x7C00084211085F2108442108803E084210F8000 (n 0x7C00084211085F2108431BE64210884210F8000 (f 0x7C00084211085F21084297E54210884210F8000) (f 0x7C00084211085F21084403E04210884210F8000)) (n 0x7C00084211085F210844210884210F8000F8BE2 (f 0x7C00084211085F210844210884210F8000F87E1) z)) (n 0x7C00084211085F210844210884210F83E0F885F (n 0x7C00084211085F210844210884210F83E0F8842 (f 0x7C00084211085F210844210884210F801FF83E0) z) (n 0x7C00084211085F210844210884210F83E0FC210 (f 0x7C00084211085F210844210884210F83E0FA108) z)))) (n 0x7C00084211085F213E44210884210843F0F8000 (n 0x7C00084211085F213E427C844210884210F8000 (n 0x7C00084211085F2109F213E44210884210F8000 (n 0x7C00084211085F210844210887E10F8000F83E0 (f 0x7C00084211085F210844210884210F8842F8BE2) (f 0x7C00084211085F210844211F84210F8000F83E0)) (n 0x7C00084211085F213E4213FF4210884210F8000 (f 0x7C00084211085F2109F4210884210F8000F83E0) z)) (n 0x7C00084211085F213E442108423E884210F8000 (n 0x7C00084211085F213E4297E54210884210F8000 (f 0x7C00084211085F213E427FE44210884210F8000) (f 0x7C00084211085F213E431BE64210884210F8000)) (n 0x7C00084211085F213E442108633EC84210F8000 (f 0x7C00084211085F213E4421086318C84210F8000) z))) (n 0x7C00084211085F213E44210884210F8000FFC00 (n 0x7C00084211085F213E44210884210F8000F9084 (n 0x7C00084211085F213E44210884210C6318F8000 (f 0x7C00084211085F213E44210884210A53F4F8000) (f 0x7C00084211085F213E44210884210F8000F83E0)) (n 0x7C00084211085F213E44210884210F8000FA108 (f 0x7C00084211085F213E44210884210F8000F93E4) z)) (n 0x7C000842110BE210BFF210844210884210F8000 (n 0x7C000842110BE210BF2210844210884210F8000 (f 0x7C00084211085F421086318C84210F8000F83E0) z) (n 0x7C000842110BE210BFF210844210887E10F8000 (f 0x7C000842110BE210BFF210844210884210F8842) z)))))

theorem d_8_8_33 : Dead 20 G 8 8 t_8_8_33 := u_8_8 _ (by decide +kernel)

def t_8_8_34 : BinaryTree ℕ := (n 0x7C000842110BE2210844211F84210F8000F83E0 (n 0x7C000842110BE2210844210884210F8000F885F (n 0x7C000842110BE22108431BFF4210884210F8000 (n 0x7C000842110BE2210842109F4210884210F8842 (n 0x7C000842110BE210BFF213E44210884210F8000 (f 0x7C000842110BE210BFF2109F4210884210F8000) (f 0x7C000842110BE210BFF421086318C84210F8000)) (n 0x7C000842110BE221084318DF4210884210F8000 (f 0x7C000842110BE2210842109F4210887E10F8000) z)) (n 0x7C000842110BE221084421085295F84210F8000 (n 0x7C000842110BE221084421084211F87E10F8000 (f 0x7C000842110BE221084421084211F84210F8842) (f 0x7C000842110BE22108442108423FF84210F8000)) (n 0x7C000842110BE221084421086319F84210F8000 (f 0x7C000842110BE2210844210852BFF84210F8000) z))) (n 0x7C000842110BE2210844210884210F8842F885F (n 0x7C000842110BE2210844210884210F801FF8842 (n 0x7C000842110BE2210844210884210F8000FA11F (f 0x7C000842110BE2210844210884210F8000F8BFF) (f 0x7C000842110BE2210844210884210F801FF83E0)) (n 0x7C000842110BE2210844210884210F801FFFC00 (f 0x7C000842110BE2210844210884210F801FF8BE2) z)) (n 0x7C000842110BE2210844211F47D0884210F8000 (n 0x7C000842110BE2210844211F423E884210F8000 (f 0x7C000842110BE2210844210887E10F8000F801F) z) (n 0x7C000842110BE2210844211F84210C6318F8000 (f 0x7C000842110BE2210844211F84210843F0F8000) z)))) (n 0x7C000842110BE22109F4210884210F8000FFC00 (n 0x7C000842110BE22109F4210884210843F0F8000 (n 0x7C000842110BE22109F31BFF4210884210F8000 (n 0x7C000842110BE22109F27C844210884210F8000 (f 0x7C000842110BE22109F213E44210884210F8000) (f 0x7C000842110BE22109F318DF4210884210F8000)) (n 0x7C000842110BE22109F421086319F84210F8000 (f 0x7C000842110BE22109F421086318C84210F8000) z)) (n 0x7C000842110BE22109F4210884210F8000F83E0 (n 0x7C000842110BE22109F4210884210C6318F8000 (f 0x7C000842110BE22109F421088421087E10F8000) z) (n 0x7C000842110BE22109F4210884210F8000FA108 (f 0x7C000842110BE22109F4210884210F8000F8BE2) z))) (n 0x7C000842110BFF18FE3210844210884210F8000 (n 0x7C000842110BE2421086318C6319F84210F8000 (n 0x7C000842110BE2213E4421084211F84210F8000 (f 0x7C000842110BE2213E4213FF4210884210F8000) (f 0x7C000842110BE2213E44210884210F8000F801F)) (n 0x7C000842110BFF17FE2210844210884210F8000 (f 0x7C000842110BE2421086318C84210F8000F801F) z)) (n 0x7C000842110BFF210844210884210843F0F8000 (n 0x7C000842110BFF2108431BE64210884210F8000 (f 0x7C000842110BFF21084213E44210884210F8000) z) (n 0x7C000842110BFF210844210884210F8000F83E0 (f 0x7C000842110BFF21084421088421094BF2F8000) z)))))

theorem d_8_8_34 : Dead 20 G 8 8 t_8_8_34 := u_8_8 _ (by decide +kernel)

def t_8_8_35 : BinaryTree ℕ := (n 0x7C0008421210844210884210F8842F8BE2F8BFF (n 0x7C000842121084421084211F84210F8000F8BE2 (n 0x7C000842121084213E4421085295F84210F8000 (n 0x7C000842121084213E4318DF4210884210F8000 (n 0x7C0008421210842109F4210884210F83E0F8842 (f 0x7C000842110BFF210844210884210F8000F8BE2) (f 0x7C0008421210842109F4210884210F8842F8BE2)) (n 0x7C000842121084213E4421084211F84210F8842 (f 0x7C000842121084213E431BFF4210884210F8000) z)) (n 0x7C000842121084318DF4210884210F8000F83E0 (n 0x7C000842121084213E44210884210F8842F885F (f 0x7C000842121084213E44210884210F8000F885F) (f 0x7C000842121084318DF31BE64210884210F8000)) (n 0x7C00084212108431BE6421084211F84210F8000 (f 0x7C00084212108431BE631BFF4210884210F8000) z))) (n 0x7C0008421210844210884210F801FF83E0F8842 (n 0x7C0008421210844210884210F8000F83E0F8BFF (n 0x7C000842121084421085295F84210F8000F83E0 (f 0x7C000842121084421084211F84210F8842F8BE2) (f 0x7C0008421210844210884210F8000F83E0F885F)) (n 0x7C0008421210844210884210F8000F8BE2F8BFF (f 0x7C0008421210844210884210F8000F885FF8BE2) z)) (n 0x7C0008421210844210884210F801FF8842F8BE2 (n 0x7C0008421210844210884210F801FF83E0F8BE2 (f 0x7C0008421210844210884210F801FF83E0F885F) z) (n 0x7C0008421210844210884210F8842F885FF8BE2 (f 0x7C0008421210844210884210F83E0F8842F885F) z)))) (n 0x7C0008421213E4213FF31BFF4210884210F8000 (n 0x7C00084212109F213E44210884210F8000F8842 (n 0x7C00084212109F213E4318DF4210884210F8000 (n 0x7C0008421210844211F84210F8000F83E0F8BE2 (f 0x7C0008421210844211F5295F84210F8000F83E0) (f 0x7C00084212109F213E4318C64210884210F8000)) (n 0x7C00084212109F213E4421085294A84210F8000 (f 0x7C00084212109F213E431BE64210884210F8000) z)) (n 0x7C00084212109F4210884210F8000F83E0F8BE2 (n 0x7C00084212109F318DF4210884210F8000F83E0 (f 0x7C00084212109F318C64210884210F8000F83E0) (f 0x7C00084212109F421085294A84210F8000F83E0)) (n 0x7C0008421213E4213FF31BE64210884210F8000 (f 0x7C0008421213E4213FF318C64210884210F8000) z))) (n 0x7C0008421213E4421085294A84210F8000F801F (n 0x7C0008421213E431BE6421084211F84210F8000 (n 0x7C0008421213E4213FF4210884210F8000F8842 (f 0x7C0008421213E4213FF421085294A84210F8000) (f 0x7C0008421213E431BE631BFF4210884210F8000)) (n 0x7C0008421213E4421084211F84210F8000F8842 (f 0x7C0008421213E431BE64210884210F8000F801F) z)) (n 0x7C000843110842210844210884210F8000F83E0 (n 0x7C0008431087F110842210844210884210F8000 (f 0x7C0008431087E110842210844210884210F8000) z) (n 0x7C000843F087E110842213E44210884210F8000 (f 0x7C000843F087E1108422109F4210884210F8000) z)))))

theorem d_8_8_35 : Dead 20 G 8 8 t_8_8_35 := u_8_8 _ (by decide +kernel)

def t_8_8_36 : BinaryTree ℕ := (n 0x7C000843F10842213E44210884210F8000FA108 (n 0x7C000843F10842210844210884210F801FF83E0 (n 0x7C000843F0FC2110BE2210844210884210F8000 (n 0x7C000843F087E121084318C64210884210F8000 (n 0x7C000843F087E11085F210844210884210F8000 (f 0x7C000843F087E110842421086318C84210F8000) (f 0x7C000843F087E110BE2210844210884210F8000)) (n 0x7C000843F087E1210844210884210F8000F8842 (f 0x7C000843F087E121084421085294A84210F8000) z)) (n 0x7C000843F10842210844210884210F8000F87E1 (n 0x7C000843F1084221084297E54210884210F8000 (f 0x7C000843F1084210BE22109F4210884210F8000) (f 0x7C000843F108422108442108803E084210F8000)) (n 0x7C000843F10842210844210884210F8000F93E4 (f 0x7C000843F10842210844210884210F8000F8BE2) z))) (n 0x7C000843F10842213E44210884210843F0F8000 (n 0x7C000843F108422109F4210884210F8000F83E0 (n 0x7C000843F10842210844211F84210F8000F83E0 (f 0x7C000843F10842210844210884210F83E0FC210) (f 0x7C000843F108422109F213E44210884210F8000)) (n 0x7C000843F10842213E4297E54210884210F8000 (f 0x7C000843F10842213E4213FF4210884210F8000) z)) (n 0x7C000843F10842213E44210884210F8000F83E0 (n 0x7C000843F10842213E44210884210C6318F8000 (f 0x7C000843F10842213E44210884210A53F4F8000) z) (n 0x7C000843F10842213E44210884210F8000F93E4 (f 0x7C000843F10842213E44210884210F8000F9084) z)))) (n 0x7C000843F21084318C64210884210F8000F83E0 (n 0x7C000843F10BE221084421088421087E10F8000 (n 0x7C000843F1085F210844210884210F8000F83E0 (n 0x7C000843F1085F10BE2210844210884210F8000 (f 0x7C000843F10842421086318C84210F8000F83E0) (f 0x7C000843F1085F21084213E44210884210F8000)) (n 0x7C000843F10BE2210844210884210843F0F8000 (f 0x7C000843F10BE210BFF210844210884210F8000) z)) (n 0x7C000843F10BE2210844210884210F8000F8BE2 (n 0x7C000843F10BE2210844210884210F8000F83E0 (f 0x7C000843F10BE2210844210884210C6318F8000) (f 0x7C000843F10BE2210844210884210F8000F8842)) (n 0x7C000843F21084213E44210884210F8000F8842 (f 0x7C000843F10BE2210844210884210F8000FA108) z))) (n 0x7C00087E1087FF108422109F4210884210F8000 (n 0x7C000843F210844210884210F8000F8842F8BE2 (n 0x7C000843F210844210884210F8000F83E0F8842 (f 0x7C000843F21084421085294A84210F8000F83E0) (f 0x7C000843F210844210884210F8000F83E0F8BE2)) (n 0x7C00087E1087FF10842210844210884210F8000 (f 0x7C00087E1087F110842210844210884210F8000) z)) (n 0x7C00087E1087FF1085F210844210884210F8000 (n 0x7C00087E1087FF10842421086318C84210F8000 (f 0x7C00087E1087FF10842213E44210884210F8000) z) (n 0x7C00087E1087FF21084318C64210884210F8000 (f 0x7C00087E1087FF10BE2210844210884210F8000) z)))))

theorem d_8_8_36 : Dead 20 G 8 8 t_8_8_36 := u_8_8 _ (by decide +kernel)

def t_8_8_37 : BinaryTree ℕ := (n 0x7C00087E1108422109F4210884210F8000F83E0 (n 0x7C00087E110842210844211F84210843F0F8000 (n 0x7C00087E11084221084297FF4210884210F8000 (n 0x7C00087E10FFE11085F210844210884210F8000 (n 0x7C00087E1087FF210844210884210F8000F8842 (f 0x7C00087E1087FF21084421085294A84210F8000) (f 0x7C00087E10FC211085F210844210884210F8000)) (n 0x7C00087E11084221084294BF4210884210F8000 (f 0x7C00087E1108421085F213E44210884210F8000) z)) (n 0x7C00087E110842210844210884210F8000F8010 (n 0x7C00087E11084221084421084A53F84210F8000 (f 0x7C00087E1108422108442108423FF84210F8000) (f 0x7C00087E11084221084421084A7FF84210F8000)) (n 0x7C00087E110842210844211F423E884210F8000 (f 0x7C00087E110842210844210884210F801FF83E0) z))) (n 0x7C00087E1108422109F297E54210884210F8000 (n 0x7C00087E1108422109F213E44210884210F8000 (n 0x7C00087E110842210844211F84210F8000F83E0 (f 0x7C00087E110842210844211F84210C6318F8000) (f 0x7C00087E110842210844211F84210F8000FA108)) (n 0x7C00087E1108422109F294BF4210884210F8000 (f 0x7C00087E1108422109F294A54210884210F8000) z)) (n 0x7C00087E1108422109F42108842108C631F8000 (n 0x7C00087E1108422109F4210884210843F0F8000 (f 0x7C00087E1108422109F297FF4210884210F8000) z) (n 0x7C00087E1108422109F4210884210C6318F8000 (f 0x7C00087E1108422109F42108842108C7F1F8000) z)))) (n 0x7C00087E11085F21084297E54210884210F8000 (n 0x7C00087E110842213E44210884210F8000F801F (n 0x7C00087E1108422109F4210884210F8000FC210 (n 0x7C00087E1108422109F4210884210F8000F9084 (f 0x7C00087E1108422109F4210884210F8000F87E1) (f 0x7C00087E1108422109F4210884210F8000FA108)) (n 0x7C00087E110842213E4421084211F84210F8000 (f 0x7C00087E110842213E4213FF4210884210F8000) z)) (n 0x7C00087E11085F18FE3210844210884210F8000 (n 0x7C00087E11085F10BE2210844210884210F8000 (f 0x7C00087E110842421086318C84210F8000F801F) z) (n 0x7C00087E11085F21084294A54210884210F8000 (f 0x7C00087E11085F21084213E44210884210F8000) z))) (n 0x7C00087E11085F210844210884210C6318F8000 (n 0x7C00087E11085F210844210884210843F0F8000 (n 0x7C00087E11085F21084421084A52984210F8000 (f 0x7C00087E11085F2108442108423E884210F8000) (f 0x7C00087E11085F21084421084A7E984210F8000)) (n 0x7C00087E11085F2108442108842108C7F1F8000 (f 0x7C00087E11085F2108442108842108C631F8000) z)) (n 0x7C00087E11085F210844210884210F8000F87E1 (n 0x7C00087E11085F210844210884210F8000F8421 (f 0x7C00087E11085F210844210884210F8000F83E0) z) (n 0x7C00087E11085F210844210884210F8000F9084 (f 0x7C00087E11085F210844210884210F8000F8842) z)))))

theorem d_8_8_37 : Dead 20 G 8 8 t_8_8_37 := u_8_8 _ (by decide +kernel)

def t_8_8_38 : BinaryTree ℕ := (n 0x7C000FC2110BE2210844210884210F8000F801F (n 0x7C00087FF10842210844210884210843F0F8000 (n 0x7C00087E1210842109F4210884210F8000F8842 (n 0x7C00087E110BE2210842109F4210884210F8000 (n 0x7C00087E11085F210844210884210F8000FC210 (f 0x7C00087E11085F210844210884210F8000FA108) (f 0x7C00087E110BE210BFF210844210884210F8000)) (n 0x7C00087E110BE2210844210884210F8000F801F (f 0x7C00087E110BE221084421084211F84210F8000) z)) (n 0x7C00087E1210844210884210F8000F8842F885F (n 0x7C00087E121084421085294A84210F8000F801F (f 0x7C00087E121084421084211F84210F8000F8842) (f 0x7C00087E1210844210884210F8000F801FF8842)) (n 0x7C00087FF1084221084297E54210884210F8000 (f 0x7C00087FF0FFE110842210844210884210F8000) z))) (n 0x7C000FC211085F10BE2210844210884210F8000 (n 0x7C000FC21108422109F213E44210884210F8000 (n 0x7C00087FF10842210844210884210F8000F83E0 (f 0x7C00087FF108422108442108842108C7F1F8000) (f 0x7C00087FF10842210844210884210F8000F87E1)) (n 0x7C000FC2110842213E4213FF4210884210F8000 (f 0x7C000FC21108422109F4210884210F8000F83E0) z)) (n 0x7C000FC2110BE210BFF210844210884210F8000 (n 0x7C000FC211085F210844210884210F8000F83E0 (f 0x7C000FC211085F21084213E44210884210F8000) z) (n 0x7C000FC2110BE221084421084211F84210F8000 (f 0x7C000FC2110BE2210842109F4210884210F8000) z)))) (n 0x7C00108422109F213E442108842108C631F8000 (n 0x7C001084221084297E5297FF4210884210F8000 (n 0x7C001084210BE22109F42108842108C631F8000 (n 0x7C001084210BE22109F294A54210884210F8000 (f 0x7C00108421085F213E4297E54210884210F8000) (f 0x7C001084210BE22109F294BF4210884210F8000)) (n 0x7C001084221084294BF4210884210F8000F83E0 (f 0x7C001084221084294BF297E54210884210F8000) z)) (n 0x7C00108422109F213E4294BF4210884210F8000 (n 0x7C0010842210844211F4A53F84210F8000F83E0 (f 0x7C001084221084421084A53F84210F8000F83E0) (f 0x7C00108422109F213E4294A54210884210F8000)) (n 0x7C00108422109F213E4421084A52984210F8000 (f 0x7C00108422109F213E4297E54210884210F8000) z))) (n 0x7C0010842213E4213FF297E54210884210F8000 (n 0x7C00108422109F421084A52984210F8000F83E0 (n 0x7C00108422109F294A54210884210F8000F83E0 (f 0x7C00108422109F294A5297E54210884210F8000) (f 0x7C00108422109F294BF4210884210F8000F83E0)) (n 0x7C0010842213E4213FF294A54210884210F8000 (f 0x7C00108422109F42108842108C631F8000F83E0) z)) (n 0x7C0010842213E4213FF42108842108C631F8000 (n 0x7C0010842213E4213FF421084A52984210F8000 (f 0x7C0010842213E4213FF297FF4210884210F8000) z) (n 0x7C0010842213E4297E5297FF4210884210F8000 (f 0x7C0010842213E4294A5421084211F84210F8000) z)))))

theorem d_8_8_38 : Dead 20 G 8 8 t_8_8_38 := u_8_8 _ (by decide +kernel)

def t_8_8_39 : BinaryTree ℕ := (n 0x8421108422109F213E4421088421087E10F8000 (n 0x7C001085F2108442108842108C631F8000F83E0 (n 0x7C001085F21084213E4294A54210884210F8000 (n 0x7C001085F10BE221084294A54210884210F8000 (n 0x7C0010842213E4297E54210884210F8000F801F (f 0x7C0010842213E4297E5421084211F84210F8000) (f 0x7C0010842213E4421084211F842108C631F8000)) (n 0x7C001085F10BE22108442108842108C631F8000 (f 0x7C001085F10BE221084421084A52984210F8000) z)) (n 0x7C001085F21084294A5297E54210884210F8000 (n 0x7C001085F21084213E4421084A52984210F8000 (f 0x7C001085F21084213E4297E54210884210F8000) (f 0x7C001085F21084213E442108842108C631F8000)) (n 0x7C001085F21084421084A52984210F8000F83E0 (f 0x7C001085F21084294A54210884210F8000F83E0) z))) (n 0x8421087E11085F21084421088421087E10F8000 (n 0x7C0010BE221084294A5421084211F84210F8000 (n 0x7C0010BE210BFF21084421084A52984210F8000 (f 0x7C0010BE210BFF21084294A54210884210F8000) (f 0x7C0010BE210BFF2108442108842108C631F8000)) (n 0x8421087E1108422109F421088421087E10F8000 (f 0x7C0010BE221084421084211F842108C631F8000) z)) (n 0x84211084221084421084211F87E10F8000F83E0 (n 0x84211084221084213E4421084211F87E10F8000 (f 0x84211084210BE22109F421088421087E10F8000) z) (n 0x842110842210844211F8421087E10F8000F83E0 (f 0x842110842210844210887E10F8000F83E0F83FF) z)))) (n 0x843F1084210BE221084421088421087E10F8000 (n 0x842110BE210BFF21084421088421087E10F8000 (n 0x84211085F10BE221084421088421087E10F8000 (n 0x842110842213E4213FF421088421087E10F8000 (f 0x8421108422109F421088421087E10F8000F83E0) (f 0x842110842213E4421084211F8421087E10F8000)) (n 0x84211085F21084421088421087E10F8000F83E0 (f 0x84211085F21084213E4421088421087E10F8000) z)) (n 0x843F0FC211084210BE2210844210884210F8000 (n 0x843F087E10FC2110842210844210884210F8000 (f 0x842110BE221084421084211F8421087E10F8000) (f 0x843F087E11084221084421088421087E10F8000)) (n 0x843F0FC2110842210844210884210F8000F83E0 (f 0x843F0FC211084221084213E44210884210F8000) z))) (n 0x87E10FC211084221084421084211F84210F8000 (n 0x87E1087FF1084221084421088421087E10F8000 (n 0x843F1084221084421088421087E10F8000F83E0 (f 0x843F1084221084213E4421088421087E10F8000) (f 0x87E1087FF0FC2110842210844210884210F8000)) (n 0x87E10FC2110842210842109F4210884210F8000 (f 0x87E10FC21108421085F210844210884210F8000) z)) (n 0xFC2110842210842109F4210884210F8000F83E0 (n 0x87E11084221084421084211F8421087E10F8000 (f 0x87E10FC2110842210844210884210F8000F801F) z) (n 0xFC2110842210844210884210F8000F801FF83E0 (f 0xFC211084221084213E4421084211F84210F8000) z)))))

theorem d_8_8_39 : Dead 20 G 8 8 t_8_8_39 := u_8_8 _ (by decide +kernel)

def T_8_8 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C0008421210844290887E10F8000, t_8_8_0), (0x1F003E007C0010842210844A10884210F8842, t_8_8_1), (0x1F003E007C00210844210887E108FE31F8842, t_8_8_2), (0x1F003E007C00421086B5AD739CE84210F8000, t_8_8_3), (0x1F003E00FC0010842210844A10884210F8000, t_8_8_4), (0x1F003E010842210842FCA54210887E10F8000, t_8_8_5), (0x1F07C000800010BE2210844210887E10F8000, t_8_8_6), (0x1F07C0008421210844290884210F8000F83E0, t_8_8_7), (0x1F07C00087E1213E4318C64210884210F8000, t_8_8_8), (0x1F07C0010BE221084297E54210884210F8000, t_8_8_9), (0x1F0842110842213E442108843F087E10F8000, t_8_8_10), (0x1F0FC211084221084213E44210887E10F8000, t_8_8_11), (0x3E00080008421210844211F8421087E10F8000, t_8_8_12), (0x3E007C00080001085F421086318C84210F8000, t_8_8_13), (0x3E007C000842110842421186319C84210F8000, t_8_8_14), (0x3E007C00084211085F210844A10884210F8000, t_8_8_15), (0x3E007C00084211285F210844210884210F8000, t_8_8_16), (0x3E007C0008421210844211F5295F84210F8000, t_8_8_17), (0x3E007C0008421213FF31BFF4210884210F8000, t_8_8_18), (0x3E007C000843F108424210884210A1084F8000, t_8_8_19), (0x3E007C00087E11085F210844210887E10F8000, t_8_8_20), (0x3E007C001084221084294A54210884210F8010, t_8_8_21), (0x3E007C00108422109F42108842108C7F1F8000, t_8_8_22), (0x3E007C00108522108442108842108C631F8000, t_8_8_23), (0x3E007C001085F294A5318DF4210884210F8000, t_8_8_24), (0x3E007C002109F294BF4210884210F8000F8842, t_8_8_25), (0x3E00842110842210844211F87E10F8000FA11F, t_8_8_26), (0x3E0084211085F210844210887E10F8000FFE10, t_8_8_27), (0x3E0087FF1084221084421088421087E10F8000, t_8_8_28), (0x3E01085F21084421088421087E108C631F8000, t_8_8_29), (0x3FF07C00087E1210844210884210F8000F8842, t_8_8_30), (0x7C0008421087E11085F421086318C84210F8000, t_8_8_31), (0x7C000842110842421086319F84210F8000F83E0, t_8_8_32), (0x7C000842110BE210BFF210844210887E10F8000, t_8_8_33), (0x7C000842110BFF210844210884210F8000F83E0, t_8_8_34), (0x7C000843F087E110842213E44210884210F8000, t_8_8_35), (0x7C00087E1087FF21084318C64210884210F8000, t_8_8_36), (0x7C00087E11085F210844210884210F8000F9084, t_8_8_37), (0x7C0010842213E4297E5297FF4210884210F8000, t_8_8_38), (0xFC2110842210844210884210F8000F801FF83E0, t_8_8_39)]

theorem D_8_8 : ∀ p ∈ T_8_8, Dead 20 G 8 8 p.2 := dcons d_8_8_0 (dcons d_8_8_1 (dcons d_8_8_2 (dcons d_8_8_3 (dcons d_8_8_4 (dcons d_8_8_5 (dcons d_8_8_6 (dcons d_8_8_7 (dcons d_8_8_8 (dcons d_8_8_9 (dcons d_8_8_10 (dcons d_8_8_11 (dcons d_8_8_12 (dcons d_8_8_13 (dcons d_8_8_14 (dcons d_8_8_15 (dcons d_8_8_16 (dcons d_8_8_17 (dcons d_8_8_18 (dcons d_8_8_19 (dcons d_8_8_20 (dcons d_8_8_21 (dcons d_8_8_22 (dcons d_8_8_23 (dcons d_8_8_24 (dcons d_8_8_25 (dcons d_8_8_26 (dcons d_8_8_27 (dcons d_8_8_28 (dcons d_8_8_29 (dcons d_8_8_30 (dcons d_8_8_31 (dcons d_8_8_32 (dcons d_8_8_33 (dcons d_8_8_34 (dcons d_8_8_35 (dcons d_8_8_36 (dcons d_8_8_37 (dcons d_8_8_38 (dcons d_8_8_39 dnil)))))))))))))))))))))))))))))))))))))))

def a_8_9 : List (List (ℕ × BinaryTree ℕ)) := [T_7_8]

theorem u_8_9 (t : BinaryTree ℕ) (hc : chunk 20 9 180 1 36 1 PR9 SN9 PX PY a_8_9 t = true) : Dead 20 G 8 9 t :=
  chunk_use (n := 7) (k := 7) hc rfl rfl hSN9 rfl hPR9 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 D_7_8)

def t_8_9_0 : BinaryTree ℕ := (n 0x1F003E00FC2110BE2210844210884210F8000FFC00 (n 0x1F003E00842110842210844210887E10FA108FFE10 (n 0x1F003E007C000FFE1210844210884210F8000F8842 (n 0x1F003E007C0008421213E44210887E10F8000F8842 (n 0x1F003E007C0008421210844210887E10F8000F8BE2 (n 0x1F003E007C0008421210844210884210F8BE2FFC00 (f 0x1F003E007C0008421108426318CA5294C6318F8000) (f 0x1F003E007C0008421210844210884210F8BE2FFC42)) (n 0x1F003E007C0008421213E44210884210F8842FFC00 (f 0x1F003E007C0008421210844210887E10F8842F8BE2) z)) (n 0x1F003E007C000FC21210844210884210F8000F8BE2 (n 0x1F003E007C00087E1210844210884210F8842FFC00 (f 0x1F003E007C00084216318C739CE84210C6318F8000) (f 0x1F003E007C00087E1210844210887E10F8000F8842)) (n 0x1F003E007C000FC21213E44210884210F8000F8842 (f 0x1F003E007C000FC21210844210884210F8842F8BE2) z))) (n 0x1F003E007C00318C6421084A52984210A5294F8000 (n 0x1F003E007C0021084294A55294A84210C6318F8000 (n 0x1F003E007C0010842421086318C84210AD6B5F8000 (f 0x1F003E007C0010842294A56318C84210C6318F8000) (f 0x1F003E007C00108426318C6B5AD84210C6318F8000)) (n 0x1F003E007C00294A5318C64210884210C6318F8000 (f 0x1F003E007C0021084421085294A84210AD6B5F8000) z)) (n 0x1F003E007FE008421210844210884210F8842FFC00 (n 0x1F003E007C00421086318C739CE842108C631F8000 (f 0x1F003E007C00318C6421086318C842108C631F8000) z) (n 0x1F003E00842110842210844210887E10F83E0FFE10 (f 0x1F003E00842110842210844210887E10F83E0FFC00) z)))) (n 0x1F003E00842121084318C64210887E10C7F18F8000 (n 0x1F003E00842110842213E44210887E10F8000FFC00 (n 0x1F003E00842110842210846318C87E10C6318F8000 (n 0x1F003E008421108422108442108A7E94C7F18F8000 (f 0x1F003E00842110842210844210887FF0F8000FFE10) (f 0x1F003E008421108422108442108C7F18F8000FFE10)) (n 0x1F003E008421108422108487E10C7F18F8000FA108 (f 0x1F003E00842110842210846318C87E10C7F18F8000) z)) (n 0x1F003E00842110BE2210844210887E10F8000FFC00 (n 0x1F003E00842110842421086318C87E10A7E94F8000 (f 0x1F003E00842110842213E44210887E10F8000FFE10) (f 0x1F003E00842110842421086318C87E10F8000FFE10)) (n 0x1F003E00842121084318C64210887E10C6318F8000 (f 0x1F003E00842110BE2210844210887E10F8000FFE10) z))) (n 0x1F003E0087E110842210844210887E10F8000FFC00 (n 0x1F003E008421210844210887E10C7F18F8000F8842 (n 0x1F003E00842121084421085294A87E10F8000FFE10 (f 0x1F003E00842121084421085294A87E10A7E94F8000) (f 0x1F003E008421210844210887E1087FF0F8000F8842)) (n 0x1F003E008421421086318C739CE8421087E10F8000 (f 0x1F003E008421318C6421086318C8421087E10F8000) z)) (n 0x1F003E00FC2110842210844210884210F83E0FFC00 (n 0x1F003E00FC210FFE1210844210884210F8000F8842 (f 0x1F003E0087E110842210844210887E10F8000FFE10) z) (n 0x1F003E00FC2110842213E44210884210F8000FFC00 (f 0x1F003E00FC2110842210844210887E10F8000F83E0) z))))) (n 0x1F07C000842110BE2210844210887E10F8000F8BE2 (n 0x1F07C000842110842213E44210884210F93E4FFC00 (n 0x1F003E010842294A5421086318C8421087E10F8000 (n 0x1F003E01084221084421086318C87E108FE31F8000 (n 0x1F003E01084221084294A54210887E10C6318F8000 (f 0x1F003E00FFE110842210844210884210F8000FFC00) (f 0x1F003E01084221084294A54210887E10C7F18F8000)) (n 0x1F003E010842210844210887E108FE31F8000FA108 (f 0x1F003E010842210844210887E108FE31F8000F83E0) z)) (n 0x1F07C0007FE008421210844210884210F8000F8BE2 (n 0x1F003E021084294A5421085294A8421087E10F8000 (f 0x1F003E010842421086318C6B5AD8421087E10F8000) (f 0x1F003E021084318C6421084A5298421087E10F8000)) (n 0x1F07C000842110842213E44210884210F93E4FA108 (f 0x1F07C000842110842213E44210884210F83E0FFC00) z))) (n 0x1F07C00084211084227FE44210884210F8000F93E4 (n 0x1F07C000842110842213E46318C84210C6318F8000 (n 0x1F07C000842110842213E44210887E10F8000F93E4 (f 0x1F07C000842110842213E44210887E10F8000F83E0) (f 0x1F07C000842110842213E442108A53F4C6318F8000)) (n 0x1F07C000842110842213E4633EC84210F8000FA108 (f 0x1F07C000842110842213E4633EC84210C6318F8000) z)) (n 0x1F07C000842110BE2210844210884210F83E0FFC00 (n 0x1F07C00084211084242108633EC84210F8000F93E4 (f 0x1F07C00084211084242108633EC84210A53F4F8000) z) (n 0x1F07C000842110BE2210844210887E10F8000F83E0 (f 0x1F07C000842110BE2210844210884210F8BE2FFC00) z)))) (n 0x1F07C00087E110842210844210887E10F8000F83E0 (n 0x1F07C0008421213E431BE64210884210F8000FA108 (n 0x1F07C0008421210844210887E10F8000F83E0F8BE2 (n 0x1F07C000842121084213E45294A84210C6318F8000 (f 0x1F07C000842110BE2213E44210884210F8000FFC00) (f 0x1F07C0008421210844210884210F83E0F8BE2FFC00)) (n 0x1F07C0008421213E431BE64210884210C6318F8000 (f 0x1F07C0008421213E427FE44210884210F8000F8842) z)) (n 0x1F07C0008421213E442108633EC84210F8000F8842 (n 0x1F07C0008421213E4421085294A84210F8000F93E4 (f 0x1F07C0008421213E431BE64210884210F8000FFC00) z) (n 0x1F07C00087E110842210844210884210F83E0FFC00 (f 0x1F07C00087E10FFE1210844210884210F8000F8842) z))) (n 0x1F07C000FC21210844210884210F8000F83E0F8BE2 (n 0x1F07C000FC2110842213E44210884210F8000F93E4 (n 0x1F07C00087E110BE2210844210884210F8000FFC00 (f 0x1F07C00087E110842213E44210884210F8000FFC00) (f 0x1F07C000FC2110842213E44210884210F8000F83E0)) (n 0x1F07C000FC2110BE2210844210884210F8000F8BE2 (f 0x1F07C000FC2110BE2210844210884210F8000F83E0) z)) (n 0x1F07C0010842213E4297E54210884210F8000FA108 (n 0x1F07C0010842213E4297E54210884210C6318F8000 (f 0x1F07C000FFE110842210844210884210F8000F83E0) z) (n 0x1F07C0010842213E4421086318C842108C631F8000 (f 0x1F07C0010842213E4297E54210884210F8000FFC00) z))))))

theorem d_8_9_0 : Dead 20 G 8 9 t_8_9_0 := u_8_9 _ (by decide +kernel)

def t_8_9_1 : BinaryTree ℕ := (n 0x3E007C000FC2110BE2210844210884210F8000F801F (n 0x3E007C0008421108422109F6319F84210C6318F8000 (n 0x3E0003FF07C0008421210844210884210F8842FFC00 (n 0x1F0842110842210844210887E1087FF0F8000F83E0 (n 0x1F07FE00842110BE2210844210884210F8000FFC00 (n 0x1F07C0021084213E4421085294A842108C631F8000 (f 0x1F07C0010842213E442108633EC842108C631F8000) (f 0x1F07FE00842110842210844210884210F83E0FFC00)) (n 0x1F084211084221084213E44210887E10C7F18F8000 (f 0x1F084211084221084213E44210887E10C6318F8000) z)) (n 0x1F0842110842213E442108633EC8421087E10F8000 (n 0x1F0842110842213E427FE44210884210F8000FFC00 (f 0x1F0842110842210844210887E10C7F18F8000F83E0) (f 0x1F0842110842213E4421086318C8421087E10F8000)) (n 0x1F1084221084213E4421084A5298421087E10F8000 (f 0x1F0842121084213E4421085294A8421087E10F8000) z))) (n 0x3E007C0007FE008421210844210884210F8000F885F (n 0x3E0003FF0842110842210844210887E10F8000FFC00 (n 0x3E0003FF07C0008421210844210887E10F8000F8842 (f 0x3E0003FF07C0008421210844210884210F8842FFC42) (f 0x3E0003FF07C000FC21210844210884210F8000F8842)) (n 0x3E0003FF0FC2110842210844210884210F8000FFC00 (f 0x3E0003FF0842110842210844210887E10F8000FFE10) z)) (n 0x3E007C000842110842210846319F84210C631FF8000 (n 0x3E007C000842110842210846319F84210C6318F8000 (f 0x3E007C000842110842210844211FA5294C6318F8000) z) (n 0x3E007C0008421108422109F6318C84210C6318F8000 (f 0x3E007C0008421108422109F42108A5294C6318F8000) z)))) (n 0x3E007C0008421210842109F5294A84210C6318F8000 (n 0x3E007C00084211085F2108442108A5294C6318F8000 (n 0x3E007C0008421108426318C6319F84210C6318F8000 (n 0x3E007C000842110842213E44210887E10F8000F801F (f 0x3E007C000842110842213E44210884210F801FFFC00) (f 0x3E007C000842110842421086319F84210A5294F8000)) (n 0x3E007C00084211085F210844210887E10F8000F83E0 (f 0x3E007C00084211085F210844210884210F83E0FFC00) z)) (n 0x3E007C000842110BE2210844210884210F801FFFC00 (n 0x3E007C00084211085F213E44210884210F8000FFC00 (f 0x3E007C00084211085F210846318C84210C6318F8000) (f 0x3E007C00084211085F421086318C84210A5294F8000)) (n 0x3E007C000842110BFF210844210884210F8000FFC00 (f 0x3E007C000842110BE2210844210887E10F8000F801F) z))) (n 0x3E007C0008421318C6421084211F84210A5294F8000 (n 0x3E007C000842121084421085295F84210A5294F8000 (n 0x3E007C000842121084318C64211F84210C631FF8000 (f 0x3E007C000842121084318C64211F84210C6318F8000) (f 0x3E007C000842121084318DF4210884210C6318F8000)) (n 0x3E007C00084212109F421085294A84210A5294F8000 (f 0x3E007C00084212109F318DF4210884210C6318F8000) z)) (n 0x3E007C00087E11085F210844210884210F8000FFC00 (n 0x3E007C00087E110842210844210887E10F8000F801F (f 0x3E007C00087E110842210844210884210F801FFFC00) z) (n 0x3E007C000FC211085F210844210884210F8000F83E0 (f 0x3E007C000FC2110842213E44210884210F8000F801F) z))))) (n 0x3E008421108422109F421086319F8421087E10F8000 (n 0x3E007C001085F21084421086318C842108C631F8000 (n 0x3E007C00108422109F294BF4210884210C6318F8000 (n 0x3E007C001084221084421084211F84210AD6B5F8000 (n 0x3E007C001084221084294A54211F84210C6318F8000 (f 0x3E007C000FFE110842210844210884210F8000F801F) (f 0x3E007C001084221084294A54211F84210C631FF8000)) (n 0x3E007C00108422109F294A54210884210C6318F8000 (f 0x3E007C001084221084421086319F842108C631F8000) z)) (n 0x3E007C0010842421086318C6319F842108C631F8000 (n 0x3E007C00108422109F421086318C842108C631F8000 (f 0x3E007C00108422109F421084A52984210A5294F8000) (f 0x3E007C00108422109F421086319F842108C631F8000)) (n 0x3E007C001085F21084421084A52984210A5294F8000 (f 0x3E007C001085F21084294A54210884210C6318F8000) z))) (n 0x3E0084211084221084421084211F87E10F8000FFE10 (n 0x3E00842110842210842109F4210887E10C6318F8000 (n 0x3E007C0021084318C6421084211F842108C631F8000 (f 0x3E007C00210842109F421085294A842108C631F8000) (f 0x3E007FE0084211085F210844210884210F8000FFC00)) (n 0x3E0084211084221084421084211F87E10A7E94F8000 (f 0x3E00842110842210842109F4210887E10C7F18F8000) z)) (n 0x3E00842110842210844210887E10C7F18F8000F801F (n 0x3E00842110842210844210887E1087FF0F8000F801F (f 0x3E0084211084221084421086319F8421087E10F8000) z) (n 0x3E008421108422109F421086318C8421087E10F8000 (f 0x3E00842110842210844211F6319F8421087E10F8000) z)))) (n 0x7C000842110842210844210887E10F8000F83E0F83FF (n 0x3FF07C0007FE008421210844210884210F8000F8842 (n 0x3E00842121084318C6421084211F8421087E10F8000 (n 0x3E0084211085F21084421086318C8421087E10F8000 (f 0x3E00842110842421086318C6319F8421087E10F8000) (f 0x3E008421210842109F421085294A8421087E10F8000)) (n 0x3E01084221084294A5421084211F8421087E10F8000 (f 0x3E010842210842109F421084A5298421087E10F8000) z)) (n 0x7C0007FE00842110BE2210844210884210F8000F801F (n 0x3FF07C000FC2110842210844210884210F8000F83E0 (f 0x3FF07C000842110842210844210887E10F8000F83E0) (f 0x7C0007FE0084211085F210844210884210F8000F83E0)) (n 0x7C000842110842210844210884210F83E0F83FFFFC00 (f 0x7C00084211084221084213E44211F84210C6318F8000) z))) (n 0x7C000842110842213E442108633EC84210F8000F801F (n 0x7C000842110842213E4213FF4210884210F8000FFC00 (n 0x7C000842110842213E4213FF4210884210C6318F8000 (f 0x7C0008421108422109F213E44210884210C6318F8000) (f 0x7C000842110842213E4213FF4210884210F8000FA108)) (n 0x7C000842110842213E4421084211F84210F8000F93E4 (f 0x7C000842110842213E4421084211F84210A53F4F8000) z)) (n 0x7C000FC2110842210844210884210F8000F83E0F83FF (n 0x7C000842110BE210BFF210844210884210F8000FFC00 (f 0x7C00084211085F21084213E44210884210C6318F8000) z) (n 0x84211084221084213E4421084211F8421087E10F8000 (f 0x7C001084221084213E4421084211F842108C631F8000) z))))))

theorem d_8_9_1 : Dead 20 G 8 9 t_8_9_1 := u_8_9 _ (by decide +kernel)

def T_8_9 : List (ℕ × BinaryTree ℕ) := [(0x1F07C0010842213E4421086318C842108C631F8000, t_8_9_0), (0x84211084221084213E4421084211F8421087E10F8000, t_8_9_1)]

theorem D_8_9 : ∀ p ∈ T_8_9, Dead 20 G 8 9 p.2 := dcons d_8_9_0 (dcons d_8_9_1 dnil)

def a_9_7 : List (List (ℕ × BinaryTree ℕ)) := [T_8_6, T_8_7, T_8_7, T_8_8]

theorem u_9_7 (t : BinaryTree ℕ) (hc : chunk 20 7 140 4 21 4 PR7 SN7 PX PY a_9_7 t = true) : Dead 20 G 9 7 t :=
  chunk_use (n := 5) (k := 8) hc rfl rfl hSN7 rfl hPR7 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_8_6 D_8_7 D_8_8)

def t_9_7_0 : BinaryTree ℕ := (n 0x3E0084211085F210844210887E10F8000 (n 0x1F0842110BE2210844210887E10F8000 (n 0x1F003E00FC21210844210884210F8842 (f 0x1F003E008421210844210887E10F8842) (f 0x1F0842110842213E44210887E10F8000)) (n 0x3E008421108422109F4210887E10F8000 (f 0x3E00842110842210844211F87E10F8000) z)) (n 0x7C000843F10BE2210844210884210F8000 (n 0x7C000842110BE22109F4210884210F8000 (f 0x7C00084211085F213E44210884210F8000) (f 0x7C000843F10842213E44210884210F8000)) (n 0x7C00087E11085F210844210884210F8000 (f 0x7C00087E1108422109F4210884210F8000) z)))

theorem d_9_7_0 : Dead 20 G 9 7 t_9_7_0 := u_9_7 _ (by decide +kernel)

def T_9_7 : List (ℕ × BinaryTree ℕ) := [(0x7C00087E11085F210844210884210F8000, t_9_7_0)]

theorem D_9_7 : ∀ p ∈ T_9_7, Dead 20 G 9 7 p.2 := dcons d_9_7_0 dnil

def a_9_8 : List (List (ℕ × BinaryTree ℕ)) := [T_8_7, T_8_8, T_8_8, T_8_9]

theorem u_9_8 (t : BinaryTree ℕ) (hc : chunk 20 8 160 3 28 4 PR8 SN8 PX PY a_9_8 t = true) : Dead 20 G 9 8 t :=
  chunk_use (n := 6) (k := 8) hc rfl rfl hSN8 rfl hPR8 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_8_7 D_8_8 D_8_9)

def t_9_8_0 : BinaryTree ℕ := (n 0x1F003E007C00108424A5296318C84210F8000 (n 0x1F003E007C0008421210844210884210F8800 (n 0x1007C000842110BE2210844210884210F8000 (n 0x10003E00FC2110842210844210884210F8000 (n 0x10003E00842110842210844210887E10F8000 (f 0x10003E007C0008421210844210884210F8842) z) (f 0x1007C000842110842213E44210884210F8000)) (n 0x1F003E0008000FC21210844210884210F8000 (n 0x1F003E00080008421210844210887E10F8000 (f 0x1007C00087E110842210844210884210F8000) z) (f 0x1F003E007C0008000210844210884210F8842))) (n 0x1F003E007C00084215294A6318C84210F8000 (n 0x1F003E007C0008421218844210884210F8000 (n 0x1F003E007C0008421210844290884210F8000 (f 0x1F003E007C0008421210844210887E10F8842) z) (f 0x1F003E007C0008421421086318C84210F8842)) (n 0x1F003E007C0010842210844A10884210F8000 (n 0x1F003E007C001084221084421088C210F8000 (f 0x1F003E007C000FC21210844210884210F8842) z) (f 0x1F003E007C0010842290844210884210F8000)))) (n 0x1F003E008421108422109F4210887E10F8000 (n 0x1F003E007C00294A5318C64210884210F8000 (n 0x1F003E007C002108442108842108C631F8842 (n 0x1F003E007C0021084421084A52984210F8842 (f 0x1F003E007C0021084294A54210884210F8842) z) (f 0x1F003E007C00210844A5295294A84210F8000)) (n 0x1F003E00842110842210844210887E10F8842 (n 0x1F003E0084210FC21210844210884210F8842 (f 0x1F003E00800010842210844210887E10F8000) z) (f 0x1F003E00842110842210844211F87E10F8000))) (n 0x1F003E00842121084318C64210887E10F8000 (n 0x1F003E0084211085F210844210887E10F8000 (n 0x1F003E00842110842421086318C87E10F8000 (f 0x1F003E00842110842213E44210887E10F8000) z) (f 0x1F003E00842110BE2210844210887E10F8000)) (n 0x1F003E00842121084421088421087E10F8842 (f 0x1F003E00842121084421085294A87E10F8000) (f 0x1F003E008421210844210887E10F8000F8842)))))

theorem d_9_8_0 : Dead 20 G 9 8 t_9_8_0 := u_9_8 _ (by decide +kernel)

def t_9_8_1 : BinaryTree ℕ := (n 0x1F07C00083E010842210844210884210F8000 (n 0x1F003E01084221084294A54210887E10F8000 (n 0x1F003E00FC2110842210844210887E10F8000 (n 0x1F003E00FC0010842210844210884210F8000 (n 0x1F003E0087E110842210844210887E10F8000 (f 0x1F003E00843F10842210844210887E10F8000) z) (f 0x1F003E00FC2110842210844210884210F8842)) (n 0x1F003E00FC2121084421085294A84210F8000 (n 0x1F003E00FC2121084318C64210884210F8000 (f 0x1F003E00FC2110842421086318C84210F8000) z) (f 0x1F003E00FC21210844210884210F8000F8842))) (n 0x1F0080007C0008421213E44210884210F8000 (n 0x1F003E010842210844210887E108C631F8000 (n 0x1F003E0108422108442108842108FE31F8000 (f 0x1F003E01084221084421084A52987E10F8000) z) (f 0x1F003E010842210844210887E108FE31F8000)) (n 0x1F07C000800010842213E44210884210F8000 (n 0x1F00BE007C0008421210844210884210F8000 (f 0x1F0080007C00087E1210844210884210F8000) z) (f 0x1F07C000800010BE2210844210884210F8000)))) (n 0x1F07C00084212108431BE64210884210F8000 (n 0x1F07C000842110BE2210844210887E10F8000 (n 0x1F07C00084211085F213E44210884210F8000 (n 0x1F07C000842110842213E44210887E10F8000 (f 0x1F07C0008421087E1210844210884210F8842) z) (f 0x1F07C000842110BE2210844210884210F8842)) (n 0x1F07C000842110BE2421086318C84210F8000 (n 0x1F07C000842110BE2213E44210884210F8000 (f 0x1F07C000842110BE22109F4210884210F8000) z) (f 0x1F07C000842121084213E44210884210F8842))) (n 0x1F07C0008421213E431BE64210884210F8000 (n 0x1F07C0008421210844210884210F8842F8BE2 (n 0x1F07C0008421210844210884210F83E0F8842 (f 0x1F07C0008421210844210884210F8000F8BE2) z) (f 0x1F07C0008421213E4318C64210884210F8000)) (n 0x1F07C0008421213E44210884210F8000F8842 (f 0x1F07C0008421213E4421085294A84210F8000) (f 0x1F07C000843F10842213E44210884210F8000)))))

theorem d_9_8_1 : Dead 20 G 9 8 t_9_8_1 := u_9_8 _ (by decide +kernel)

def t_9_8_2 : BinaryTree ℕ := (n 0x1F084211084210BE2210844210887E10F8000 (n 0x1F07C000FC2110842213E44210884210F8000 (n 0x1F07C00087E11085F210844210884210F8000 (n 0x1F07C00087E110842213E44210884210F8000 (n 0x1F07C00087E1108422109F4210884210F8000 (f 0x1F07C000843F10BE2210844210884210F8000) z) (f 0x1F07C00087E110842421086318C84210F8000)) (n 0x1F07C00087E121084421085294A84210F8000 (n 0x1F07C00087E121084318C64210884210F8000 (f 0x1F07C00087E110BE2210844210884210F8000) z) (f 0x1F07C00087E1210844210884210F8000F8842))) (n 0x1F07C0010842213E4421084A52984210F8000 (n 0x1F07C0010842213E4294A54210884210F8000 (n 0x1F07C001084221084297E54210884210F8000 (f 0x1F07C000FC2110BE2210844210884210F8000) z) (f 0x1F07C0010842213E4297E54210884210F8000)) (n 0x1F07C0010BE221084421084A52984210F8000 (n 0x1F07C0010BE221084294A54210884210F8000 (f 0x1F07C0010842213E442108842108C631F8000) z) (f 0x1F07C0010BE22108442108842108C631F8000)))) (n 0x3E0003FF07C0008421210844210884210F8842 (n 0x1F087E10FC2110842210844210884210F8000 (n 0x1F0842110842213E4421088421087E10F8000 (n 0x1F0842110842210844210887E10F8000F83E0 (f 0x1F084211084221084213E44210887E10F8000) z) (f 0x1F0842110BE221084421088421087E10F8000)) (n 0x1F0FC211084221084213E44210884210F8000 (n 0x1F0FC211084210BE2210844210884210F8000 (f 0x1F087E11084221084421088421087E10F8000) z) (f 0x1F0FC2110842210844210884210F8000F83E0))) (n 0x3E00080007C000843F210844210884210F8000 (n 0x3E00080007C0008421210844211F84210F8000 (n 0x3E0003FF0FC2110842210844210884210F8000 (f 0x3E0003FF0842110842210844210887E10F8000) z) (f 0x3E00080007C00084212109F4210884210F8000)) (n 0x3E007C000800010842210844211F84210F8000 (f 0x3E00081F07C0008421210844210884210F8000) (f 0x3E007C0008000108422109F4210884210F8000)))))

theorem d_9_8_2 : Dead 20 G 9 8 t_9_8_2 := u_9_8 _ (by decide +kernel)

def t_9_8_3 : BinaryTree ℕ := (n 0x3E007C00084211085F213E44210884210F8000 (n 0x3E007C000842110842213E44211F84210F8000 (n 0x3E007C000842110842210844211884210F8000 (n 0x3E007C00084210843F210844210884210F8842 (n 0x3E007C000801F10842210844210884210F8000 (f 0x3E007C00080001085F210844210884210F8000) z) (f 0x3E007C000842110842210844210884210F8010)) (n 0x3E007C0008421108422109F4210887E10F8000 (n 0x3E007C000842110842210944210884210F8000 (f 0x3E007C000842110842210844211F87E10F8000) z) (f 0x3E007C0008421108422109F4211F84210F8000))) (n 0x3E007C000842110852210844210884210F8000 (n 0x3E007C0008421108424211F6318C84210F8000 (n 0x3E007C000842110842421086319F84210F8000 (f 0x3E007C000842110842213FF4210884210F8000) z) (f 0x3E007C0008421108424211F6319F84210F8000)) (n 0x3E007C00084211085F210844211F84210F8000 (n 0x3E007C00084211085F210844210887E10F8000 (f 0x3E007C00084211085F210844210884210F8842) z) (f 0x3E007C00084211085F2109F4210884210F8000)))) (n 0x3E007C0008421210844210884210F8000F885F (n 0x3E007C0008421210842109F4210884210F8842 (n 0x3E007C000842110BE22109F4210884210F8000 (n 0x3E007C000842110BE2210844211F84210F8000 (f 0x3E007C00084211085F421086318C84210F8000) z) (f 0x3E007C000842110BFF210844210884210F8000)) (n 0x3E007C000842121084421084211F84210F8842 (n 0x3E007C000842121084318DF4210884210F8000 (f 0x3E007C000842121084318C64211F84210F8000) z) (f 0x3E007C000842121084421085295F84210F8000))) (n 0x3E007C0008421210844211F84210F8000F8842 (n 0x3E007C0008421210844211F5294A84210F8000 (n 0x3E007C0008421210844210884210F8842F885F (f 0x3E007C0008421210844210884210F801FF8842) z) (f 0x3E007C0008421210844211F5295F84210F8000)) (n 0x3E007C00084212109F318DF4210884210F8000 (f 0x3E007C00084212109F318C64210884210F8000) (f 0x3E007C00084212109F421085294A84210F8000)))))

theorem d_9_8_3 : Dead 20 G 9 8 t_9_8_3 := u_9_8 _ (by decide +kernel)

def t_9_8_4 : BinaryTree ℕ := (n 0x3E007C001084221084294BF4210884210F8000 (n 0x3E007C000843F21084421085294A84210F8000 (n 0x3E007C000843F10842213E44210884210F8000 (n 0x3E007C000843F10842210844211F84210F8000 (n 0x3E007C000843110842210844210884210F8000 (f 0x3E007C00084212109F4210884210F8000F8842) z) (f 0x3E007C000843F108422109F4210884210F8000)) (n 0x3E007C000843F10BE2210844210884210F8000 (n 0x3E007C000843F1085F210844210884210F8000 (f 0x3E007C000843F10842421086318C84210F8000) z) (f 0x3E007C000843F21084318C64210884210F8000))) (n 0x3E007C00087FF10842210844210884210F8000 (n 0x3E007C00087E1108422109F4210884210F8000 (n 0x3E007C00087E110842210844211F84210F8000 (f 0x3E007C000843F210844210884210F8000F8842) z) (f 0x3E007C00087E11085F210844210884210F8000)) (n 0x3E007C000FC211085F210844210884210F8000 (n 0x3E007C000FC21108422109F4210884210F8000 (f 0x3E007C000FC2110842210844211F84210F8000) z) (f 0x3E007C001084221084294A54211F84210F8000)))) (n 0x3E007C001085F21084421084A52984210F8000 (n 0x3E007C00108422109F294A54210884210F8000 (n 0x3E007C0010842210844211F4A53F84210F8000 (n 0x3E007C0010842210844211F4A52984210F8000 (f 0x3E007C001084221084421084A53F84210F8000) z) (f 0x3E007C0010842210844211F842108C631F8000)) (n 0x3E007C00108422109F42108842108C631F8000 (n 0x3E007C00108422109F421084A52984210F8000 (f 0x3E007C00108422109F294BF4210884210F8000) z) (f 0x3E007C001085F21084294A54210884210F8000))) (n 0x3E00842110842210844210887E10F8000F801F (n 0x3E00842110842210842109F4210887E10F8000 (n 0x3E008421108421085F210844210887E10F8000 (f 0x3E007C001085F2108442108842108C631F8000) z) (f 0x3E0084211084221084421084211F87E10F8000)) (n 0x3E008421108422109F421088421087E10F8000 (f 0x3E00842110842210844211F8421087E10F8000) (f 0x3E0084211085F21084421088421087E10F8000)))))

theorem d_9_8_4 : Dead 20 G 9 8 t_9_8_4 := u_9_8 _ (by decide +kernel)

def t_9_8_5 : BinaryTree ℕ := (n 0x7C0008421108422109F4210884210F8000F83E0 (n 0x3FF07C00087E110842210844210884210F8000 (n 0x3E00FC211084221084421084211F84210F8000 (n 0x3E00FC21108421085F210844210884210F8000 (n 0x3E00843F1084221084421088421087E10F8000 (f 0x3E00843F0FC2110842210844210884210F8000) z) (f 0x3E00FC2110842210842109F4210884210F8000)) (n 0x3FF07C000842110842213E44210884210F8000 (n 0x3F007C000842110842210844210884210F8000 (f 0x3E00FC2110842210844210884210F8000F801F) z) (f 0x3FF07C000842110BE2210844210884210F8000))) (n 0x7C0008421108421085F213E44210884210F8000 (n 0x7C0008421087E1108422109F4210884210F8000 (n 0x7C00084210843F10BE2210844210884210F8000 (f 0x7C00084210843F10842213E44210884210F8000) z) (f 0x7C0008421087E11085F210844210884210F8000)) (n 0x7C000842110842210844211F84210F8000F83E0 (n 0x7C000842110842210844210884210F801FF83E0 (f 0x7C00084211084210BE22109F4210884210F8000) z) (f 0x7C0008421108422109F213E44210884210F8000)))) (n 0x7C000842110BE2210844210884210F8000F801F (n 0x7C00084211085F21084213E44210884210F8000 (n 0x7C000842110842213E44210884210F8000F801F (n 0x7C000842110842213E4421084211F84210F8000 (f 0x7C000842110842213E4213FF4210884210F8000) z) (f 0x7C00084211085F10BE2210844210884210F8000)) (n 0x7C000842110BE2210842109F4210884210F8000 (n 0x7C000842110BE210BFF210844210884210F8000 (f 0x7C00084211085F210844210884210F8000F83E0) z) (f 0x7C000842110BE221084421084211F84210F8000))) (n 0x7C00087E1087FF10842210844210884210F8000 (n 0x7C000843F1084221084213E44210884210F8000 (n 0x7C000843F1084210BE2210844210884210F8000 (f 0x7C000843F087E110842210844210884210F8000) z) (f 0x7C000843F10842210844210884210F8000F83E0)) (n 0x7C00087E11084221084421084211F84210F8000 (n 0x7C00087E110842210842109F4210884210F8000 (f 0x7C00087E1108421085F210844210884210F8000) z) (f 0x7C00087E110842210844210884210F8000F801F)))))

theorem d_9_8_5 : Dead 20 G 9 8 t_9_8_5 := u_9_8 _ (by decide +kernel)

def T_9_8 : List (ℕ × BinaryTree ℕ) := [(0x1F003E008421210844210887E10F8000F8842, t_9_8_0), (0x1F07C000843F10842213E44210884210F8000, t_9_8_1), (0x3E007C0008000108422109F4210884210F8000, t_9_8_2), (0x3E007C00084212109F421085294A84210F8000, t_9_8_3), (0x3E0084211085F21084421088421087E10F8000, t_9_8_4), (0x7C00087E110842210844210884210F8000F801F, t_9_8_5)]

theorem D_9_8 : ∀ p ∈ T_9_8, Dead 20 G 9 8 p.2 := dcons d_9_8_0 (dcons d_9_8_1 (dcons d_9_8_2 (dcons d_9_8_3 (dcons d_9_8_4 (dcons d_9_8_5 dnil)))))

def a_9_9 : List (List (ℕ × BinaryTree ℕ)) := [T_8_8, T_8_9, T_8_9]

theorem u_9_9 (t : BinaryTree ℕ) (hc : chunk 20 9 180 2 36 3 PR9 SN9 PX PY a_9_9 t = true) : Dead 20 G 9 9 t :=
  chunk_use (n := 7) (k := 8) hc rfl rfl hSN9 rfl hPR9 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 D_8_8 D_8_9)

def t_9_9_0 : BinaryTree ℕ := (n 0x10003E007C000842110BE2210844210884210F8000 (n 0x10003E007C000842110842210844210887E10F8000 (n 0x10003E007C000800010842210844210884210F8000 (n 0x4003E007C00084211085F210844210884210F8000 (n 0x2003E007C00084211085F210844210884210F8000 (f 0x1003E007C00084211085F210844210884210F8000) z) (n 0x10003E00080007C0008421210844210884210F8000 (f 0x8003E007C00084211085F210844210884210F8000) z)) (n 0x10003E007C000842110842210844210884210F8842 (n 0x10003E007C000842110842210844210884210F8010 (f 0x10003E007C000842110842210844210884210F8000) z) (f 0x10003E007C00084211084221084421088421FF8000))) (n 0x10003E007C0008421108422109F4210884210F8000 (n 0x10003E007C000842110842210844211F84210F8000 (n 0x10003E007C000842110842210844211884210F8000 (f 0x10003E007C0008421108422108442108C6318F8000) z) (f 0x10003E007C000842110842210944210884210F8000)) (n 0x10003E007C000842110852210844210884210F8000 (n 0x10003E007C000842110842421086318C84210F8000 (f 0x10003E007C000842110842213E44210884210F8000) z) (f 0x10003E007C00084211085F210844210884210F8000)))) (n 0x10003E007C100842110842210844210884210F8000 (n 0x10003E007C00087E110842210844210884210F8000 (n 0x10003E007C0008421210844210884210F8000F8842 (n 0x10003E007C000842121084421085294A84210F8000 (f 0x10003E007C000842121084318C64210884210F8000) z) (n 0x10003E007C000843F10842210844210884210F8000 (f 0x10003E007C000843110842210844210884210F8000) z)) (n 0x10003E007C001084221084421084A52984210F8000 (n 0x10003E007C001084221084294A54210884210F8000 (f 0x10003E007C000FC2110842210844210884210F8000) z) (f 0x10003E007C00108422108442108842108C631F8000))) (n 0x1007C00084211084210BE2210844210884210F8000 (n 0x10003F007C000842110842210844210884210F8000 (n 0x10003E0084211084221084421088421087E10F8000 (f 0x10003E0084210FC2110842210844210884210F8000) z) (f 0x1007C0008421087E110842210844210884210F8000)) (n 0x11003E007C000842110842210844210884210F8000 (n 0x1007C000842110842210844210884210F8000F83E0 (f 0x1007C00084211084221084213E44210884210F8000) z) (f 0x11003E007C00108422108442108842108C631F8000)))))

theorem d_9_9_0 : Dead 20 G 9 9 t_9_9_0 := u_9_9 _ (by decide +kernel)

def t_9_9_1 : BinaryTree ℕ := (n 0x1F003E00080007C000FC21210844210884210F8000 (n 0x1F003E00080007C0008421210844210884A10F8000 (n 0x1F0030007C000842110842210844210884210F8000 (n 0x18003E007C000842110842210844210884210F8000 (n 0x14003E007C000842110842210844210884210F8000 (f 0x12003E007C000842110842210844210884210F8000) z) (n 0x1F0010007C000842110BE2210844210884210F8000 (f 0x1F00100003E007C0008421108426318C84210F8000) z)) (n 0x1F003E00080007C0008421210844210884210F8800 (n 0x1F003E00080007C0008421210844210884210F8000 (f 0x1F003E00080007C0008000210844210884210F8000) z) (f 0x1F003E00080007C0008421210844210884210F8842))) (n 0x1F003E00080007C0008421218844210884210F8000 (n 0x1F003E00080007C0008421210844290884210F8000 (n 0x1F003E00080007C0008421210844211F84210F8000 (f 0x1F003E00080007C0008421210844210887E10F8000) z) (n 0x1F003E00080007C0008421213E44210884210F8000 (f 0x1F003E00080007C00084212109F4210884210F8000) z)) (n 0x1F003E00080007C00087E1210844210884210F8000 (n 0x1F003E00080007C000843F210844210884210F8000 (f 0x1F003E00080007C0008421421086318C84210F8000) z) (f 0x1F003E00080007C0008C21210844210884210F8000)))) (n 0x1F003E000BE007C0008421210844210884210F8000 (n 0x1F003E0008000842121084421088421087E10F8000 (n 0x1F003E00080007C002108442108842108C631F8000 (n 0x1F003E00080007C0021084421084A52984210F8000 (f 0x1F003E00080007C0021084294A54210884210F8000) z) (n 0x1F003E0008000842117C42210844210884210F8000 (f 0x1F003E000800084210FC21210844210884210F8000) z)) (n 0x1F003E00081F07C0008421210844210884210F8000 (n 0x1F003E00080207C0008421210844210884210F8000 (f 0x1F003E00080008421210844210884210F8000FFC00) z) (f 0x1F003E00084007C0008421210844210884210F8000))) (n 0x1F003E007C000800010842210844210884210F8421 (n 0x1F003E00280007C0008421210844210884210F8000 (n 0x1F003E00180007C0008421210844210884210F8000 (f 0x1F003E00100007C0010842294A54210884210F8000) z) (f 0x1F003E007C000800010842210844210884210F8000)) (n 0x1F003E007C00080001084221084421088C210F8000 (n 0x1F003E007C000800010842210844210887E10F8000 (f 0x1F003E007C000800010842210844210884210F8842) z) (f 0x1F003E007C000800010842210844211F84210F8000)))))

theorem d_9_9_1 : Dead 20 G 9 9 t_9_9_1 := u_9_9 _ (by decide +kernel)

def t_9_9_2 : BinaryTree ℕ := (n 0x1F003E007C000842110842210844210884210F8010 (n 0x1F003E007C0008000210844210884210F8000F8842 (n 0x1F003E007C00080001085F210844210884210F8000 (n 0x1F003E007C000800010842213E44210884210F8000 (n 0x1F003E007C0008000108422109F4210884210F8000 (f 0x1F003E007C000800010842210844A10884210F8000) z) (n 0x1F003E007C000800010842421086318C84210F8000 (f 0x1F003E007C000800010842290844210884210F8000) z)) (n 0x1F003E007C000800021084318C64210884210F8000 (n 0x1F003E007C000800018842210844210884210F8000 (f 0x1F003E007C000800010BE2210844210884210F8000) z) (f 0x1F003E007C000800021084421085294A84210F8000))) (n 0x1F003E007C000840010842210844210884210F8000 (n 0x1F003E007C000802010842210844210884210F8000 (n 0x1F003E007C000801F10842210844210884210F8000 (f 0x1F003E007C000800110842210844210884210F8000) z) (f 0x1F003E007C00083E010842210844210884210F8000)) (n 0x1F003E007C000842110842210004210884210F8000 (n 0x1F003E007C000842110800210844210884210F8000 (f 0x1F003E007C00084210FC21210844210884210F8842) z) (f 0x1F003E007C000842110842210844210884210F8002)))) (n 0x1F003E007C000842110842210844210886210F8000 (n 0x1F003E007C000842110842210844210884210FA000 (n 0x1F003E007C000842110842210844210884210F8200 (n 0x1F003E007C000842110842210844210884210F8100 (f 0x1F003E007C000842110842210844210884210F8040) z) (n 0x1F003E007C000842110842210844210884210F9000 (f 0x1F003E007C000842110842210844210884210F8800) z)) (n 0x1F003E007C000842110842210844210884A10F8000 (n 0x1F003E007C000842110842210844210884610F8000 (f 0x1F003E007C000842110842210844210884310F8000) z) (f 0x1F003E007C000842110842210844210885210F8000))) (n 0x1F003E007C000842110842210844210984210F8000 (n 0x1F003E007C0008421108422108442108A4210F8000 (n 0x1F003E007C00084211084221084421088C210F8000 (f 0x1F003E007C000842110842210844210887E10F8842) z) (f 0x1F003E007C0008421108422108442108C4210F8000)) (n 0x1F003E007C000842110842210844211884210F8000 (n 0x1F003E007C000842110842210844210C84210F8000 (f 0x1F003E007C000842110842210844210A84210F8000) z) (f 0x1F003E007C000842110842210844211F87E10F8000)))))

theorem d_9_9_2 : Dead 20 G 9 9 t_9_9_2 := u_9_9 _ (by decide +kernel)

def t_9_9_3 : BinaryTree ℕ := (n 0x1F003E007C000842110842290844210884210F8000 (n 0x1F003E007C0008421108422109F4210887E10F8000 (n 0x1F003E007C0008421108422108484210C2108F8000 (n 0x1F003E007C000842110842210844310884210F8000 (n 0x1F003E007C000842110842210844290884210F8000 (f 0x1F003E007C000842110842210844230884210F8000) z) (n 0x1F003E007C000842110842210846210884210F8000 (f 0x1F003E007C000842110842210844A10884210F8000) z)) (n 0x1F003E007C0008421108422108C4210884210F8000 (n 0x1F003E007C000842110842210864210884210F8000 (f 0x1F003E007C000842110842210854210884210F8000) z) (f 0x1F003E007C000842110842210944210884210F8000))) (n 0x1F003E007C000842110842213E44210887E10F8000 (n 0x1F003E007C000842110842210C44210884210F8000 (n 0x1F003E007C000842110842210A44210884210F8000 (f 0x1F003E007C0008421108422109F4211F84210F8000) z) (n 0x1F003E007C000842110842212844210884210F8000 (f 0x1F003E007C000842110842211844210884210F8000) z)) (n 0x1F003E007C000842110842218844210884210F8000 (n 0x1F003E007C000842110842213FF4210884210F8000 (f 0x1F003E007C000842110842213E44211F84210F8000) z) (f 0x1F003E007C000842110842230844210884210F8000)))) (n 0x1F003E007C0008421108425294A6318C84210F8000 (n 0x1F003E007C0008421108424210884210A1084F8000 (n 0x1F003E007C000842110842421086318C87E10F8000 (n 0x1F003E007C000842110842421086318C84210F8842 (f 0x1F003E007C000842110842421086108484210F8000) z) (n 0x1F003E007C00084211084242108633EC84210F8000 (f 0x1F003E007C000842110842421086319F84210F8000) z)) (n 0x1F003E007C00084211084247D086318C84210F8000 (n 0x1F003E007C0008421108424211F6319F84210F8000 (f 0x1F003E007C0008421108424211F6318C84210F8000) z) (f 0x1F003E007C0008421108424A5296318C84210F8000))) (n 0x1F003E007C00084211084A210844210884210F8000 (n 0x1F003E007C000842110843210844210884210F8000 (n 0x1F003E007C0008421108426318C84210F8000FA108 (f 0x1F003E007C0008421108426318C84210C6318F8000) z) (f 0x1F003E007C000842110846210844210884210F8000)) (n 0x1F003E007C00084211085F210844210887E10F8000 (n 0x1F003E007C00084211085F210844210884210F8842 (f 0x1F003E007C000842110852210844210884210F8000) z) (f 0x1F003E007C00084211085F210844211F84210F8000)))))

theorem d_9_9_3 : Dead 20 G 9 9 t_9_9_3 := u_9_9 _ (by decide +kernel)

def t_9_9_4 : BinaryTree ℕ := (n 0x1F003E007C00084212108427C844210884210F8842 (n 0x1F003E007C000842110BE22109F4210884210F8000 (n 0x1F003E007C000842110942210844210884210F8000 (n 0x1F003E007C00084211085F421086318C84210F8000 (n 0x1F003E007C00084211085F213E44210884210F8000 (f 0x1F003E007C00084211085F2109F4210884210F8000) z) (n 0x1F003E007C0008421108C2210844210884210F8000 (f 0x1F003E007C000842110862210844210884210F8000) z)) (n 0x1F003E007C000842110BE2210844210887E10F8000 (n 0x1F003E007C000842110BE2210844210884210F8842 (f 0x1F003E007C000842110A42210844210884210F8000) z) (f 0x1F003E007C000842110BE2210844211F84210F8000))) (n 0x1F003E007C000842112842210844210884210F8000 (n 0x1F003E007C000842110BFF210844210884210F8000 (n 0x1F003E007C000842110BE2421086318C84210F8000 (f 0x1F003E007C000842110BE2213E44210884210F8000) z) (f 0x1F003E007C000842111842210844210884210F8000)) (n 0x1F003E007C000842120000318C64210884210F8000 (n 0x1F003E007C000842118842210844210884210F8000 (f 0x1F003E007C000842117C42210844210884210F8842) z) (f 0x1F003E007C000842121084218844210884210F8000)))) (n 0x1F003E007C000842121084421085294A87E10F8000 (n 0x1F003E007C00084212108431BE64210884210F8000 (n 0x1F003E007C000842121084318C64210887E10F8000 (n 0x1F003E007C000842121084318C64210884210F8842 (f 0x1F003E007C000842121084308424210884210F8000) z) (n 0x1F003E007C000842121084318DF4210884210F8000 (f 0x1F003E007C000842121084318C64211F84210F8000) z)) (n 0x1F003E007C000842121084421085084284210F8000 (n 0x1F003E007C0008421210844210847D0884210F8842 (f 0x1F003E007C000842121084421084290884210F8000) z) (f 0x1F003E007C000842121084421085294A84210F8842))) (n 0x1F003E007C000842121084421088421087E10F8842 (n 0x1F003E007C000842121084421086318C84210F8842 (n 0x1F003E007C0008421210844210852BEA84210F8000 (f 0x1F003E007C000842121084421085295F84210F8000) z) (f 0x1F003E007C00084212108442108739CE84210F8000)) (n 0x1F003E007C0008421210844210884210F8000F885F (n 0x1F003E007C0008421210844210884210F8000F8800 (f 0x1F003E007C000842121084421088421090842F8000) z) (f 0x1F003E007C0008421210844210884210F8000F8BE2)))))

theorem d_9_9_4 : Dead 20 G 9 9 t_9_9_4 := u_9_9 _ (by decide +kernel)

def t_9_9_5 : BinaryTree ℕ := (n 0x1F003E007C0008421210845294A84210C6318F8000 (n 0x1F003E007C0008421210844210884210F8842FC210 (n 0x1F003E007C0008421210844210884210F8842F8C63 (n 0x1F003E007C0008421210844210884210F8421F8842 (n 0x1F003E007C0008421210844210884210F8000FA94A (f 0x1F003E007C0008421210844210884210F8000F98C6) z) (n 0x1F003E007C0008421210844210884210F8842F8BE2 (f 0x1F003E007C0008421210844210884210F8842F885F) z)) (n 0x1F003E007C0008421210844210884210F8842FA108 (n 0x1F003E007C0008421210844210884210F8842F98C6 (f 0x1F003E007C0008421210844210884210F8842F9084) z) (f 0x1F003E007C0008421210844210884210F8842FA94A))) (n 0x1F003E007C0008421210844211F5295F84210F8000 (n 0x1F003E007C0008421210844210884210F8842FFC42 (n 0x1F003E007C0008421210844210884210F8842FFC00 (f 0x1F003E007C0008421210844210884210F8842FCA52) z) (n 0x1F003E007C0008421210844211F5294A84210F8000 (f 0x1F003E007C0008421210844210887E10F8000F8842) z)) (n 0x1F003E007C0008421210844A5295294A84210F8000 (n 0x1F003E007C00084212108447D085294A84210F8000 (f 0x1F003E007C0008421210844211F84210F8000F8842) z) (f 0x1F003E007C0008421210845294A6318C84210F8000)))) (n 0x1F003E007C0008421318C6421086318C84210F8000 (n 0x1F003E007C0008421213E431BE64210884210F8000 (n 0x1F003E007C00084212109F421085294A84210F8000 (n 0x1F003E007C00084212109F318DF4210884210F8000 (f 0x1F003E007C00084212109F318C64210884210F8000) z) (n 0x1F003E007C0008421213E4318C64210884210F8000 (f 0x1F003E007C00084212109F4210884210F8000F8842) z)) (n 0x1F003E007C000842127C84318C64210884210F8000 (n 0x1F003E007C0008421213E44210884210F8000F8842 (f 0x1F003E007C0008421213E4421085294A84210F8000) z) (f 0x1F003E007C0008421294A5318C64210884210F8000))) (n 0x1F003E007C000842310842210844210884210F8000 (n 0x1F003E007C0008421421086318C739CE84210F8000 (n 0x1F003E007C0008421421085294A6318C84210F8000 (f 0x1F003E007C0008421318C64210884210A5294F8000) z) (f 0x1F003E007C0008421421086318C84210F8000F8842)) (n 0x1F003E007C000843110842210844210884210F8000 (n 0x1F003E007C000842910842210844210884210F8000 (f 0x1F003E007C000842510842210844210884210F8000) z) (f 0x1F003E007C000843F10842210844210887E10F8000)))))

theorem d_9_9_5 : Dead 20 G 9 9 t_9_9_5 := u_9_9 _ (by decide +kernel)

def t_9_9_6 : BinaryTree ℕ := (n 0x1F003E007C00087E121084421085294A84210F8000 (n 0x1F003E007C00084A110842210844210884210F8000 (n 0x1F003E007C000843F10BE2210844210884210F8000 (n 0x1F003E007C000843F10842213E44210884210F8000 (n 0x1F003E007C000843F108422109F4210884210F8000 (f 0x1F003E007C000843F10842210844211F84210F8000) z) (n 0x1F003E007C000843F1085F210844210884210F8000 (f 0x1F003E007C000843F10842421086318C84210F8000) z)) (n 0x1F003E007C000843F210844210884210F8000F8842 (n 0x1F003E007C000843F21084421085294A84210F8000 (f 0x1F003E007C000843F21084318C64210884210F8000) z) (f 0x1F003E007C000846110842210844210884210F8000))) (n 0x1F003E007C00087E110842213E44210884210F8000 (n 0x1F003E007C00087E110842210844210887E10F8000 (n 0x1F003E007C000862110842210844210884210F8000 (f 0x1F003E007C000852110842210844210884210F8000) z) (n 0x1F003E007C00087E1108422109F4210884210F8000 (f 0x1F003E007C00087E110842210844211F84210F8000) z)) (n 0x1F003E007C00087E110BE2210844210884210F8000 (n 0x1F003E007C00087E11085F210844210884210F8000 (f 0x1F003E007C00087E110842421086318C84210F8000) z) (f 0x1F003E007C00087E121084318C64210884210F8000)))) (n 0x1F003E007C000FC21108422109F4210884210F8000 (n 0x1F003E007C000C42110842210844210884210F8000 (n 0x1F003E007C0008C2110842210844210884210F8000 (n 0x1F003E007C00087FF10842210844210884210F8000 (f 0x1F003E007C00087E1210844210884210F8000F8842) z) (n 0x1F003E007C000A42110842210844210884210F8000 (f 0x1F003E007C000942110842210844210884210F8000) z)) (n 0x1F003E007C000FC2110842210844210887E10F8000 (n 0x1F003E007C000FC2110842210844210884210F8842 (f 0x1F003E007C000FC0010842210844210884210F8000) z) (f 0x1F003E007C000FC2110842210844211F84210F8000))) (n 0x1F003E007C000FC2121084318C64210884210F8000 (n 0x1F003E007C000FC211085F210844210884210F8000 (n 0x1F003E007C000FC2110842421086318C84210F8000 (f 0x1F003E007C000FC2110842213E44210884210F8000) z) (f 0x1F003E007C000FC2110BE2210844210884210F8000)) (n 0x1F003E007C000FC3F10842210844210884210F8000 (n 0x1F003E007C000FC21210844210884210F8000F8842 (f 0x1F003E007C000FC2121084421085294A84210F8000) z) (f 0x1F003E007C000FFE110842210844210884210F8000)))))

theorem d_9_9_6 : Dead 20 G 9 9 t_9_9_6 := u_9_9 _ (by decide +kernel)

def t_9_9_7 : BinaryTree ℕ := (n 0x1F003E007C00108422108442108842108C210F8000 (n 0x1F003E007C001084221084421084842184210F8000 (n 0x1F003E007C001084221084294A54211F84210F8000 (n 0x1F003E007C001084221084290844210884210F8000 (n 0x1F003E007C001084221084284214210884210F8000 (f 0x1F003E007C001084221084280004210884210F8000) z) (n 0x1F003E007C001084221084294A54210887E10F8000 (f 0x1F003E007C001084221084294A54210884210F8842) z)) (n 0x1F003E007C0010842210842FCA54210884210F8000 (n 0x1F003E007C001084221084297E54210884210F8000 (f 0x1F003E007C001084221084294BF4210884210F8000) z) (f 0x1F003E007C001084221084421084800084210F8000))) (n 0x1F003E007C001084221084421084A7E984210F8000 (n 0x1F003E007C001084221084421084A52987E10F8000 (n 0x1F003E007C001084221084421084A52984210F8842 (f 0x1F003E007C001084221084421084A10884210F8000) z) (f 0x1F003E007C001084221084421084A53F84210F8000)) (n 0x1F003E007C001084221084421088421088000F8000 (n 0x1F003E007C001084221084421086B5AD84210F8000 (f 0x1F003E007C001084221084421084FD2984210F8000) z) (f 0x1F003E007C001084221084421088421088421F8000)))) (n 0x1F003E007C001084221084421088C631C6318F8000 (n 0x1F003E007C0010842210844210884210CE739F8000 (n 0x1F003E007C00108422108442108842108C7F1F8000 (n 0x1F003E007C00108422108442108842108C63FF8000 (f 0x1F003E007C00108422108442108842108C631F8842) z) (n 0x1F003E007C0010842210844210884210AD6B5F8000 (f 0x1F003E007C00108422108442108842108FE31F8000) z)) (n 0x1F003E007C001084221084421088C63194A52F8000 (n 0x1F003E007C0010842210844210887E108FE31F8000 (f 0x1F003E007C0010842210844210887E108C631F8000) z) (f 0x1F003E007C001084221084421088C631A5294F8000))) (n 0x1F003E007C0010842210844A5295294A84210F8000 (n 0x1F003E007C0010842210844211F4A53F84210F8000 (n 0x1F003E007C0010842210844211F4A52984210F8000 (f 0x1F003E007C001084221084421088C631F8000FC210) z) (f 0x1F003E007C0010842210844211F842108C631F8000)) (n 0x1F003E007C0010842210844A52984210F8000FA108 (n 0x1F003E007C0010842210844A52984210C6318F8000 (f 0x1F003E007C0010842210844A5296318C84210F8000) z) (f 0x1F003E007C00108422109F294A54210884210F8000)))))

theorem d_9_9_7 : Dead 20 G 9 9 t_9_9_7 := u_9_9 _ (by decide +kernel)

def t_9_9_8 : BinaryTree ℕ := (n 0x1F003E007C0021084294A5421085294A84210F8000 (n 0x1F003E007C0010842294A54210884210F8000F9084 (n 0x1F003E007C0010842213E4421084A52984210F8000 (n 0x1F003E007C00108422109F42108842108C631F8000 (n 0x1F003E007C00108422109F421084A52984210F8000 (f 0x1F003E007C00108422109F294BF4210884210F8000) z) (n 0x1F003E007C0010842213E4297E54210884210F8000 (f 0x1F003E007C0010842213E4294A54210884210F8000) z)) (n 0x1F003E007C0010842294A5421086318C84210F8000 (n 0x1F003E007C0010842294A5318C64210884210F8000 (f 0x1F003E007C0010842213E442108842108C631F8000) z) (f 0x1F003E007C0010842294A54210884210A5294F8000))) (n 0x1F003E007C001085F2108442108842108C631F8000 (n 0x1F003E007C0010842421086318C842108C631F8000 (n 0x1F003E007C0010842421086318C6B5AD84210F8000 (f 0x1F003E007C0010842421084A5296318C84210F8000) z) (n 0x1F003E007C001085F21084421084A52984210F8000 (f 0x1F003E007C001085F21084294A54210884210F8000) z)) (n 0x1F003E007C0010BE22108442108842108C631F8000 (n 0x1F003E007C0010BE221084421084A52984210F8000 (f 0x1F003E007C0010BE221084294A54210884210F8000) z) (f 0x1F003E007C0021084294A5318C64210884210F8000)))) (n 0x1F003E007D000842110842210844210884210F8000 (n 0x1F003E007C0021084421085294A842108C631F8000 (n 0x1F003E007C0021084318C642108842108C631F8000 (n 0x1F003E007C0021084318C6421084A52984210F8000 (f 0x1F003E007C0021084294A54210884210F8000F8842) z) (n 0x1F003E007C0021084421084A52984210F8000F8842 (f 0x1F003E007C0021084421084A5295294A84210F8000) z)) (n 0x1F003E007C100842110842210844210884210F8000 (n 0x1F003E007C010842110842210844210884210F8000 (f 0x1F003E007C002108442108842108C631F8000F8842) z) (f 0x1F003E007C200842110842210844210884210F8000))) (n 0x1F003E0084210FC0010842210844210884210F8000 (n 0x1F003E0080000FC2110842210844210884210F8000 (n 0x1F003E0080000FC0010842210844210884210F8000 (f 0x1F003E007E000842110842210844210884210F8000) z) (f 0x1F003E0080001084221084421088421087E10F8000)) (n 0x1F003E0084210FC2110842421086318C84210F8000 (n 0x1F003E0084210FC2110842210844210887E10F8000 (f 0x1F003E0084210FC2110842210844210884210F8842) z) (f 0x1F003E0084210FC2121084318C64210884210F8000)))))

theorem d_9_9_8 : Dead 20 G 9 9 t_9_9_8 := u_9_9 _ (by decide +kernel)

def t_9_9_9 : BinaryTree ℕ := (n 0x1F003E00842110842210844210887E10F8000F83E0 (n 0x1F003E008421108422108442108842108FE31F8000 (n 0x1F003E00842110842210844210847C0084210F8000 (n 0x1F003E0084211084217C42210844210887E10F8000 (n 0x1F003E0084210FC21210844210884210F8000F8842 (f 0x1F003E0084210FC2121084421085294A84210F8000) z) (n 0x1F003E008421108422108427C844210887E10F8000 (f 0x1F003E008421108422108427C004210884210F8000) z)) (n 0x1F003E0084211084221084421088421087C00F8000 (n 0x1F003E0084211084221084421086318C87E10F8000 (f 0x1F003E00842110842210844210847D0887E10F8000) z) (f 0x1F003E0084211084221084421088421087E10F8842))) (n 0x1F003E00842110842210844210887E108FE31F8000 (n 0x1F003E00842110842210844210887E1087E1FF8000 (n 0x1F003E008421108422108442108843F087E10F8000 (f 0x1F003E0084211084221084421088421F87E10F8000) z) (f 0x1F003E00842110842210844210887E1087FF0F8000)) (n 0x1F003E00842110842210844210887E10C6318F8000 (n 0x1F003E00842110842210844210887E10A7E94F8000 (f 0x1F003E00842110842210844210887E1097E52F8000) z) (f 0x1F003E00842110842210844210887E10C7F18F8000)))) (n 0x1F003E00842121084318C6421088421087E10F8000 (n 0x1F003E008421108422109F421088421087E10F8000 (n 0x1F003E00842110842210844210887E10F8000FFC00 (n 0x1F003E00842110842210844210887E10F8000FC210 (f 0x1F003E00842110842210844210887E10F8000FA108) z) (n 0x1F003E00842110842210844211F8421087E10F8000 (f 0x1F003E00842110842210844210887E10F8000FFE10) z)) (n 0x1F003E0084211085F21084421088421087E10F8000 (n 0x1F003E00842110842421086318C8421087E10F8000 (f 0x1F003E00842110842213E4421088421087E10F8000) z) (f 0x1F003E00842110BE221084421088421087E10F8000))) (n 0x1F003E0087E10FC2110842210844210884210F8000 (n 0x1F003E00843F0FC2110842210844210884210F8000 (n 0x1F003E00842121084421088421087E10F8000F8842 (f 0x1F003E00842121084421085294A8421087E10F8000) z) (f 0x1F003E00843F1084221084421088421087E10F8000)) (n 0x1F003E00FC210FFE110842210844210884210F8000 (n 0x1F003E00FC210FC3F10842210844210884210F8000 (f 0x1F003E0087E11084221084421088421087E10F8000) z) (f 0x1F003E00FC211084217C42210844210884210F8000)))))

theorem d_9_9_9 : Dead 20 G 9 9 t_9_9_9 := u_9_9 _ (by decide +kernel)

def t_9_9_10 : BinaryTree ℕ := (n 0x1F003E01084221084421088421087E108FE31F8000 (n 0x1F003E00FC21108422108442108842108FE31F8000 (n 0x1F003E00FC211084221084421084A52984210F8000 (n 0x1F003E00FC211084221084294A54210884210F8000 (n 0x1F003E00FC21108422108427C844210884210F8000 (f 0x1F003E00FC21108421FC63210844210884210F8000) z) (n 0x1F003E00FC2110842210844210847D0884210F8000 (f 0x1F003E00FC2110842210842FCA54210884210F8000) z)) (n 0x1F003E00FC211084221084421088421087E10F8000 (n 0x1F003E00FC211084221084421086318C84210F8000 (f 0x1F003E00FC211084221084421084FD2984210F8000) z) (f 0x1F003E00FC21108422108442108842108C631F8000))) (n 0x1F003E00FC2110842210844210884210F8000FFC00 (n 0x1F003E00FC2110842210844210884210F8000F9084 (n 0x1F003E00FC2110842210844210884210F8000F8842 (f 0x1F003E00FC2110842210844210884210F8000F8421) z) (n 0x1F003E00FC2110842210844210884210F8000FC210 (f 0x1F003E00FC2110842210844210884210F8000FA108) z)) (n 0x1F003E01084221084421084A5298421087E10F8000 (n 0x1F003E01084221084294A5421088421087E10F8000 (f 0x1F003E00FC2110842210844210884210F8000FFC21) z) (f 0x1F003E01084221084421088421087E108C631F8000)))) (n 0x1F0080007C0008421210844210884210F8000F83E0 (n 0x1F007E007C000842110842210844210884210F8000 (n 0x1F003E207C000842110842210844210884210F8000 (n 0x1F003E107C000842110842210844210884210F8000 (f 0x1F003E0108422108442108842108C6318FE31F8000) z) (n 0x1F003F007C000842110842210844210884210F8000 (f 0x1F003E407C000842110842210844210884210F8000) z)) (n 0x1F0080007C000842110BE2210844210884210F8000 (n 0x1F0080007C0008421087E1210844210884210F8000 (f 0x1F0080000BE007C0008421210844210884210F8000) z) (f 0x1F0080007C000842121084213E44210884210F8000))) (n 0x1F07C0007FE00842110BE2210844210884210F8000 (n 0x1F0200007C000842110BE2210844210884210F8000 (n 0x1F013E007C000842110842210844210884210F8000 (f 0x1F00BE007C000842110842210844210884210F8000) z) (f 0x1F023E007C000842110842210844210884210F8000)) (n 0x1F07C00080001084210BE2210844210884210F8000 (n 0x1F07C0008000087E110842210844210884210F8000 (f 0x1F07C0008000083E010842210844210884210F8000) z) (f 0x1F07C00080001084221084213E44210884210F8000)))))

theorem d_9_9_10 : Dead 20 G 9 9 t_9_9_10 := u_9_9 _ (by decide +kernel)

def t_9_9_11 : BinaryTree ℕ := (n 0x1F07C00084211084221084213E44210884210F8842 (n 0x1F07C0008421087E121084421085294A84210F8000 (n 0x1F07C0008421087E110842213E44210884210F8000 (n 0x1F07C00083E00842110842210844210884210F8000 (n 0x1F07C000802010842210844210884210F8000F83E0 (f 0x1F07C000800010842210844210884210F8000F83E0) z) (n 0x1F07C0008421087E1108422109F4210884210F8000 (f 0x1F07C0008421087E110842210844210884210F8842) z)) (n 0x1F07C0008421087E110BE2210844210884210F8000 (n 0x1F07C0008421087E11085F210844210884210F8000 (f 0x1F07C0008421087E110842421086318C84210F8000) z) (f 0x1F07C0008421087E121084318C64210884210F8000))) (n 0x1F07C00084211084210BE22109F4210884210F8000 (n 0x1F07C0008421103E010842210844210884210F8000 (n 0x1F07C00084210FC2110BE2210844210884210F8000 (f 0x1F07C0008421087E1210844210884210F8000F8842) z) (n 0x1F07C00084211084210BE2210844210887E10F8000 (f 0x1F07C00084211084210BE2210844210884210F8842) z)) (n 0x1F07C00084211084218FE3210844210884210F8000 (n 0x1F07C00084211084210BE2421086318C84210F8000 (f 0x1F07C00084211084210BE2213E44210884210F8000) z) (f 0x1F07C000842110842203E0210844210884210F8000)))) (n 0x1F07C000842110842210844210884210F83E0FA108 (n 0x1F07C000842110842210844210884210F8000F87E1 (n 0x1F07C0008421108422108431BE64210884210F8000 (n 0x1F07C00084211084221084297E54210884210F8000 (f 0x1F07C00084211084221084213E44210887E10F8000) z) (n 0x1F07C0008421108422108442108803E084210F8000 (f 0x1F07C00084211084221084403E04210884210F8000) z)) (n 0x1F07C000842110842210844210884210F801FF83E0 (n 0x1F07C000842110842210844210884210F8000F93E4 (f 0x1F07C000842110842210844210884210F8000F8BE2) z) (f 0x1F07C000842110842210844210884210F83E0F8842))) (n 0x1F07C000842110842210844211F84210F8000F83E0 (n 0x1F07C000842110842210844210884210F8842F8BE2 (n 0x1F07C000842110842210844210884210F83E0FFC00 (f 0x1F07C000842110842210844210884210F83E0FC210) z) (f 0x1F07C000842110842210844210887E10F8000F83E0)) (n 0x1F07C000842110842213E4213FF4210884210F8000 (n 0x1F07C0008421108422109F4210884210F8000F83E0 (f 0x1F07C0008421108422109F213E44210884210F8000) z) (f 0x1F07C000842110842213E427C844210884210F8000)))))

theorem d_9_9_11 : Dead 20 G 9 9 t_9_9_11 := u_9_9 _ (by decide +kernel)

def t_9_9_12 : BinaryTree ℕ := (n 0x1F07C000842110BE217FE2210844210884210F8000 (n 0x1F07C000842110842213E44210884210F8000F9084 (n 0x1F07C000842110842213E442108633EC84210F8000 (n 0x1F07C000842110842213E431BE64210884210F8000 (n 0x1F07C000842110842213E4297E54210884210F8000 (f 0x1F07C000842110842213E427FE44210884210F8000) z) (n 0x1F07C000842110842213E4421086318C84210F8000 (f 0x1F07C000842110842213E442108423E884210F8000) z)) (n 0x1F07C000842110842213E44210884210C6318F8000 (n 0x1F07C000842110842213E44210884210A53F4F8000 (f 0x1F07C000842110842213E44210884210843F0F8000) z) (f 0x1F07C000842110842213E44210884210F8000F83E0))) (n 0x1F07C00084211085F10BE2210844210884210F8000 (n 0x1F07C000842110842213E44210884210F8000FFC00 (n 0x1F07C000842110842213E44210884210F8000FA108 (f 0x1F07C000842110842213E44210884210F8000F93E4) z) (f 0x1F07C000842110842421086318C84210F8000F83E0)) (n 0x1F07C000842110BE210BFF210844210884210F8000 (n 0x1F07C00084211085F210844210884210F8000F83E0 (f 0x1F07C00084211085F21084213E44210884210F8000) z) (f 0x1F07C000842110BE217C42210844210884210F8000)))) (n 0x1F07C000842110BE2210844210884210843F0F8000 (n 0x1F07C000842110BE22108442108423E884210F8000 (n 0x1F07C000842110BE22108427C844210884210F8000 (n 0x1F07C000842110BE221084213E44210884210F8000 (f 0x1F07C000842110BE218FE3210844210884210F8000) z) (n 0x1F07C000842110BE22108431BE64210884210F8000 (f 0x1F07C000842110BE221084318C64210884210F8000) z)) (n 0x1F07C000842110BE2210844210852BEA84210F8000 (n 0x1F07C000842110BE221084421085294A84210F8000 (f 0x1F07C000842110BE2210844210847D0884210F8000) z) (f 0x1F07C000842110BE221084421086318C84210F8000))) (n 0x1F07C000842110BE2210844210884210F8000F8842 (n 0x1F07C000842110BE2210844210884210C6318F8000 (n 0x1F07C000842110BE221084421088421094BF2F8000 (f 0x1F07C000842110BE221084421088421087E10F8000) z) (f 0x1F07C000842110BE2210844210884210F8000F83E0)) (n 0x1F07C000842110BE2210844210884210F8000FFC00 (n 0x1F07C000842110BE2210844210884210F8000FA108 (f 0x1F07C000842110BE2210844210884210F8000F8BE2) z) (f 0x1F07C000842121084213E4318C64210884210F8000)))))

theorem d_9_9_12 : Dead 20 G 9 9 t_9_9_12 := u_9_9 _ (by decide +kernel)

def t_9_9_13 : BinaryTree ℕ := (n 0x1F07C00087E1108422108442108423E884210F8000 (n 0x1F07C000843F1084210BE2210844210884210F8000 (n 0x1F07C000842121084421085294A84210F8000F83E0 (n 0x1F07C000842121084213E44210884210F8000F8842 (n 0x1F07C000842121084213E4421085294A84210F8000 (f 0x1F07C000842121084213E431BE64210884210F8000) z) (n 0x1F07C000842121084318C64210884210F8000F83E0 (f 0x1F07C000842121084318C631BE64210884210F8000) z)) (n 0x1F07C0008421210844210884210F8000F8842F8BE2 (n 0x1F07C0008421210844210884210F8000F83E0F8BE2 (f 0x1F07C0008421210844210884210F8000F83E0F8842) z) (f 0x1F07C000843F087E110842210844210884210F8000))) (n 0x1F07C00087E11084210BE2210844210884210F8000 (n 0x1F07C00087E1087FF10842210844210884210F8000 (n 0x1F07C000843F10842210844210884210F8000F83E0 (f 0x1F07C000843F1084221084213E44210884210F8000) z) (n 0x1F07C00087E10FFE110842210844210884210F8000 (f 0x1F07C00087E10FC2110842210844210884210F8000) z)) (n 0x1F07C00087E11084221084294A54210884210F8000 (n 0x1F07C00087E11084221084213E44210884210F8000 (f 0x1F07C00087E11084218FE3210844210884210F8000) z) (f 0x1F07C00087E11084221084297E54210884210F8000)))) (n 0x1F07C00087E110842210844210884210F8000F9084 (n 0x1F07C00087E110842210844210884210C6318F8000 (n 0x1F07C00087E110842210844210884210843F0F8000 (n 0x1F07C00087E11084221084421084A7E984210F8000 (f 0x1F07C00087E11084221084421084A52984210F8000) z) (n 0x1F07C00087E1108422108442108842108C7F1F8000 (f 0x1F07C00087E1108422108442108842108C631F8000) z)) (n 0x1F07C00087E110842210844210884210F8000F87E1 (n 0x1F07C00087E110842210844210884210F8000F8421 (f 0x1F07C00087E110842210844210884210F8000F83E0) z) (f 0x1F07C00087E110842210844210884210F8000F8842))) (n 0x1F07C000FC2110842210844210884210F8000F83E0 (n 0x1F07C000FC211084210BE2210844210884210F8000 (n 0x1F07C00087E110842210844210884210F8000FC210 (f 0x1F07C00087E110842210844210884210F8000FA108) z) (f 0x1F07C000FC211084221084213E44210884210F8000)) (n 0x1F07C001084210BE22108442108842108C631F8000 (n 0x1F07C001084210BE221084421084A52984210F8000 (f 0x1F07C001084210BE221084294A54210884210F8000) z) (f 0x1F07C001084221084213E4294A54210884210F8000)))))

theorem d_9_9_13 : Dead 20 G 9 9 t_9_9_13 := u_9_9 _ (by decide +kernel)

def t_9_9_14 : BinaryTree ℕ := (n 0x9F003E007C000842110842210844210884210F8000 (n 0x1F084210FC211084221084213E44210884210F8000 (n 0x1F07C001084221084421084A52984210F8000F83E0 (n 0x1F07C001084221084213E442108842108C631F8000 (n 0x1F07C001084221084213E4421084A52984210F8000 (f 0x1F07C001084221084213E4297E54210884210F8000) z) (n 0x1F07C001084221084294A54210884210F8000F83E0 (f 0x1F07C001084221084294A5297E54210884210F8000) z)) (n 0x1F08421087E11084221084421088421087E10F8000 (n 0x1F08421087E10FC2110842210844210884210F8000 (f 0x1F07C00108422108442108842108C631F8000F83E0) z) (f 0x1F084210FC211084210BE2210844210884210F8000))) (n 0x20003E007C00084211085F210844210884210F8000 (n 0x1F084211084221084213E4421088421087E10F8000 (n 0x1F084211084210BE221084421088421087E10F8000 (f 0x1F084210FC2110842210844210884210F8000F83E0) z) (f 0x1F084211084221084421088421087E10F8000F83E0)) (n 0x5F003E007C000842110842210844210884210F8000 (n 0x40003E007C00084211085F210844210884210F8000 (f 0x3F003E007C000842110842210844210884210F8000) z) (f 0x80003E007C00084211085F210844210884210F8000)))) (n 0x3E0003FF07C000842110842210844210887E10F8000 (n 0x21F003E007C000842110842210844210884210F8000 (n 0x11F003E007C000842110842210844210884210F8000 (n 0x100003FF07C000842110842210844210884210F8000 (f 0x100003E007C00084211085F210844210884210F8000) z) (n 0x210003E007C000842110842210844210884210F8000 (f 0x200003E007C00084211085F210844210884210F8000) z)) (n 0x3E0003FF07C000800010842210844210884210F8000 (n 0x3E0003FF0080007C0008421210844210884210F8000 (f 0x3E0003F007C000842110842210844210884210F8000) z) (f 0x3E0003FF07C000842110842210844210884210F8842))) (n 0x3E0003FF07C000842110842421086318C84210F8000 (n 0x3E0003FF07C000842110842213E44210884210F8000 (n 0x3E0003FF07C0008421108422109F4210884210F8000 (f 0x3E0003FF07C000842110842210844211F84210F8000) z) (f 0x3E0003FF07C000842110842213FF4210884210F8000)) (n 0x3E0003FF07C000842110BFF210844210884210F8000 (n 0x3E0003FF07C000842110BE2210844210884210F8000 (f 0x3E0003FF07C00084211085F210844210884210F8000) z) (f 0x3E0003FF07C000842121084318C64210884210F8000)))))

theorem d_9_9_14 : Dead 20 G 9 9 t_9_9_14 := u_9_9 _ (by decide +kernel)

def t_9_9_15 : BinaryTree ℕ := (n 0x3E00101F07C000842110842210844210884210F8000 (n 0x3E0003FF084211084221084421088421087E10F8000 (n 0x3E0003FF07C000FC2110842210844210884210F8000 (n 0x3E0003FF07C000843F10842210844210884210F8000 (n 0x3E0003FF07C0008421210844210884210F8000F8842 (f 0x3E0003FF07C000842121084421085294A84210F8000) z) (n 0x3E0003FF07C00087FF10842210844210884210F8000 (f 0x3E0003FF07C00087E110842210844210884210F8000) z)) (n 0x3E0003FF07C00108422108442108842108C631F8000 (n 0x3E0003FF07C001084221084421084A52984210F8000 (f 0x3E0003FF07C001084221084294A54210884210F8000) z) (f 0x3E0003FF084210FC2110842210844210884210F8000))) (n 0x3E00080007C0008421210842109F4210884210F8000 (n 0x3E0008000081F07C0008421210844210884210F8000 (n 0x3E00041F07C000842110842210844210884210F8000 (f 0x3E00040007C00084211085F210844210884210F8000) z) (n 0x3E00080007C00084211085F210844210884210F8000 (f 0x3E00080007C00084210843F210844210884210F8000) z)) (n 0x3E00081F07C000842110842210844210884210F8000 (n 0x3E00080007C0008421210844210884210F8000F801F (f 0x3E00080007C000842121084421084211F84210F8000) z) (f 0x3E00100007C00084211085F210844210884210F8000)))) (n 0x3E007C00080001084221084421084211F84210F8000 (n 0x3E007C00080000801F10842210844210884210F8000 (n 0x3E00400007C00084211085F210844210884210F8000 (n 0x3E00201F07C000842110842210844210884210F8000 (f 0x3E00200007C00084211085F210844210884210F8000) z) (n 0x3E007C0007FE0084211085F210844210884210F8000 (f 0x3E007C0007C1F084211085F210844210884210F8000) z)) (n 0x3E007C0008000108421085F210844210884210F8000 (n 0x3E007C00080000843F10842210844210884210F8000 (f 0x3E007C0008000084211085F210844210884210F8000) z) (f 0x3E007C000800010842210842109F4210884210F8000))) (n 0x3E007C00084210843F10842210844210884210F8842 (n 0x3E007C000801F0842110842210844210884210F8000 (n 0x3E007C000800110842210844210884210F8000F801F (f 0x3E007C000800010842210844210884210F8000F801F) z) (f 0x3E007C00084210843110842210844210884210F8000)) (n 0x3E007C00084210843F10842213E44210884210F8000 (n 0x3E007C00084210843F108422109F4210884210F8000 (f 0x3E007C00084210843F10842210844211F84210F8000) z) (f 0x3E007C00084210843F10842421086318C84210F8000)))))

theorem d_9_9_15 : Dead 20 G 9 9 t_9_9_15 := u_9_9 _ (by decide +kernel)

def t_9_9_16 : BinaryTree ℕ := (n 0x3E007C00084211084221084210944210884210F8000 (n 0x3E007C00084211084210852210844210884210F8000 (n 0x3E007C0008421087E11085F210844210884210F8000 (n 0x3E007C00084210843F21084318C64210884210F8000 (n 0x3E007C00084210843F10BE2210844210884210F8000 (f 0x3E007C00084210843F1085F210844210884210F8000) z) (n 0x3E007C00084210843F210844210884210F8000F8842 (f 0x3E007C00084210843F21084421085294A84210F8000) z)) (n 0x3E007C0008421100001085F210844210884210F8000 (n 0x3E007C00084210FC211085F210844210884210F8000 (f 0x3E007C0008421087FF10842210844210884210F8000) z) (f 0x3E007C00084211001F10842210844210884210F8000))) (n 0x3E007C0008421108421085F421086318C84210F8000 (n 0x3E007C0008421108421085F210844211F84210F8000 (n 0x3E007C0008421108421085F210844210887E10F8000 (f 0x3E007C0008421108421085F210844210884210F8842) z) (n 0x3E007C0008421108421085F213E44210884210F8000 (f 0x3E007C0008421108421085F2109F4210884210F8000) z)) (n 0x3E007C000842110842200002109F4210884210F8000 (n 0x3E007C00084211084218C7F210844210884210F8000 (f 0x3E007C00084211084210BFF210844210884210F8000) z) (f 0x3E007C0008421108422001F210844210884210F8000)))) (n 0x3E007C0008421108422108442108423FF84210F8000 (n 0x3E007C00084211084221084318DF4210884210F8000 (n 0x3E007C000842110842210842109F4211F84210F8000 (n 0x3E007C000842110842210842109F4210887E10F8000 (f 0x3E007C000842110842210842109F4210884210F8842) z) (n 0x3E007C00084211084221084294BF4210884210F8000 (f 0x3E007C00084211084221084213FF4210884210F8000) z)) (n 0x3E007C00084211084221084421084211F84210F8842 (n 0x3E007C00084211084221084421084211884210F8000 (f 0x3E007C000842110842210844001F4210884210F8000) z) (f 0x3E007C00084211084221084421084211F87E10F8000))) (n 0x3E007C00084211084221084421088001F84210F8000 (n 0x3E007C00084211084221084421086319F84210F8000 (n 0x3E007C00084211084221084421085295F84210F8000 (f 0x3E007C00084211084221084421084A53F84210F8000) z) (f 0x3E007C00084211084221084421088001084210F8000)) (n 0x3E007C000842110842210844210884210F8000F843F (n 0x3E007C000842110842210844210884210F8000F83FF (f 0x3E007C000842110842210844210884210F8000F8010) z) (f 0x3E007C000842110842210844210884210F8000F885F)))))

theorem d_9_9_16 : Dead 20 G 9 9 t_9_9_16 := u_9_9 _ (by decide +kernel)

def t_9_9_17 : BinaryTree ℕ := (n 0x3E007C000842110842210844211F84210F8000F801F (n 0x3E007C000842110842210844211F47D0884210F8000 (n 0x3E007C000842110842210844210884210F801FFFC00 (n 0x3E007C000842110842210844210884210F801FF83E0 (n 0x3E007C000842110842210844210884210F8000FA11F (f 0x3E007C000842110842210844210884210F8000F909F) z) (n 0x3E007C000842110842210844210884210F801FFC210 (f 0x3E007C000842110842210844210884210F801FF8842) z)) (n 0x3E007C000842110842210844211F423E884210F8000 (n 0x3E007C000842110842210844210887E10F8000F801F (f 0x3E007C000842110842210844210884210F8842F885F) z) (f 0x3E007C000842110842210844211F423FF84210F8000))) (n 0x3E007C000842110842210844211F842108421FF8000 (n 0x3E007C000842110842210844211F5295F84210F8000 (n 0x3E007C000842110842210844211F4A53F84210F8000 (f 0x3E007C000842110842210844211F47D1F84210F8000) z) (f 0x3E007C000842110842210844211F6319F84210F8000)) (n 0x3E007C000842110842210844211F84210C6318F8000 (n 0x3E007C000842110842210844211F8421087E10F8000 (f 0x3E007C000842110842210844211F84210843F0F8000) z) (f 0x3E007C000842110842210844211F84210C631FF8000)))) (n 0x3E007C0008421108422109F318DF4210884210F8000 (n 0x3E007C0008421108422109F213FF4210884210F8000 (n 0x3E007C000842110842210844211F84210F8000FA11F (n 0x3E007C000842110842210844211F84210F8000FA108 (f 0x3E007C000842110842210844211F84210F8000F83E0) z) (n 0x3E007C0008421108422109F213E44210884210F8000 (f 0x3E007C000842110842210844211F84210F8000FC210) z)) (n 0x3E007C0008421108422109F294A54210884210F8000 (n 0x3E007C0008421108422109F27C9F4210884210F8000 (f 0x3E007C0008421108422109F27C844210884210F8000) z) (f 0x3E007C0008421108422109F294BF4210884210F8000))) (n 0x3E007C0008421108422109F42108842108421FF8000 (n 0x3E007C0008421108422109F421086319F84210F8000 (n 0x3E007C0008421108422109F421086318C84210F8000 (f 0x3E007C0008421108422109F421084211F84210F8000) z) (f 0x3E007C0008421108422109F421088000084210F8000)) (n 0x3E007C0008421108422109F42108842108C631F8000 (n 0x3E007C0008421108422109F421088421087E10F8000 (f 0x3E007C0008421108422109F4210884210843F0F8000) z) (f 0x3E007C0008421108422109F4210884210A5294F8000)))))

theorem d_9_9_17 : Dead 20 G 9 9 t_9_9_17 := u_9_9 _ (by decide +kernel)

def t_9_9_18 : BinaryTree ℕ := (n 0x3E007C00084211085F18C7F210844210884210F8000 (n 0x3E007C000842110842213E4421084211F84210F8000 (n 0x3E007C0008421108422109F4210884210F8000F909F (n 0x3E007C0008421108422109F4210884210F8000F801F (n 0x3E007C0008421108422109F4210884210C6318F8000 (f 0x3E007C0008421108422109F4210884210A529FF8000) z) (n 0x3E007C0008421108422109F4210884210F8000F9084 (f 0x3E007C0008421108422109F4210884210F8000F83E0) z)) (n 0x3E007C0008421108422109F4210884210F8000FFC00 (n 0x3E007C0008421108422109F4210884210F8000FC210 (f 0x3E007C0008421108422109F4210884210F8000FA108) z) (f 0x3E007C000842110842213E4213FF4210884210F8000))) (n 0x3E007C00084211085F10BE2210844210884210F8000 (n 0x3E007C000842110842421084211F6319F84210F8000 (n 0x3E007C000842110842421084211F6318C84210F8000 (f 0x3E007C000842110842213E44210884210F8000F801F) z) (n 0x3E007C000842110842421086318C84210F8000F801F (f 0x3E007C000842110842421086318C6319F84210F8000) z)) (n 0x3E007C00084211085F17C5F210844210884210F8000 (n 0x3E007C00084211085F17C42210844210884210F8000 (f 0x3E007C00084211085F10BFF210844210884210F8000) z) (f 0x3E007C00084211085F18C63210844210884210F8000)))) (n 0x3E007C00084211085F210844210847D0884210F8000 (n 0x3E007C00084211085F21084318C64210884210F8000 (n 0x3E007C00084211085F21084213E44210884210F8000 (n 0x3E007C00084211085F210842109F4210884210F8000 (f 0x3E007C00084211085F20000210844210884210F8000) z) (n 0x3E007C00084211085F21084294A54210884210F8000 (f 0x3E007C00084211085F2108427C844210884210F8000) z)) (n 0x3E007C00084211085F21084421084211F84210F8000 (n 0x3E007C00084211085F21084400004210884210F8000 (f 0x3E007C00084211085F21084318DF4210884210F8000) z) (f 0x3E007C00084211085F2108442108423E884210F8000))) (n 0x3E007C00084211085F21084421088000084210F8000 (n 0x3E007C00084211085F21084421085295F84210F8000 (n 0x3E007C00084211085F21084421085294A84210F8000 (f 0x3E007C00084211085F21084421084A52984210F8000) z) (f 0x3E007C00084211085F21084421086318C84210F8000)) (n 0x3E007C00084211085F21084421088421087E10F8000 (n 0x3E007C00084211085F210844210884210843F0F8000 (f 0x3E007C00084211085F2108442108842108421FF8000) z) (f 0x3E007C00084211085F2108442108842108C631F8000)))))

theorem d_9_9_18 : Dead 20 G 9 9 t_9_9_18 := u_9_9 _ (by decide +kernel)

def t_9_9_19 : BinaryTree ℕ := (n 0x3E007C0008421210842109F4210884210F8000F8842 (n 0x3E007C00084211085F210844210884210F8000FA108 (n 0x3E007C00084211085F210844210884210F8000F83E0 (n 0x3E007C00084211085F210844210884210A5294F8000 (n 0x3E007C00084211085F21084421088421094A5FF8000 (f 0x3E007C00084211085F21084421088421094A52F8000) z) (n 0x3E007C00084211085F210844210884210F8000F801F (f 0x3E007C00084211085F210844210884210C6318F8000) z)) (n 0x3E007C00084211085F210844210884210F8000F885F (n 0x3E007C00084211085F210844210884210F8000F8842 (f 0x3E007C00084211085F210844210884210F8000F8421) z) (f 0x3E007C00084211085F210844210884210F8000F9084))) (n 0x3E007C000842110BE221084421084211F84210F8000 (n 0x3E007C000842110BE210BFF210844210884210F8000 (n 0x3E007C00084211085F210844210884210F8000FFC00 (f 0x3E007C00084211085F210844210884210F8000FC210) z) (f 0x3E007C000842110BE2210842109F4210884210F8000)) (n 0x3E007C0008421210842109F318DF4210884210F8000 (n 0x3E007C0008421210842109F318C64210884210F8000 (f 0x3E007C000842110BE2210844210884210F8000F801F) z) (f 0x3E007C0008421210842109F421085294A84210F8000)))) (n 0x3E007C0008421210844210884210F8000F8842F885F (n 0x3E007C000842121084421084211F84210F8000F8842 (n 0x3E007C000842121084318C64210884210F8000F801F (n 0x3E007C000842121084318C6421084211F84210F8000 (f 0x3E007C000842121084318C6318DF4210884210F8000) z) (n 0x3E007C000842121084421084211F5295F84210F8000 (f 0x3E007C000842121084421084211F5294A84210F8000) z)) (n 0x3E007C0008421210844210884210F8000F801FF8842 (n 0x3E007C000842121084421085294A84210F8000F801F (f 0x3E007C000842121084421085294A5295F84210F8000) z) (f 0x3E007C0008421210844210884210F8000F801FF885F))) (n 0x3E007C000843F108421085F210844210884210F8000 (n 0x3E007C000843F0FC2110842210844210884210F8000 (n 0x3E007C000843F087FF10842210844210884210F8000 (f 0x3E007C000843F087E110842210844210884210F8000) z) (f 0x3E007C000843F0FC3F10842210844210884210F8000)) (n 0x3E007C000843F1084221084294A54210884210F8000 (n 0x3E007C000843F10842210842109F4210884210F8000 (f 0x3E007C000843F1084218C7F210844210884210F8000) z) (f 0x3E007C000843F1084221084294BF4210884210F8000)))))

theorem d_9_9_19 : Dead 20 G 9 9 t_9_9_19 := u_9_9 _ (by decide +kernel)

def t_9_9_20 : BinaryTree ℕ := (n 0x3E007C00087E110842210842109F4210884210F8000 (n 0x3E007C000843F10842210844210884210C6318F8000 (n 0x3E007C000843F10842210844210884210843F0F8000 (n 0x3E007C000843F1084221084421084A53F84210F8000 (n 0x3E007C000843F1084221084421084A52984210F8000 (f 0x3E007C000843F1084221084421084211F84210F8000) z) (n 0x3E007C000843F108422108442108842108421FF8000 (f 0x3E007C000843F1084221084421088000084210F8000) z)) (n 0x3E007C000843F108422108442108842108C63FF8000 (n 0x3E007C000843F108422108442108842108C631F8000 (f 0x3E007C000843F1084221084421088421087E10F8000) z) (f 0x3E007C000843F10842210844210884210A5294F8000))) (n 0x3E007C000843F10842210844210884210F8000F9084 (n 0x3E007C000843F10842210844210884210F8000F8421 (n 0x3E007C000843F10842210844210884210F8000F83E0 (f 0x3E007C000843F10842210844210884210F8000F801F) z) (n 0x3E007C000843F10842210844210884210F8000F8842 (f 0x3E007C000843F10842210844210884210F8000F843F) z)) (n 0x3E007C00087E1087FF10842210844210884210F8000 (n 0x3E007C000843F10842210844210884210F8000FC210 (f 0x3E007C000843F10842210844210884210F8000FA108) z) (f 0x3E007C00087E1108421085F210844210884210F8000)))) (n 0x3E007C0010842210842109F294BF4210884210F8000 (n 0x3E007C000FC2110842210844210884210F8000F801F (n 0x3E007C000FC21108421085F210844210884210F8000 (n 0x3E007C00087E110842210844210884210F8000F801F (f 0x3E007C00087E11084221084421084211F84210F8000) z) (n 0x3E007C000FC211084221084421084211F84210F8000 (f 0x3E007C000FC2110842210842109F4210884210F8000) z)) (n 0x3E007C00108421085F2108442108842108C631F8000 (n 0x3E007C00108421085F21084421084A52984210F8000 (f 0x3E007C00108421085F21084294A54210884210F8000) z) (f 0x3E007C0010842210842109F294A54210884210F8000))) (n 0x3E007C001084221084294A54210884210F8000F801F (n 0x3E007C001084221084294A5294BF4210884210F8000 (n 0x3E007C0010842210842109F42108842108C631F8000 (f 0x3E007C0010842210842109F421084A52984210F8000) z) (f 0x3E007C001084221084294A5421084211F84210F8000)) (n 0x3E007C001084221084421084211F842108C631F8000 (n 0x3E007C001084221084421084211F4A53F84210F8000 (f 0x3E007C001084221084421084211F4A52984210F8000) z) (f 0x3E007C001084221084421084A5294A53F84210F8000)))))

theorem d_9_9_20 : Dead 20 G 9 9 t_9_9_20 := u_9_9 _ (by decide +kernel)

def t_9_9_21 : BinaryTree ℕ := (n 0x7C00084210843F10842210844210884210F8000F83E0 (n 0x3E0084211084221084421084211F8421087E10F8000 (n 0x3E0084210FC2110842210842109F4210884210F8000 (n 0x3E0084210843F0FC2110842210844210884210F8000 (n 0x3E007C00108422108442108842108C631F8000F801F (f 0x3E007C001084221084421084A52984210F8000F801F) z) (n 0x3E0084210FC21108421085F210844210884210F8000 (f 0x3E0084210843F1084221084421088421087E10F8000) z)) (n 0x3E008421108421085F21084421088421087E10F8000 (n 0x3E0084210FC2110842210844210884210F8000F801F (f 0x3E0084210FC211084221084421084211F84210F8000) z) (f 0x3E00842110842210842109F421088421087E10F8000))) (n 0x3FF07C000842110842210844210884210843F0F8000 (n 0x3FF07C0008421087E110842210844210884210F8000 (n 0x3FF07C0007FE00842110842210844210884210F8000 (f 0x3E0084211084221084421088421087E10F8000F801F) z) (n 0x3FF07C00084211084221084213E44210884210F8000 (f 0x3FF07C00084211084210BE2210844210884210F8000) z)) (n 0x7C00084210843F1084210BE2210844210884210F8000 (n 0x7C00084210843F087E110842210844210884210F8000 (f 0x3FF07C000842110842210844210884210F8000F83E0) z) (f 0x7C00084210843F1084221084213E44210884210F8000)))) (n 0x7C00084211084210BE221084421084211F84210F8000 (n 0x7C0008421108421085F10BE2210844210884210F8000 (n 0x7C0008421087E110842210842109F4210884210F8000 (n 0x7C0008421087E1108421085F210844210884210F8000 (f 0x7C0008421087E1087FF10842210844210884210F8000) z) (n 0x7C0008421087E110842210844210884210F8000F801F (f 0x7C0008421087E11084221084421084211F84210F8000) z)) (n 0x7C00084211084210BE210BFF210844210884210F8000 (n 0x7C0008421108421085F210844210884210F8000F83E0 (f 0x7C0008421108421085F21084213E44210884210F8000) z) (f 0x7C00084211084210BE2210842109F4210884210F8000))) (n 0x7C00084211084221084213E4421084211F84210F8000 (n 0x7C000842110842210842109F4210884210F8000F83E0 (n 0x7C000842110842210842109F213E44210884210F8000 (f 0x7C00084211084210BE2210844210884210F8000F801F) z) (f 0x7C00084211084221084213E4213FF4210884210F8000)) (n 0x7C000842110842210844210884210F8000F801FF83E0 (n 0x7C00084211084221084421084211F84210F8000F83E0 (f 0x7C00084211084221084213E44210884210F8000F801F) z) (f 0x7C000842110842210844210884210F8000F83E0F83FF)))))

theorem d_9_9_21 : Dead 20 G 9 9 t_9_9_21 := u_9_9 _ (by decide +kernel)

def T_9_9 : List (ℕ × BinaryTree ℕ) := [(0x11003E007C00108422108442108842108C631F8000, t_9_9_0), (0x1F003E007C000800010842210844211F84210F8000, t_9_9_1), (0x1F003E007C000842110842210844211F87E10F8000, t_9_9_2), (0x1F003E007C00084211085F210844211F84210F8000, t_9_9_3), (0x1F003E007C0008421210844210884210F8000F8BE2, t_9_9_4), (0x1F003E007C000843F10842210844210887E10F8000, t_9_9_5), (0x1F003E007C000FFE110842210844210884210F8000, t_9_9_6), (0x1F003E007C00108422109F294A54210884210F8000, t_9_9_7), (0x1F003E0084210FC2121084318C64210884210F8000, t_9_9_8), (0x1F003E00FC211084217C42210844210884210F8000, t_9_9_9), (0x1F07C00080001084221084213E44210884210F8000, t_9_9_10), (0x1F07C000842110842213E427C844210884210F8000, t_9_9_11), (0x1F07C000842121084213E4318C64210884210F8000, t_9_9_12), (0x1F07C001084221084213E4294A54210884210F8000, t_9_9_13), (0x3E0003FF07C000842121084318C64210884210F8000, t_9_9_14), (0x3E007C00084210843F10842421086318C84210F8000, t_9_9_15), (0x3E007C000842110842210844210884210F8000F885F, t_9_9_16), (0x3E007C0008421108422109F4210884210A5294F8000, t_9_9_17), (0x3E007C00084211085F2108442108842108C631F8000, t_9_9_18), (0x3E007C000843F1084221084294BF4210884210F8000, t_9_9_19), (0x3E007C001084221084421084A5294A53F84210F8000, t_9_9_20), (0x7C000842110842210844210884210F8000F83E0F83FF, t_9_9_21)]

theorem D_9_9 : ∀ p ∈ T_9_9, Dead 20 G 9 9 p.2 := dcons d_9_9_0 (dcons d_9_9_1 (dcons d_9_9_2 (dcons d_9_9_3 (dcons d_9_9_4 (dcons d_9_9_5 (dcons d_9_9_6 (dcons d_9_9_7 (dcons d_9_9_8 (dcons d_9_9_9 (dcons d_9_9_10 (dcons d_9_9_11 (dcons d_9_9_12 (dcons d_9_9_13 (dcons d_9_9_14 (dcons d_9_9_15 (dcons d_9_9_16 (dcons d_9_9_17 (dcons d_9_9_18 (dcons d_9_9_19 (dcons d_9_9_20 (dcons d_9_9_21 dnil)))))))))))))))))))))

def a_9_10 : List (List (ℕ × BinaryTree ℕ)) := [T_8_9]

theorem u_9_10 (t : BinaryTree ℕ) (hc : chunk 20 10 200 1 45 1 PR10 SN10 PX PY a_9_10 t = true) : Dead 20 G 9 10 t :=
  chunk_use (n := 8) (k := 8) hc rfl rfl hSN10 rfl hPR10 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD1 D_8_9)

def t_9_10_0 : BinaryTree ℕ := (n 0x1F003E007C000FC2110842210844210884210F8000F83E0 (n 0x1F003E007C000842110842213E44210884210F8000FFC00 (n 0x1F003E007C000842110842210844210887E10F8000F83E0 (n 0x1F003E007C000842110842210844210884210F83E0FFC00 (f 0x1F003E007C0007FE008421210844210884210F8000F8842) z) (n 0x1F003E007C000842110842210846318C84210C6318F8000 (f 0x1F003E007C0008421108422108442108A5294C6318F8000) z)) (n 0x1F003E007C000842121084318C64210884210C6318F8000 (n 0x1F003E007C000842110BE2210844210884210F8000FFC00 (f 0x1F003E007C000842110842421086318C84210A5294F8000) z) (n 0x1F003E007C00087E110842210844210884210F8000FFC00 (f 0x1F003E007C000842121084421085294A84210A5294F8000) z))) (n 0x1F07C0007FE00842110842210844210884210F8000F83E0 (n 0x1F003E007C001084221084421086318C842108C631F8000 (n 0x1F003E007C001084221084421084A52984210A5294F8000 (f 0x1F003E007C001084221084294A54210884210C6318F8000) z) (n 0x1F003E0084211084221084421086318C8421087E10F8000 (f 0x1F003E007FE00842110842210844210884210F8000FFC00) z)) (n 0x3E007C0007FE00842110842210844210884210F8000F801F (n 0x3E0003FF07C000842110842210844210884210F8000FFC00 (f 0x1F07C00084211084221084213E44210884210C6318F8000) z) (n 0x3E007C00084211084221084421084211F84210A5294F8000 (f 0x3E007C000842110842210842109F4210884210C6318F8000) z))))

theorem d_9_10_0 : Dead 20 G 9 10 t_9_10_0 := u_9_10 _ (by decide +kernel)

def T_9_10 : List (ℕ × BinaryTree ℕ) := [(0x3E007C00084211084221084421084211F84210A5294F8000, t_9_10_0)]

theorem D_9_10 : ∀ p ∈ T_9_10, Dead 20 G 9 10 p.2 := dcons d_9_10_0 dnil

def a_10_8 : List (List (ℕ × BinaryTree ℕ)) := [T_9_7, T_9_8, T_9_8, T_9_9]

theorem u_10_8 (t : BinaryTree ℕ) (hc : chunk 20 8 160 4 28 4 PR8 SN8 PX PY a_10_8 t = true) : Dead 20 G 10 8 t :=
  chunk_use (n := 6) (k := 9) hc rfl rfl hSN8 rfl hPR8 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_9_7 D_9_8 D_9_9)

def t_10_8_0 : BinaryTree ℕ := (n 0x1F07C00087E110842210844210884210F8000 (n 0x1F003E00FC2110842210844210884210F8000 (n 0x1F003E00842110842210844210887E10F8000 (f 0x1F003E007C0008421210844210884210F8842) z) (n 0x1F07C000842110BE2210844210884210F8000 (f 0x1F07C000842110842213E44210884210F8000) z)) (n 0x3E007C00084211085F210844210884210F8000 (n 0x3E007C0008421108422109F4210884210F8000 (f 0x3E007C000842110842210844211F84210F8000) z) (f 0x3E007C000843F10842210844210884210F8000)))

theorem d_10_8_0 : Dead 20 G 10 8 t_10_8_0 := u_10_8 _ (by decide +kernel)

def T_10_8 : List (ℕ × BinaryTree ℕ) := [(0x3E007C000843F10842210844210884210F8000, t_10_8_0)]

theorem D_10_8 : ∀ p ∈ T_10_8, Dead 20 G 10 8 p.2 := dcons d_10_8_0 dnil

def a_10_9 : List (List (ℕ × BinaryTree ℕ)) := [T_9_8, T_9_9, T_9_9, T_9_10]

theorem u_10_9 (t : BinaryTree ℕ) (hc : chunk 20 9 180 3 36 4 PR9 SN9 PX PY a_10_9 t = true) : Dead 20 G 10 9 t :=
  chunk_use (n := 7) (k := 9) hc rfl rfl hSN9 rfl hPR9 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_9_8 D_9_9 D_9_10)

def t_10_9_0 : BinaryTree ℕ := (n 0x1F003E007C000FC2110842210844210884210F8000 (n 0x1F003E007C000842110842421086318C84210F8000 (n 0x1F003E007C000842110842210844210887E10F8000 (n 0x1F003E007C000800010842210844210884210F8000 (n 0x1F003E00080007C0008421210844210884210F8000 (f 0x10003E007C000842110842210844210884210F8000) z) (f 0x1F003E007C000842110842210844210884210F8842)) (n 0x1F003E007C0008421108422109F4210884210F8000 (f 0x1F003E007C000842110842210844211F84210F8000) (f 0x1F003E007C000842110842213E44210884210F8000))) (n 0x1F003E007C000842121084421085294A84210F8000 (n 0x1F003E007C000842110BE2210844210884210F8000 (f 0x1F003E007C00084211085F210844210884210F8000) (f 0x1F003E007C000842121084318C64210884210F8000)) (n 0x1F003E007C000843F10842210844210884210F8000 (f 0x1F003E007C0008421210844210884210F8000F8842) (f 0x1F003E007C00087E110842210844210884210F8000)))) (n 0x1F07C00084211084221084213E44210884210F8000 (n 0x1F003E0084210FC2110842210844210884210F8000 (n 0x1F003E007C001084221084421084A52984210F8000 (f 0x1F003E007C001084221084294A54210884210F8000) (f 0x1F003E007C00108422108442108842108C631F8000)) (n 0x1F07C0008421087E110842210844210884210F8000 (f 0x1F003E0084211084221084421088421087E10F8000) (f 0x1F07C00084211084210BE2210844210884210F8000))) (n 0x3E007C0008421108421085F210844210884210F8000 (n 0x3E0003FF07C000842110842210844210884210F8000 (f 0x1F07C000842110842210844210884210F8000F83E0) (f 0x3E007C00084210843F10842210844210884210F8000)) (n 0x3E007C00084211084221084421084211F84210F8000 (f 0x3E007C000842110842210842109F4210884210F8000) (f 0x3E007C000842110842210844210884210F8000F801F)))))

theorem d_10_9_0 : Dead 20 G 10 9 t_10_9_0 := u_10_9 _ (by decide +kernel)

def T_10_9 : List (ℕ × BinaryTree ℕ) := [(0x3E007C000842110842210844210884210F8000F801F, t_10_9_0)]

theorem D_10_9 : ∀ p ∈ T_10_9, Dead 20 G 10 9 p.2 := dcons d_10_9_0 dnil

def a_10_10 : List (List (ℕ × BinaryTree ℕ)) := [T_9_9, T_9_10, T_9_10]

theorem u_10_10 (t : BinaryTree ℕ) (hc : chunk 20 10 200 2 45 3 PR10 SN10 PX PY a_10_10 t = true) : Dead 20 G 10 10 t :=
  chunk_use (n := 8) (k := 9) hc rfl rfl hSN10 rfl hPR10 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD3 D_9_9 D_9_10)

def t_10_10_0 : BinaryTree ℕ := (n 0x1F003E00200007C000842110842210844210884210F8000 (n 0x1F00080003E007C000842110842210844210884210F8000 (n 0x80001F003E007C000842110842210844210884210F8000 (n 0x20001F003E007C000842110842210844210884210F8000 (f 0x10001F003E007C000842110842210844210884210F8000) (f 0x40001F003E007C000842110842210844210884210F8000)) (n 0x1F00020003E007C000842110842210844210884210F8000 (f 0x100001F003E007C000842110842210844210884210F8000) (f 0x1F00040003E007C000842110842210844210884210F8000))) (n 0x1F003E00040007C000842110842210844210884210F8000 (n 0x1F00200003E007C000842110842210844210884210F8000 (f 0x1F00100003E007C000842110842210844210884210F8000) (f 0x1F003E0003FF07C000842110842210844210884210F8000)) (n 0x1F003E00100007C000842110842210844210884210F8000 (f 0x1F003E00080007C000842110842210844210884210F8000) z))) (n 0x1F003E007C00084210FC2110842210844210884210F8000 (n 0x1F003E007C00080000842110842210844210884210F8000 (n 0x1F003E007C0007C1F0842110842210844210884210F8000 (f 0x1F003E00400007C000842110842210844210884210F8000) (f 0x1F003E007C0007FE00842110842210844210884210F8000)) (n 0x1F003E007C0008421087E110842210844210884210F8000 (f 0x1F003E007C00084210843F10842210844210884210F8000) z)) (n 0x1F003E007C00084211084217C42210844210884210F8000 (n 0x1F003E007C0008421108421085F210844210884210F8000 (f 0x1F003E007C00084211000010842210844210884210F8000) (f 0x1F003E007C00084211084210BE2210844210884210F8000)) (n 0x1F003E007C00084211084220000210844210884210F8000 (f 0x1F003E007C00084211084218C63210844210884210F8000) z))))

theorem d_10_10_0 : Dead 20 G 10 10 t_10_10_0 := u_10_10 _ (by decide +kernel)

def t_10_10_1 : BinaryTree ℕ := (n 0x1F003E007C000842110842210844210884210843F0F8000 (n 0x1F003E007C0008421108422108442108423E884210F8000 (n 0x1F003E007C00084211084221084294A54210884210F8000 (n 0x1F003E007C00084211084221084213E44210884210F8000 (f 0x1F003E007C000842110842210842109F4210884210F8000) (f 0x1F003E007C0008421108422108427C844210884210F8000)) (n 0x1F003E007C00084211084221084400004210884210F8000 (f 0x1F003E007C00084211084221084318C64210884210F8000) (f 0x1F003E007C00084211084221084421084211F84210F8000))) (n 0x1F003E007C00084211084221084421086318C84210F8000 (n 0x1F003E007C00084211084221084421084A52984210F8000 (f 0x1F003E007C000842110842210844210847D0884210F8000) (f 0x1F003E007C00084211084221084421085294A84210F8000)) (n 0x1F003E007C0008421108422108442108842108421FF8000 (f 0x1F003E007C00084211084221084421088000084210F8000) z))) (n 0x1F003E007C000842110842210844210884210F8000F83E0 (n 0x1F003E007C000842110842210844210884210A5294F8000 (n 0x1F003E007C0008421108422108442108842108C631F8000 (f 0x1F003E007C00084211084221084421088421087E10F8000) (f 0x1F003E007C00084211084221084421088421094A52F8000)) (n 0x1F003E007C000842110842210844210884210F8000F801F (f 0x1F003E007C000842110842210844210884210C6318F8000) z)) (n 0x1F003E007C000842110842210844210884210F8000FA108 (n 0x1F003E007C000842110842210844210884210F8000F8842 (f 0x1F003E007C000842110842210844210884210F8000F8421) (f 0x1F003E007C000842110842210844210884210F8000F9084)) (n 0x1F003E007C000842110842210844210884210F8000FFC00 (f 0x1F003E007C000842110842210844210884210F8000FC210) z))))

theorem d_10_10_1 : Dead 20 G 10 10 t_10_10_1 := u_10_10 _ (by decide +kernel)

def T_10_10 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C00084211084220000210844210884210F8000, t_10_10_0), (0x1F003E007C000842110842210844210884210F8000FFC00, t_10_10_1)]

theorem D_10_10 : ∀ p ∈ T_10_10, Dead 20 G 10 10 p.2 := dcons d_10_10_0 (dcons d_10_10_1 dnil)

def a_11_9 : List (List (ℕ × BinaryTree ℕ)) := [T_10_8, T_10_9, T_10_9, T_10_10]

theorem u_11_9 (t : BinaryTree ℕ) (hc : chunk 20 9 180 4 36 4 PR9 SN9 PX PY a_11_9 t = true) : Dead 20 G 11 9 t :=
  chunk_use (n := 7) (k := 10) hc rfl rfl hSN9 rfl hPR9 hPX hPY hcov rfl (by decide) (by decide) (by decide) (by decide) (hD4 D_10_8 D_10_9 D_10_10)

def t_11_9_0 : BinaryTree ℕ := (f 0x1F003E007C000842110842210844210884210F8000)

theorem d_11_9_0 : Dead 20 G 11 9 t_11_9_0 := u_11_9 _ (by decide +kernel)

def T_11_9 : List (ℕ × BinaryTree ℕ) := [(0x1F003E007C000842110842210844210884210F8000, t_11_9_0)]

theorem D_11_9 : ∀ p ∈ T_11_9, Dead 20 G 11 9 p.2 := dcons d_11_9_0 dnil

theorem hbase : ∀ p : Fin 20, ∃ u : Fin 4, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX.map (fun w => w.testBit p.val) ∧
    (36311 : ℕ).testBit (5 * u.val + v.val) = G.testBit p.val := by decide +kernel

theorem hBX : ∀ w ∈ BX, w < 2 ^ 20 := by decide +kernel

theorem hG : G < 2 ^ 20 ∧ 0 < G ∧ G ≠ 2 ^ 20 - 1 := by decide +kernel

theorem hnec : ∀ w ∈ BX, 0 < w → ∃ x < 20, ∃ y < 20, G.testBit x = true ∧ G.testBit y = false ∧
    ∀ v ∈ BX, v ≠ w → (v.testBit x && !v.testBit y) = false := by decide +kernel

theorem hT : ∀ w ∈ BX, 0 < w → w ∈ St 20 9 0x1F003E007C000842110842210844210884210F8000 := by decide +kernel

theorem hT2 : ∀ r < 9, fld 20 0x1F003E007C000842110842210844210884210F8000 r ∈ BX ∧ 0 < fld 20 0x1F003E007C000842110842210844210884210F8000 r := by decide +kernel

theorem hcard : (St 20 9 0x1F003E007C000842110842210844210884210F8000).card = 9 := by decide +kernel

theorem hroot : tmem t_11_9_0 0x1F003E007C000842110842210844210884210F8000 = true := by decide +kernel

end PEqualNP.Outside.L_meta_21257

open PEqualNP.Outside.L_meta_21257 PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_21257 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36311 : ℕ).testBit (5 * u.val + v.val)) 11) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := fun g hg =>
    ⟨(show _ ∨ _ from (hm g hg).1), (hm g hg).2⟩
  have hev : ∀ p < 20, C.eval (BX.map fun w => w.testBit p) = G.testBit p := by
    intro p hp
    obtain ⟨u, v, e1, e2⟩ := hbase ⟨p, hp⟩
    rw [← e1]
    exact (hr u v).trans e2
  exact core hg hBX hG hev (le_trans (ns_le _ _ _) hs) hnec hT hT2 hcard hroot d_11_9_0
