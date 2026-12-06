import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19497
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

theorem d_3_2_0 : Dead 12 G 3 2 t_3_2_0 := u_3_2 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_2 : List (ℕ × BinaryTree ℕ) := [(0x9F0AAA, t_3_2_0)]

theorem D_3_2 : ∀ p ∈ T_3_2, Dead 12 G 3 2 p.2 := (dcons d_3_2_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_2), (1, []), (2, []), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, []), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 12 3 36 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 12 3 36 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 12 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 36) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons D_3_2 (qcons dnil (qcons dnil (qcons dnil qnil)))) (qcons dnil (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (n 0x3A754 (b 3 0x1830C404466D45B0018C18C5842B8765) (n 0x72350 (b 2 0x1437B1450492E785) z))

theorem d_4_3_0 : Dead 12 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0x2228889F0, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 12 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 130 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 12 4 130 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 12 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 130) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x1C7D8D4 (n 0xA628D4 (b 5 0x5018D435F031C10B20C7042823402320E0846D08A42FE4811703D9103042A0FC0B429143E001BF08D03FC22013188D44DA21C13BF911449094592446) (b 5 0x511F9049A94A382DB3F212529070427A35F9D20F719089C63823F3F2105B989A0034B0CE0C290617C5F29C31217FFF485B231861AD48CE35C8FA424A081DAE8929C531232471D2CF1C1061C50B4E5FC46)) (n 0x28BA675 (b 5 0x2008CEB4A44D01A090682078702417FFF28AEA71483C2064B41F26CD0C42C48AE7BF7665C79F29000F74484633081A06836F8E418418C00CF87C8E1C31C88028DA3914C58638FB87C7) (n 0x691BAFD (b 5 0x2F48471941000AB7D8F4610118C2EAC01D830024CBE79FA6D0E066207002F90020A54015F9D594C771F2570E1A85C2C1C3D81140939876110888AC25E4318157DC108052C0C5CE1F8C7) z)))

theorem d_4_4_0 : Dead 12 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0x4F4888F22FF2, t_4_4_0)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 12 G 4 4 p.2 := (dcons d_4_4_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 120 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 12 4 120 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 12 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 120) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0x1C48FDB (n 0xA60E54 (b 5 0x584FFC897F9A45F8B24498DC341034FB1A04836110A057147CE2C42801E063D078127418888484FD2350890943E429812278D40874712BA6) (b 5 0xE08828621EBA807146002A4000144E800B10039001FDBC905CC08B40C31910F08E09C62E3BC5E001A7D8DD014898004226F52C58B2106211812C58E53478C6642ADE20A09C3874C388C6)) (n 0x1CC6368 (b 5 0x3870EDF4C82F40A56F91B838DE4008980041800128C887054E944C94198642810348018F90C445611F219042695780C83103178721845842022C819640CE0438922EC7) (n 0x2E7236E (b 4 0x470B4886782B65BEA5220AF131F008E1BE80614600291CFC949181CA2740058801C800FEDE4839A46EA7) (n 0x38B636E (b 2 0x59E5104ED8860E1F8C7) (n 0x38C6371 (b 1 0x718C6987) z)))))

theorem d_5_4_0 : Dead 12 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0x22244F888F0F, t_5_4_0)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 12 G 5 4 p.2 := (dcons d_5_4_0 dnil)

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 12 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 12 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0x51C4AA60 (n 0x51C49176 (b 5 0xE085086362708E0A28500233120460441908868222210C060447022210E09FAFC84A21C10E7B7918E0000A4000006200E2A31F7D771841448AA24712388) (b 5 0x3867B07011412728CC22120884424110F84822110C8442322310019A88C2362708E0A822003801400A004A389235C8)) (n 0x51C714C6 (b 5 0x184885C130D87C85002801620010AB78828270E1EE68C944222B09FF910DC0092003400021FE69094438259BF2184FF466118818870CDE06A38954D08) (b 5 0xE08FFC88C09A430B3E8CC31025811E85BD86216090442212088482611771AB98F4233431F21888AC2E428010800C4006A38E2B8C8)))

theorem d_5_5_0 : Dead 12 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x51E48FAE (n 0x51CBA273 (b 5 0x2F88823E257418A09024120887F44EFA242113870FC7608DF2320D84504DCC32812688C82C11910E09CF28985033FD8214085FF64AA38FAEDA8) (b 5 0x1BFFC9483612731904E4C6A1379ED2E870D43FFCC42113870EE3449A11413870EAF4484160B068CFB46C11910F08C7C5B2240918882A39746A48)) (n 0x52471C79 (b 5 0x128874C635A31541F047C5615CA18BE8CE22C9800C480F854233C318019800C600626A3308D89C238210A19F80117ACFA0C300310A8028BB7D158786A3C9225C8) (b 5 0xAFEB16620670036F81B840D3E06612711FEF11000083FF0498819C00F80069EA3609049447FBC45A7320846046500330D7E8CE007013F818F09C2A48E4CA88)))

theorem d_5_5_1 : Dead 12 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x530BA354 (n 0x52E7236E (b 5 0xFF9EC18FFAFD4DA163E001A910CCFA578C70035040028817C945BBF0B162100193E8E7E0681209064301A0904C2815F10800D2006844320018C00C6056CAA4942EE28) (b 5 0x1E280167F349A1636F51984C241111285C261508AF0D2A07B022811000C60062A6360E87038150D84BC863022E818C00F06008A60C9C8C8)) (n 0x538C6373 (b 5 0x12885786B00379002163A932006C13FA1E0743812E21C047C42B032710C30CF346C12711C6F1100889FFB642516000DE18B78D400338700293FFD96C2A61746D08) (b 5 0x104945FFAE4C00220C056429F2006DF637051AFF2C01B2007C00359E700327E8C9F870A21001B058CC2A1A0A3DF195BD46812910AF0D600672004400021C8011BD46A718C6F28)))

theorem d_5_5_2 : Dead 12 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0xE2472A7C (n 0xE1E4974C (b 5 0x3CD0C807FE1A102000120085B32D6D141838E800670E0055C6BF931838E800670E0055AEBFB3428B2007E5F64D051B83B908221FF110520074003209FE0C83611411BFF3148006AB9C48DC8) (b 5 0x3000C418721D08B20D5E86C13801910A0321B08F90DB34661221088AC2709442814800EFA6082703FEC8209A8C77AC2CC40275061FF7003085401440000BC3CA1C8C8)) (n 0xE247EDEE (b 5 0x37C8F430150B85B98650220019650CC261108A8AC22180A0542A160B84BAC630228019D201169C882FC32098483C48E76EE8) (b 5 0x304430E21001BC08C30A27F140742D82F9143884006F1A3108A09028110A8505E0827D00514A1A58857EECBA103E0019D40E85409C48FEEEC8)))

theorem d_5_5_3 : Dead 12 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_4 : BinaryTree ℕ := (n 0xE38C5CC6 (n 0xE28E236E (b 5 0x235FE1742C6DEA3408C38D6006750314D1BD98C7FB160C27EB0063801FE4010E006EBF0468119BF8C427080E52001FC084237FFE5E0C0542E170E1D42C10DC87C49760F88) (b 5 0x14086006EEB043EFB22082904FFC8B56C3235592E850686D0034001C009D87F60D4003387002B2614167F349A1636F21B044230E358019D40E40063FD8B0620000031AB7801A8007C52354DC8)) (n 0xE5CE246E (b 5 0x38470000A41608C89C3863C14AB07C801B7C8E023226E619409679540D1021001A790CC386A860056F21B04424160E870301408AD0CAA07C718BE8C8) (b 5 0xA50D2C4ED631813DB4A018F3C00A77EC3FF28D0719C3801571AFE4C60E3A0019C380156BAFECD0A2C801F97D9214590036F71208443FE2709800F1E46E140019010CDF814BCB9C4CDC8)))

theorem d_5_5_4 : Dead 12 G 5 5 t_5_5_4 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_5 : BinaryTree ℕ := (n 0x125D23771 (b 5 0x2494397000085FA32510BFFFEF1EAFC88221C4D801AF3AC0185AFC8B61130327E889451BC359E178324A4416F80085FA32515328105A009B6033B55B2928B0006F865BC6BA819E0AC14A042460FAE8C9) (n 0x18391B771 (b 4 0x24080145FC00BE42AB6197AAC170000985033F3C33D845CF5FE98440C8A86005BD0020EDC377922C224BA66EE29) (n 0x1C5D1B9FC (b 3 0x2A198145FFFF78EBE800061802229FFFFFEF2167AFC8C307236EF89) (n 0x1C631B77C (b 2 0x88190800638C6348DC9) (b 1 0x38D236EF89)))))

theorem d_5_5_5 : Dead 12 G 5 5 t_5_5_5 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0xF0F022F444AAA, t_5_5_0), (0xF1113334448F8, t_5_5_1), (0xF444555888F11, t_5_5_2), (0xF01114448F8FF0, t_5_5_3), (0x1111F122244F888, t_5_5_4), (0x2224F4888F00FF0, t_5_5_5)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 12 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 (dcons d_5_5_4 (dcons d_5_5_5 dnil))))))

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 12 4 48 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 12 4 48 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 12 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 48) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x1CBA375 (b 3 0x1448C144E06231D60675952D28BB7D1634C7491CF26) z)

theorem d_6_4_0 : Dead 12 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0xF0444888F22, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 12 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 97 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 12 5 97 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 12 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 97) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0x51C71646 (b 5 0xC08417A0A2000056ADE240542E170E1A6F0E0222230A0502216097B8C6046003180189A8CC236270A8702C1508850DFBA08A3881C8C8) (n 0x52471773 (b 5 0x1289FF7890050490018C08FBAB00C4018506280002C800C60431D572620B054228250A448CA0068F1B25D0A8702912348018C00C5647A1C0888AC2A38E2E708) (b 5 0x1C380149BC00A800388018C00C8007EA260904945BC28011800C5EE00B8003180002E000127FD486198819C00CA0068EA3609049442BC330019400D3D46A48E2EF28)))

theorem d_6_5_0 : Dead 12 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x55D1B773 (b 5 0x1400E800650032448028A000148F1B200ED0032801B000C91200A480005C0002564011A006C0036F51B04824A215E1AC00DE4008200005C001C17A001B0A06FFE7B06356F0032000CA006A4A35BDC8) (n 0xE24B9EEE (b 5 0xBAAC170006300005C0002140A7F3486198819C00CA0068E436088461C6600328019D40C5286C110A209DAC6302784021FBA00188030A0C50000590018C0A304B5AE50ABA36EEA8) (b 5 0x564011A006C0036F21B044230E358019D40DD5608200005C001920141602CF60D0000006356F0032000CA006700338700293780150007100318019000FC84C1108838E005C49743DC8)))

theorem d_6_5_1 : Dead 12 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0x1238BB77C (b 4 0x1EDCFFFE20830A22801D000CA00648900514000291E36401DA00650036001922401490000BC71A46DC8) (n 0x125D1B77C (b 2 0x11FFFFA9EC2247236EE29) (n 0x1C5D1B77C (b 1 0x38BA36EE29) z)))

theorem d_6_5_2 : Dead 12 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0xF111888AAAF00, t_6_5_0), (0xF022244F888F00, t_6_5_1), (0x222444888F00FF0, t_6_5_2)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 12 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 dnil)))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 12 6 97 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 12 6 97 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 12 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 97) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0x28E246976E (b 5 0x4800DDC00920031810800014F7AB00D85032891828EBB7418A0000B20031811FCEBB60207FFFD001105185069001FBC756C1E1C30A0D2003E38EAD83BC0A24600264000000110000506289182BB7BEB56025FFFEE00012FFD80000099000000040E246141CA2460B0A3891C5C9) (n 0x28E2472371 (b 5 0x40542E1808AF0CC00650032811000C6006294330984424160E87030140A04436170F58880063022E818C00C60451C48E1F5CA) (b 5 0x104832180A85C301DE14008C006550320018C00E06009E7B04C00194085FF60A502BFD82140A7F3486198819C00CA0068EA3308848251C48E46E6A)))

theorem d_6_6_0 : Dead 12 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x28E38BA36D (b 5 0x60602811021AC08A04AB032811C00DD5608200005C001940890000B0167B06C281BFF9EC1B0A066AC5B0640019400CE00670E00526F002A000E200630032001FA88C251C49746ECA) (n 0x292388976E (b 5 0x6000DF0D000C900005C0019409FFFF60C608000508C755FD139061445003A0019400C91200A28000523C6C803B400CA006C003244802920001700009590046801B000DBC8661308848251C71746E6A) (b 5 0x5000D0006706005100002E000106030000EC00000659EBF8328660C6700340019C1801440000B80004ABF2218603A06340019000FD44C12092885786B00320018C00CBD600A52471146DCA)))

theorem d_6_6_1 : Dead 12 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x71238B9C6E (b 5 0x1408BD560B80004C0019409F0CF60C900005C001BDBA001920000B80033040002841807FFF9EC29FFFEE00013E38F3D7E49909060C5900340019000CE0400A200005C00020C060001D800000C80C0000084000000040EDCF5FCA102524BA36EE2A) (n 0x71438BA36E (b 5 0x385026063A001A000C8006702005100002E000106030000EC00000659EBF233054330633801A000C8006702005100002E00012AFC8861D0B1A000C8007E426088461C6E2471743DCA) (n 0x71C5D1B6EE (b 3 0x2000C80067020051C00028F060001D018000010E3071746DCA) (n 0x91C5D1B77C (b 2 0xFFFFFFFFAAA42E38BA36EE6A) z))))

theorem d_6_6_2 : Dead 12 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0xF0F0111444888F22, t_6_6_0), (0xF111444888DDDF00, t_6_6_1), (0x111222444888F00FF0, t_6_6_2)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 12 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 dnil)))

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 12 5 60 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 12 5 60 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 12 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 60) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0x538BA36E (b 3 0x240001700070000506280002C800C604A3891C5C8) (n 0xE38BA36E (b 2 0x24000170007C48E2EDC8) z))

theorem d_7_5_0 : Dead 12 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0xF0222444888F00, t_7_5_0)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 12 G 7 5 p.2 := (dcons d_7_5_0 dnil)

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 12 6 72 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 12 6 72 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 12 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 72) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (b 3 0x24000000002900000001028000007480002E000CA0451C48E2E8CA)

theorem d_7_6_0 : Dead 12 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0xF0111222444888F00, t_7_6_0)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 12 G 7 6 p.2 := (dcons d_7_6_0 dnil)

noncomputable def a_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_6), (1, []), (2, [])]

noncomputable def b_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_7_7 (t : BinaryTree ℕ) (h1 : chunk 12 7 84 2 1 PR7 [0, 1] SN7 PX PY a_7_7 t = true)
    (h2 : chunk 12 7 84 2 0 PN7 [2] SN7 PX PY b_7_7 t = true) : Dead 12 G 7 7 t :=
  dead_of (n := 5) (k := 6) (PN := PN7) (S' := 84) (Ln := b_7_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_6_6 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_7_7_0 : BinaryTree ℕ := (b 1 0x28E2471746DCC)

theorem d_7_7_0 : Dead 12 G 7 7 t_7_7_0 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_7 : List (ℕ × BinaryTree ℕ) := [(0xF0F0111222444888F00, t_7_7_0)]

theorem D_7_7 : ∀ p ∈ T_7_7, Dead 12 G 7 7 p.2 := (dcons d_7_7_0 dnil)

def L : List ℕ := [3840, 2184, 1092, 546, 273, 240, 15]

def W : List (ℕ × ℕ) := [(1, 0), (1, 5), (3, 2), (3, 11), (6, 10), (1, 2), (3, 0), (8, 10), (9, 11)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], T_7_5, T_7_6, T_7_7]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 12 G 7 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_7_5 (tcons D_7_6 (tcons D_7_7 tnil))))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 12 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 12 ∧ p.2 < 12 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

theorem hr : ∀ S ∈ L.sublists, rok 12 W TT S = true := by decide +kernel

end c0

namespace c1

def WT : List ℕ := [0xF440F000EFF0EEE0E000DFF0DDD0D000BBB0B000A0009000888080007FF07770700060005550500044404000300022202000111010000FF00DD00BB00990000, 0x2BBB2B222AAA2A222777262224FF2400232222FF22222200202220001FFF1F111F001B111911181118001777171115551511131111111100101110000FFF0FDD, 0x4555454444FF444444004200404440003F333F223F113F003BBB3B333A2237773733351133333322331133003233322231333111303330002FFF2F222F002EEE, 0x770075777555747772227177711170FF707770006F666EEE66666444622260005F555F445F0055555544551155005444511150004FFF4F444F004C4447444644, 0xA2229F999F889F119F009999991199009888911190008FFF8F888F008EEE8E888C888B888AAA8A88898888FF8888880081118100808880007FFF7F777F007777, 0xCDDDCDCCCCFFCCCCCC88CC44CC00CA88C8CCC888C544C4CCC444C000BFFFBFBBBF00BBBBBB00BABBBAAAB0FFB0BBB000AFAAAF22AAFFAAAAAA88AA22AA00A888, 0xEFFFEFEEEEEEEAEEEAAAE8EEE888E6EEE4EEE0FFE0EEE000DFFFDFDDDF00DDDDDD00DB00D888D5DDD555D4DDD444D111D0DDD000CFCCCF88CF44CF00CEEECECC, 0xFA00F999F988F911F900F8FFF888F800F7FFF777F700F666F555F544F511F500F4FFF444F400F333F322F300F2FFF222F200F1FFF111F100F0FFF0BBF022F000, 0xFF88FF66FF44FF22FF11FF00FEFFFEEEFDFFFDDDFD00FCCCFC44FBFFFBBBFB00FAAAFA88FA22]

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih q => bif Nat.beq q 0 then x else ih (Nat.sub q 1)) l

noncomputable def wt (r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (nth WT (Nat.div r 32)) (Nat.mul 16 (Nat.mod r 32))) 65536

noncomputable def cd (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x => bif Nat.beq x 0 then 0 else
    fc (Nat.mod x 512) fun r => fc (Nat.div x 512) fun y => Nat.add (Nat.mul (ih y) 65536) (wt r)) f

noncomputable def bt (d : ℕ) : (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ :=
  Nat.rec (motive := fun _ => (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ)
    (fun k x y => k .nil x y) (fun _ ih k => ih fun l x y =>
      fc (Nat.mul 4 (Nat.mod x 32)) fun a => fc (Nat.shiftRight x 5) fun x =>
        fc (Nat.add y (Nat.mod x (Nat.pow 2 a))) fun y => fc (Nat.shiftRight x a) fun x =>
          ih (fun r x z => k (.node (cd 7 y) l r) x z) x y) d

noncomputable def b (d x : ℕ) : BinaryTree ℕ := bt d (fun t _ _ => t) x 0

def z : BinaryTree ℕ := .nil

noncomputable def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node (cd 7 c) l r

def G : ℕ := 13806

def PX : List ℕ := [1, 2, 3, 5, 6, 7, 8, 10, 12, 13]

def PY : List ℕ := [0, 4, 9, 11, 14, 15]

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

def PR7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def PN7 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

def SN7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

theorem hSN7 : SN7 = List.range 7 := by decide +kernel

theorem hPR7 : ∀ v < 7, ∀ u < v, ∃ p < PR7.length, PR7.getD p (0, 0) = (u, v) := by decide +kernel

theorem hPN7 : ∀ u < 7, ∃ p < PN7.length, ∃ v < 7, u ≠ v ∧ PN7.getD p (0, 0) = (u, v) := by decide +kernel

noncomputable def a_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, []), (3, [])]

noncomputable def b_3_2 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, []), (3, [])]

theorem u_3_2 (t : BinaryTree ℕ) (h1 : chunk 16 2 32 3 1 PR2 [0, 1] SN2 PX PY a_3_2 t = true)
    (h2 : chunk 16 2 32 3 0 PN2 [2] SN2 PX PY b_3_2 t = true) : Dead 16 G 3 2 t :=
  dead_of (n := 0) (k := 2) (PN := PN2) (S' := 32) (Ln := b_3_2) h1 (.inr h2) rfl rfl hSN2 hPX hPY hcov hPR2 hPN2 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil (qcons dnil qnil)))) (qcons dnil (qcons dnil qnil))

noncomputable def t_3_2_0 : BinaryTree ℕ := (n 0x18B00 (b 3 0xAF89350108201443E3222018E54494724) z)

theorem d_3_2_0 : Dead 16 G 3 2 t_3_2_0 := u_3_2 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_2 : List (ℕ × BinaryTree ℕ) := [(0xCFCCFA22, t_3_2_0)]

theorem D_3_2 : ∀ p ∈ T_3_2, Dead 16 G 3 2 p.2 := (dcons d_3_2_0 dnil)

noncomputable def a_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_3_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 2 1 PR3 [0, 1] SN3 PX PY a_3_3 t = true)
    (h2 : chunk 16 3 48 2 0 PN3 [2] SN3 PX PY b_3_3 t = true) : Dead 16 G 3 3 t :=
  dead_of (n := 1) (k := 2) (PN := PN3) (S' := 48) (Ln := b_3_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_3_3_0 : BinaryTree ℕ := (n 0x2257111 (b 4 0xE060E988EBFC8C725BCC657EE1D32125908F3E60C2000471BFC28844241D4002080510F8C89289DA26) (n 0x3160511 (b 2 0x84D03C862BA2007) z))

theorem d_3_3_0 : Dead 16 G 3 3 t_3_3_0 := u_3_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_3 : List (ℕ × BinaryTree ℕ) := [(0xCFCCFAAAFF66, t_3_3_0)]

theorem D_3_3 : ∀ p ∈ T_3_3, Dead 16 G 3 3 p.2 := (dcons d_3_3_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_2), (1, T_3_3), (2, T_3_3), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_3_3), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 16 3 48 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 16 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 48) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons D_3_2 (qcons D_3_3 (qcons D_3_3 (qcons dnil qnil)))) (qcons D_3_3 (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (n 0x170F30D (b 5 0xC2D1618DBDFD8C506C1E61BD5D33150A90FFC628E854699C226420C6506A11BFFE334030015B6078A20C00515E226050C6BB00CC23FC4C20224100C7806987448310FE0B19908689062EBF5B2907EED9908F085095A26) (n 0x19170E8 (b 3 0x4FF0C6FD874C7D7CA51FE18FA8C80A082E205CA7) (n 0x29186E0 (b 2 0x160191CF5014C3630DC07) (n 0x30D96E0 (b 1 0x59B961A7) z))))

theorem d_4_3_0 : Dead 16 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0xCF44D555F000, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 16 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_3), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 225 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 16 4 225 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 16 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 225) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_3_3 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x128B86B03 (n 0xF0946CF9 (b 5 0x2488718882FA3831791959B1C5F803FF102110E84F4422F33867DE0027F20AFA9DFFBE8B4E23BA41B16EF2906C5C103470379F8408BCD001F78008A14A47B79B633881610E9A05FFC800103001D03E870372063C0000001E0000000F32225D07) (n 0xF0C0A2E0 (b 5 0x8E990945B3B642511040C74C64A2E081B74F914FD4761C1D1AE78C4FFC86110C0B8E02C0031F818F30C78583C841811040D80063BA3308844FF49E1290E048) (b 5 0xF858E2421C0009F8BCC26157EA96240800108EEFCCC411C0B20C00108238203667F5D828AE5B141D8007800340018996F19946074B0000051AB3D63104702C83000420E8C0D95BB7C8AFDBCC51C0B20921115B47B4BE22395E68))) (n 0x180D5C8F2 (n 0x1299196E0 (b 5 0x404A0688E00041B5DE632A0010E583CAD79E4811F1288442417FA00295A40F18604000C800005400002C7C2594E045DABE51A0A2331192800085BBA65C1C0A2A7C1194CF800A377FBA6400B20A6913990FFC4A25178F1C09) (b 5 0x184837C63480022C16905800853A6420019689DF067ECF05DBE461815601340BFFFFE9A3EDAA800E67BC00615780036D147001E07078B0541E51BC5F1310050399009020C2C1E45F119000D10A800D3770006160F22F88C80062536309C09)) (n 0x2E1E5CB0D (b 5 0xB00120582CA3F800007881A2380010407C376D1000000071EE00A0044E000019100000C40F05A64E0021100107C374CC3A240067C3702D39AFC10E82082C35F7A686820280041FE0FE98C2308D828727183DEC4640600194FD000CE00041C2D21FE0DABDF5CC301E3821A9) (b 5 0x2000F7E06874FCC69093E5F41842211C0D20BF8904221D09051860880031600211CFEB984221D0A30D11400000D014001EFC0CFD8DCF65041340D2402F994500000C5C463961A9))))

theorem d_4_4_0 : Dead 16 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_4_4_1 : BinaryTree ℕ := (n 0x44AA5D110 (b 4 0x685186894028001086BFFF832387E4EC20C2E06C5A6D0000031F5FDCEF2243FEE3F091F7F899811868C6452315D09) (n 0x5E38DD102 (b 3 0x185C0D8B4DAF1F739E810885BFFFF8C8954BA2229) (n 0x5E395FD0D (b 1 0xBC72BCE1A9) z)))

theorem d_4_4_1 : Dead 16 G 4 4 t_4_4_1 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0x4F44AAAACFCCF000, t_4_4_0), (0xCCCCF111F999FF00, t_4_4_1)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 16 G 4 4 p.2 := (dcons d_4_4_0 (dcons d_4_4_1 dnil))

noncomputable def a_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_4_3), (2, T_4_3), (3, T_4_4)]

noncomputable def b_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_3), (3, T_4_4)]

theorem u_5_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 4 1 PR3 [0, 1] SN3 PX PY a_5_3 t = true)
    (h2 : chunk 16 3 48 4 0 PN3 [2] SN3 PX PY b_5_3 t = true) : Dead 16 G 5 3 t :=
  dead_of (n := 1) (k := 4) (PN := PN3) (S' := 48) (Ln := b_5_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_4_3 (qcons D_4_3 (qcons D_4_4 qnil)))) (qcons D_4_3 (qcons D_4_4 qnil))

noncomputable def t_5_3_0 : BinaryTree ℕ := (b 2 0x4A2900184B0E17CEC991126)

theorem d_5_3_0 : Dead 16 G 5 3 t_5_3_0 := u_5_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_3 : List (ℕ × BinaryTree ℕ) := [(0x8888B0BBF222, t_5_3_0)]

theorem D_5_3 : ∀ p ∈ T_5_3, Dead 16 G 5 3 p.2 := (dcons d_5_3_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 161 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 16 4 161 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 16 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 161) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0xF0947CE0 (n 0xC8789A89 (b 5 0x210013780087DF4006280026F001058009000311DD20D8A02C003101AAB30F799BA6A07FB000D3738106151FD332379129B78009000A1667FB7DF55395FFE99A0000000FFA8005A7848209D3BF1F29B1C6F60B4C8434483117839BAF22C2A170C4180D5128) (b 5 0xE98F430110140600068AE32D10AC8CC22140984C2A1F22342B8001080BC83BD243817080CF89C87043761087C4CDCBCE2FC0004A88088C00121D28CC990F191128)) (n 0xF095A0F8 (b 5 0x1000C800640035F2192884F44961100D20E98C50422280D0D0C500086BEE43A0920FFA90832111E621000E7A076113FF2200A827021010B78D8347E128FDC08) (n 0xF10CB86C (b 5 0x2100135000940031ADFE8310C0D000677D04A1818F90D7D47903243E818A110C1B7A075E4305DE0021100137A0620003066CA0029400136800880031600208001274C640250C058007E138C9C08) (b 5 0x2857EC7619EC1F85DF9884A28089E99094444004120020CED90945BB632514044F17ECCB40046F7F72B20710500089C004160026000C7F4C85A27FFFB2A000414E45E21971488))))

theorem d_5_4_0 : Dead 16 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_4_1 : BinaryTree ℕ := (n 0x128D55AE0 (n 0xF22578E8 (b 5 0xA00108F6800C67FFB662510DF70418474C84A280890010E80084057F067EE002C000017E182CB3FA33A1A20FF091814700031F81AF40E7F87C4438001AFD8C507C8271FCC635F821D04109C1F78DE26BA2048) (b 5 0x2F0013860658FA654321E2A0000147CE2B81D08823A1B27E0FFB99368C82B4533DA890A857EC7619EC1F84900038CC0A3240021E060018474C84A2808900109FB74CC4A210120830F0010CEF7E0DE44B15D08)) (n 0x1297184E0 (b 5 0x6E98D000628211140488008240043D31E000C611C87437251C6E2D30D7BF898A42030CFE22DB5728E0F1100004AF01C470002098BE998A85340645E0020D69E9990006403C49F71AFA8C504251AB81DE9) (n 0x1810948E0 (b 5 0x198BF319DFB486BFC42021880010A0008385A43FC19D2EB95FF000A0EB40043FFEF7D84150B64FFFD0EA00000620000C31FFEB14A847406484200035000C5000847DC00674360030FDF0018715000C6E000515FD209097C46252E30DC09) (b 5 0xF86E998E00028010542F80320FEFDAFC207FE820D0B0C00072787A60040FF60018D7ED97C51079BC46321E20A00061AE05758C485A449D3249E8169967A093FE31FE20130FF8CECC7B0C643C426E8780F413D3E99960008E8445A613D321C001699FFFF0A302E225C89))))

theorem d_5_4_1 : Dead 16 G 5 4 t_5_4_1 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_4_2 : BinaryTree ℕ := (n 0x321B134E0 (b 5 0x9FC1203400380018B001100067D7E37A68A4820031C414158146E40041C0021197E998C7F494C504359DB288000018400000CA14800622D1BC5ACE99E252E094ECDFEA3B682A135FAEB190946E80BB662A1103C0198D7E084D32225D09) (n 0x3224D48E0 (b 5 0x844241B0C8542C120D020D7987E1360B209001098009400380D000C5FE0827BC10635F827A90015E02086BF042BCA0831AFC11F2820B06C0057FFF82DC404144800864362F1C09) (n 0x522F1C0E3 (b 4 0x43CFFB002109466FF7B66140A2530A37041ABFFE474D06F40000082A143FFEB1911B8B4CAF23A663F3C362D4090010A0C000C644D291C09) (b 1 0xA45E3821A9))))

theorem d_5_4_2 : Dead 16 G 5 4 t_5_4_2 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0xF003333F222F888, t_5_4_0), (0x33334F445555F000, t_5_4_1), (0xAAAACCCCF000FF00, t_5_4_2)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 16 G 5 4 p.2 := (dcons d_5_4_0 (dcons d_5_4_1 (dcons d_5_4_2 dnil)))

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 16 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 16 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0xF128D5C10D (n 0x60F084BE89 (b 5 0x1406000523D1C6FFEA530DEFE4690405A0E47A3822A00247FFFECC5138000A85A5722BB1C8D4A1A1B800C60000062F7E72BC0C91C00083C0041E718A09484289C6E6374F577441877168A4C5221E37217001058C7619117FF91ABBAA7D1F800021243532225C0A) (b 5 0x1C1579002378009FFFFE44009DE0027FF91C3FC2772A000D011020AB37E3D74494245558B4C7055E4008DE0020FE3C56CE9A8CFD800C2AC0006382AE02D408E990945BBB642517040CB839BB074D4371897000938CBA62D47FF8C2D0026FB000A27F0430D6542E18BF90B4CC1E1290CB8A)) (n 0x16128D578E0 (b 5 0xE180018E08BC8011BC004FC7BED9D349C202416A378009FFFFE44009DE0027E3DFE90024810179F11F0F7D52AE95800362D40C900018E09BC7E11BC004A08188000012F428605F8F7D53A692A17C0193F4C66FFDFC5A81550003156500184D74CA3E260C044082ACC201E108946AB) (b 5 0x1DFFFA9A8000B0DC159F22148A83211DF7216884F4C8370E490FB791AC0CA44243723801433A641417E323870CA4500000C27FFBA61B14A2504187FB000D40039DD18D8A6D476CD41A08A0981462C251AB75C0B)))

theorem d_5_5_0 : Dead 16 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x1E1097126DD (n 0x1E108947AE0 (b 5 0xBE0F77872110A1084204940032001BFFCAD61C40400000015C1CDDDAF89138B4B8004C04E2D0020DD8E48B508003FD319048C5C1E96AC10911F191045757E391D2D32529689380000636AF4FA144A33001A023FFFA2620D84744321E2E225CAB) (b 5 0xAA80018AB2800CB07A4140020C0B00063EC33FF220C0B7A0644260908867A8840033C41978902A1108A88774C94127138678C685A35B819C085F863C2112909DCB)) (n 0x1E128B578E0 (b 5 0x5000C88009BD0310140600000A800005400002A000014B2800A50004DA0022000C58008200049D31900943016001BE3A8FD9D675C85227AFA6053A7A8F399F342050E65DBE464152133381B2FC1C7FB00CC3C212E24DCAB) (b 5 0x5F60CB445000420018E00105800853A642D10E98CB442FA642D10B0011000640033E8189FF9040648507A65160020E0A11F8FB0A3816485A222D70D10C9A89AF83DF31C000694B2800A3C2516B41C0B)))

theorem d_5_5_1 : Dead 16 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x1E128E978E0 (n 0x1E128D5C8EE (b 5 0x84422110904422120884C261108860406400320019000C80064003140026F38CB0427AA4A1818E98C7C4C180A000C74C63C251AACE1AB) (b 5 0x7C40015674C85A2571159BD148223FC4109008DC2C140985FDC721BEA1E86823D631414067BC641808FB8E0280231FB1A05C23C251AB91E4B)) (n 0x1E1290D48E0 (b 5 0x1D04107F4C860239108889C45B6BA520E058E42A160B000E7B062A25A0D21D2F91542038B8000052F7D32E85C221A0B04C2C0A3420026A001280063C251E135C0B) (b 5 0x2CE990B4474C00559D321688E9800A6A3CE56A1927000C6800837F0480890010A00083FA642812000294BDFC8AC81C4140022700105800980031FD32168900000A6E0005700020FE990A043C2522171CAB)))

theorem d_5_5_2 : Dead 16 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0x1E12970ED0D (n 0x1E129355D0D (b 5 0x9ED909450113F8240460008800320019FB0C82213088FE106800901DD31928A022C0042001A000CF4464123110442611D719D21695674C83C25261721AB) (b 5 0x2028C406886BF7252001A80010B4427F04400002C05FE800A7A0005700020FE890824A2400082A00001500000A358BA66160026058E42A160FF60D028160885023C2526B81DEB)) (n 0x1E129711303 (b 5 0x8502202109044261308808823CE340818FC0C79863C23FC19040C7E0621309020C800640032001A000C800640031D31928A023C252E1DDC0B) (b 5 0x2000C80063F0320819E98CA043AC31715858261408D086E46282111404800640031D319168C80063A63251085C23F03409020C76063C252E22610B)))

theorem d_5_5_3 : Dead 16 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_4 : BinaryTree ℕ := (n 0x1E129B12AE0 (n 0x1E12971A2E0 (b 5 0x168A0006C0033D31980B03211BB1928A02400320019000C800640037D1190494421308EB8C800640036001928976C640031C4726F30C80063C252E271C0B) (b 5 0x190012800640033F81C048006400320019E7001500000A8000053FFF82FD604153800900BF0579A082B000117E06214000729CB00150006A4004100021FC0D0281A001C000CFB800A3C252EA25C0B)) (n 0x1E12A255CE7 (b 5 0x1020C8006400323DDF830E0010900020C828005400002BE7FC16025FF0480A000014F7000A48004400002FD700178006400311D32128A03800360019000CA0008FF0380B000C80063C2536259C0B) (b 5 0x40700000A764005300025000C500088000054000029F1001674C64A2809FB0016800620000067DC002C000C700087C80057DA00288FC108007810320019FC0C426111FC24F28C6C43C2544AB9D0B)))

theorem d_5_5_4 : Dead 16 G 5 5 t_5_5_4 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_5 : BinaryTree ℕ := (n 0x1E13971130D (n 0x1E12AF1D0F4 (b 5 0x7F60D0281608850230000E6A0818B0011F7FF4A7FFAC528110580C6480041000209FE0018474C84A227EC0831000C474C84A280E000D80064003181C0037E7FC16023C254D2F1C0B) (b 5 0x4DA8ED9850501C0B028C800680004DA0022000C50C000CE7EB0007FFA002CDABF39964F37B0E2C0041415FB8E43FEE39088708060A2FBFE4641FF52B148CF6788A479BC26160026058E423C255E3A1F2B)) (n 0x1E181B134E0 (b 5 0x1BEA0019F9800A2800413D00033800109E4000CE000413C600342D00150B174CC4416490B000EC33D83A0E0C0D20009000B3F675A0027FF7BF61C422626051A1001378008202860008100000004797AC001C7FB000C3C272E24DC0B) (b 5 0x48442200C306FF9E72E0C8CFFCF9CC479BD86160026058E43FEE318001D33028ED04754CB04C487E405342CFD957C7F60C2C004C0B1C87FDC6380012625D80000458240C9860C000C20000069C000030DE80018F00083C3036279C0B)))

theorem d_5_5_5 : Dead 16 G 5 5 t_5_5_5 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_6 : BinaryTree ℕ := (n 0x1E26A91C0E8 (n 0x1E26971BB0D (b 5 0x38ED90944440044DDB212889D2C600D0C0A394A80030FFFE998A0477FFFA6F0F52003D9FFED98A04C0A3380021D00108800827A642510C04108800838400061DDEF7F2433FDFFFAA0F37B0A2C0041415FB8E423C356EBA1F2B) (b 5 0x3028C9FE7ECCC0A37200221BBE8988361E0AF38C94420004860022BBA01998146E400435F820DA8ED98944616051C30011380083F3C00635F821D04107C1F44C41B0AFA8C9443C4D2E395D0B)) (n 0x1E2E225BAE8 (b 5 0x184BFF08BC004361DB2C051415FD760BFF3FC520D857D464A2100020DFD019A00000AC0A32C3000308E99094498104819D32DF616944F4C84A277747DB3BE5C0019B89D082D0C083B0F804F31AC23C4D5238204B) (b 5 0x2FA8C9450141F82260410DAFECAC0A38E0021B5FD9501814BFF3F656051DDAE894823816417F120844281909057B866140C8783A11FC1984C23C5C44B91CAB)))

theorem d_5_5_6 : Dead 16 G 5 5 t_5_5_6 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_7 : BinaryTree ℕ := (n 0x1E44AB9CB0D (n 0x1E322258AE8 (b 5 0x11DC001940D820C240042F8BB7F841858147E1FF3F67605191F4E898824190AFA8C945FB63251180011800020C23A642511BDF0419C80096EFBC590E8577C6282B0B0677463C5C49B8216B) (b 5 0x800104FE800C7890006AF77B80343028D800000C840046BFFF831B99DBEDA09446160519800121F4000C840049BBE003210010A021980102E67100081200235D3E798422120D8642A160907FA863C6444B8204B)) (n 0x21128BC6A89 (b 5 0x1020542BA2A147AA64133FE7DFEE86041D87024027991611A11858146600044FFFC9FB43028D800000C8400437D7B7FB43028D3E8FE7E1047DFB262090643C15E719288400086000437B9D93106C23C89573A204B) (b 5 0x4F51FCF520571D064F288000628BC000042BFFA8F8A07DFD12B77D4613010C08A2EFFEE10950845743B5B941608E86C83F62F862A12F0F10C84D01F0C67A11962C318B0508FBD84366421CCE1040508AA22410A0878C642251A98D12B)))

theorem d_5_5_7 : Dead 16 G 5 5 t_5_5_7 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_8 : BinaryTree ℕ := (n 0x251A905C0F9 (n 0x25180D4B90F (b 5 0xEB8CFF800B0000056A3182D3AC0011D0D800C7FB00061400209FC10C230B40A637A60030C2D0018CBDF9CCF03241A0020DFC10C2A1120021400107F4C8502FFEF802397FFFFEB20A85F1EC7FFAA92800AE2E44E2D001BA7ABBDFE92465C44B81CCB) (b 5 0x2B7E7001FC0C800C800005DC00003105716987D1F4CDDC014007E000003103C1699C00083E1BA6610002A004140010F00082C00422D188FE1051675CC50000062AF81F3083EF9482658C006160020E09918FB4828004362921CEB9070B484A301A979C0B)) (n 0x251A99112E4 (b 5 0xD087987FF038093FC120262FCE554192120010D7E0901120021400104C5F4CC800005AE2D218FE81480C64BFA420318F00120FF882E21EB18A08D7B08648005380A1E3147C3318BADF0A4A35213BA1AB) (b 5 0xE00108F9000C908000640000298FE994A00093FA330B71691E0008633A65400002A0000144F37F4C61161425FB8E43FEE3A0904C2A826423F82404680082C00420019F40C4444A3532225CEB)))

theorem d_5_5_8 : Dead 16 G 5 5 t_5_5_8 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_9 : BinaryTree ℕ := (n 0x251E171C10D (n 0x251AAD9C10D (b 5 0x40000145F3758C5000440A00288000A184F37B0C500049FD1985B8B48723A65400002A00001500000A679C0063215231F590E7050A2FFFD86C000A29088500894003160F22F88C80064C0044001B000C7E064A3544AA5D0B) (b 5 0x13F00A002207D474CEB176400741C00293FFFE98C247EC006A001E000E7F46617EA0028B00105057EE390DE5F614400083FA32031CFE8CC300031410A0510FB4741C06092C2000018500030C4A355BB81C6B)) (n 0x2523170C8E0 (b 5 0x7C019057BBAF41061161F26402F098A00000C88C85A6277FD333A0E001880007CCF01C435F821D04107BEF4CC240049FD19B18118F448412511040F00065400432DD32BFE00001CA05340A41C6E0031E0000189E1E980104A3C32225C0B) (b 5 0x39FA8ED9E2F2B894F01660F4BE64587C01788C542280000321FCFD99601814C37FFAC62A1103C01985000843F042C0827000C7C374CC80032514FED9178949FFE0FB6780000003BA600151E0000000F295C06681F51FD3BFFFFEB1CA844A462E381C6B)))

theorem d_5_5_9 : Dead 16 G 5 5 t_5_5_9 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_10 : BinaryTree ℕ := (n 0x252E33DC10D (n 0x252E249270D (b 5 0xBB2E998A857DFE85A0819850046DFF642E0027AF0014500000C4144106363D32950A0D80CAC800424020030FCCFC1A028003DF81A604117E064103C001AFC8CC223F84120821B30015880084A5C31A4DC0B) (b 5 0x3FFFE94C254223F5D632000C94498781064BC9FD35E6EB1487F88416001A000C944BB03208F8B023FAC4122D20AE99098B487A6338E0029508E80C874004400188001300064A5C49259C0B)) (n 0x25322255CE8 (b 5 0x406800627EC006FA8002AC0010AE1FC8CF01C435F823CD0414C000906C00513720030B00104800888004E00189FC1203400380018B00110006F168C00758002301B0018500000C4F16A3FA894AE0337278FE99CA00084A5C683961AB) (b 5 0x440000186FFF58C50DC5A65791FD30C570198F9CD479D058001665C360E313F50018580082400428000031800106E1FC8CC81C41400213BBE798422120D8782C1FEC18988801C901141020F40C480084A6444AF1D0B)))

theorem d_5_5_10 : Dead 16 G 5 5 t_5_5_10 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_11 : BinaryTree ℕ := (n 0x301AA253D0D (n 0x2F1A971130D (b 5 0x144DFFEC20B443FAE880000A5FFF6B51D354A57169BFFDAD474D3295C5A6B260F1FD34960A127FFFFFFD161C04005E2428000018A84A0000000860000031BEBFFEB20A844FFFAC64F501E2D4140107989F67A4C70000061405F93100790513800D5F3F23FA860000031BA7FFEB21400000C4A6C5E3821AB) (b 5 0x10000018B2B8B4C46A3A6620001433C0C90D74C84A212082140010F1800A2800006747D32D148D75C684004300021AFF10AC423AE4280021E3001700000A80000528000032D0010ABE050CDC7FFD87FF800062D4B6540018A00000C5E3532225C0B)) (n 0x352299112E0 (b 5 0x4400050020F83B90000156000006E86C0000420001016A160008E86C0063F6351FB413FAEC1A8906A11FD722C0011D0D800DA07EA450865EFCDD84160A13C017B0C880028627CDEC30B0010480093F6320A180C474C8405A411D320E00128B46603544AA5C0B) (b 5 0x30C8CC00082400478BBE00393FFFCE9A3ABF3800E5000484000032FEC0018A000887B0006380022100109EB7F4C40631E00211F000193F6000C5000477200A00435FB0019D02800C40F05A635F821D04107C374CD48004F4B66003940000002252B8B4C6A4632225C0B)))

theorem d_5_5_11 : Dead 16 G 5 5 t_5_5_11 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_12 : BinaryTree ℕ := (n 0x5C321B18AE0 (n 0x3532291BCE0 (b 5 0x18001048008876FCE627CDE9318487F082110906C321FE8188443A142218FC0E02200041FF824050007BF0323B7D831858B466000443C9E735FFF494C26A64363821AB) (b 5 0x9FC1067FFE2D480167D5FFFB68E400003220316989FBF4CCE814006CBF62FCE005160A107203017B130800006D79C000042168CFFEF40C6123F60031C0000185027F4C6162D19800128200000108D5F93A6884000031FBE000A21800000D07FFD2630D86426A6452381F2B)) (n 0x5C44B95E70D (b 5 0x2030014FE7F8A41B0AFA8C944300800633FBDB3580000190FE7F8C416001F4000500209FD800C7E20145086051C21800190F27ECCC0A37200213BBE798422120D858686200043000221001088008B86444A4DD0B) (b 5 0x9FFEC18C3611A12040C80066000438002140500186E1FE0D4050000087808208000000207FFE1FE102FFFFFB08309289820660004380020F0011408800D00000560401C000050F4317A3E9A90A0780BB052A171FFEB193BEF10010B88972BFA1AB)))

theorem d_5_5_12 : Dead 16 G 5 5 t_5_5_12 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_13 : BinaryTree ℕ := (n 0x6444B81D10D (b 3 0x50D0D001760C6162D195FCFC1880208C88962B41C0B) (b 2 0x8442C889703A21EB))

theorem d_5_5_13 : Dead 16 G 5 5 t_5_5_13 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0xDDD0F0044448888EEEE, t_5_5_0), (0xF0011112222C444F888, t_5_5_1), (0xF00111133118888F000, t_5_5_2), (0xF00111144449F00F000, t_5_5_3), (0xF0011119999AAAAF222, t_5_5_4), (0xF002222EEEEF000FAAA, t_5_5_5), (0xF0044448F88F000FAAA, t_5_5_6), (0x101132338888F000F0FF, t_5_5_7), (0x111122228888B0BBF000, t_5_5_8), (0x111144444F008888F222, t_5_5_9), (0x11115555CCCCF000F0FF, t_5_5_10), (0x22224F445555F000F888, t_5_5_11), (0x4F448888B0BBF000F222, t_5_5_12), (0x4F448888F000F222FF66, t_5_5_13)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 16 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 (dcons d_5_5_4 (dcons d_5_5_5 (dcons d_5_5_6 (dcons d_5_5_7 (dcons d_5_5_8 (dcons d_5_5_9 (dcons d_5_5_10 (dcons d_5_5_11 (dcons d_5_5_12 (dcons d_5_5_13 dnil))))))))))))))

noncomputable def a_6_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_5_3), (2, T_5_3), (3, T_5_4)]

noncomputable def b_6_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_3), (3, T_5_4)]

theorem u_6_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 5 1 PR3 [0, 1] SN3 PX PY a_6_3 t = true)
    (h2 : chunk 16 3 48 5 0 PN3 [2] SN3 PX PY b_6_3 t = true) : Dead 16 G 6 3 t :=
  dead_of (n := 1) (k := 5) (PN := PN3) (S' := 48) (Ln := b_6_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_5_3 (qcons D_5_3 (qcons D_5_4 qnil)))) (qcons D_5_3 (qcons D_5_4 qnil))

noncomputable def t_6_3_0 : BinaryTree ℕ := (b 1 0x32225D07)

theorem d_6_3_0 : Dead 16 G 6 3 t_6_3_0 := u_6_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_3 : List (ℕ × BinaryTree ℕ) := [(0x4F448888F222, t_6_3_0)]

theorem D_6_3 : ∀ p ∈ T_6_3, Dead 16 G 6 3 p.2 := (dcons d_6_3_0 dnil)

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_3), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 16 4 64 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 16 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 64) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_5_3 (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x128D5F30D (b 5 0x10007C3320590D3EA5050000063000221E7FC1870008AFC8106300020DE80019100089C0041FD3F830FCD0019E000877701061400210FC10B0209C0031FF820E000419F13800CE08005AE1A21935135F07BD03B0940DD932205F9136A516128D5C08) (n 0x32225A0E0 (b 4 0x3A1B0018FE2D1F4D084A394B400309BB5E00426502800C6BF0412082140010A2EF174D0AE88004A81FEBDB31168DB1B000C2520971C09) (b 1 0x6444B81D09)))

theorem d_6_4_0 : Dead 16 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0x4F448888F000F222, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 16 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 97 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 16 5 97 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 16 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 97) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0xA128D5C0E3 (b 5 0x2100137800870600066CA002940013780082C004100024E98C804A180B000C406AACC3FFE266EAAAEC5A57376F89D2D4A447FFFFFE122000000010AEC5A5737B789D2D4A6716800DFAEC74C0098000000044E00001968008700000AE84000003270010B4481E128D4B8A) (n 0x150F0946AE0 (b 5 0x800000000284082ACDE8DE66EAA91FEC003404DB2E9A0A85340645E0021BB1DAFC226D6020C84004DE0020A18001B00000A3D94006280026F001088009BA63151080A0220415661FFFEFDF555080000000028400000000144000000000A100000000050810559BF1EBA24A134251AB821AA) (b 5 0x68477A885A2140021000C658C96140150682342D0B858406402E46A2F8A2FFFFFFFF8540671695CC80000064E00216887FFFFFFDF15E8CDE1C009B44A0033FA5DB0022D12800D376C0064A0022D0010E101380102C1E128D5C0B)))

theorem d_6_5_0 : Dead 16 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x1E1097112E5 (b 5 0x684B05412C1127000E6F16B0C422E08A08B04483C004FAC190886044821410EF190B44285FA662B57B930A0B83413A1B20FDC9050444260887C23C211297108B) (n 0x1E128D4C0E0 (b 5 0x1E88C5C422230A0468437232D1182B90B45AF8340019B0E994B44B3A642D12000014BDFC8AC81C41400232001300063FA642D10A270018600000DF8EB00077FFFFFB3AD0011D8E97F4E3C212E225D0B) (b 5 0x4044F4C84A280C000EF4C64A280B000C5800840033D118B8844461408D086E465A2FD31928A0233A6425140480077A6325140600063C251A9A1C0B)))

theorem d_6_5_1 : Dead 16 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0x1E12908B90D (b 5 0x20004144E9800CB4004800002DD3001568008D8BA65160020A0AFDC72150B057D47619E918848281409044221208850241540D23000E74C63C251AABA1AB) (n 0x1E12970E4E0 (b 5 0x1000CF374CA5A2105A003137BF39AC2C81C4140020A0010874C84A28089001068009C0031FD32128A02274C0065A002400001600000A80000557117BCD95903882800435F821D04107F4483C25211721EB) (b 5 0x12888206C00360019000CF4462E2B0B04C2811A10DC8CB44C0031D318A084450120019000CF4C64A280890010800640033D31928A023C252E1CDC0B)))

theorem d_6_5_2 : Dead 16 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_3 : BinaryTree ℕ := (n 0x1E129B112E8 (b 5 0x5000E000634004FD4002FFFFC1600020A200000676C0029000CF4C64A28089001080062021F0188E99094501C001B000C8006500047D31928A02C00320019000C80063C252E251C0B) (n 0x1E12A4D48E0 (b 5 0x128A022820413C32128A02240049D31928A0227A64251406800627B0006A0018A0013EA000A500041C0020A0010CEA000C500041C0020A00106EA000C50004440027000C4F4C83C25362261AB) (b 5 0x7798C001D60008E86C0063FFFF834DA8F799E06486BA64251090410A00082EC78C0089C0000317B2000022700000CB40047FFA6003AD001164BDF9CF614FFFF53584E08038C5000427D80031400109F6000C500041C0020A00106FB000C3C2549AB9C0B)))

theorem d_6_5_3 : Dead 16 G 6 5 t_6_5_3 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_4 : BinaryTree ℕ := (n 0x1E1A97112C6 (b 5 0x3F60C9450127D32128A034003BBC0029FFF91500038A4EA3CE6B0B20710500082800421D32128A02240041A0027000C7F4C84A2808DD3001968009800AE5179AFDA94390011C00083C322E1B1C0B) (n 0x1E1A9CD12E8 (b 5 0x900106D1800C840041C002140011380083F3C00635D32128848208500047C6002C00001600000AEAFA65251405074C84A280E000C8F4C84A28098001174462E2111185023C352E225C0B) (b 5 0x1800110E3000C3A63251404400084000411D32128A022400460019E98C94501A0018B0011F4C64A280C000C8DC800C840041C002140010B08800CEB000542002180010D74C83C3539A261AB)))

theorem d_6_5_4 : Dead 16 G 6 5 t_6_5_4 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_5 : BinaryTree ℕ := (n 0x1E26A25BAE0 (b 5 0x2C001050008B0440061C000031FA8FC18C2C0A31A0022C00105000843F042C0827000C9FFF180102000000081FFF58004390010D7E08741042FFFC60041AFDA8F3A2C307FFEA6B09C030719080084F7C006420020E00109E8800C3C354D375C0B) (n 0x1E2E21148E0 (b 5 0xCFC13D4800A6160518D0011600082800421F8219AC0419080086000435D32128A02240047EE00289B90018A000888004E00189E99094501A001C000C6800827A8006BFFF82BBB5A90020C23C4D44B81CAB) (b 5 0x2EF8C5056160A000D77464170A0682215E61928A0233A642514045040827D042FDB2128A0340039D31928A0300035F8189B3019981463C5C42375C0B)))

theorem d_6_5_5 : Dead 16 G 6 5 t_6_5_5 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_6 : BinaryTree ℕ := (n 0x1E39A25A0E0 (b 5 0xE0010500086FFF1C008420020E0010A0008B0440063FA751F8410041160008E86C0063E6F5800427FCFC18C2C0A31A00230000018A00084F7C006420021800106E1FECCC0A37200213BBE898836190A85823C5C44BA1DCB) (n 0x25178D512E0 (b 5 0xFE7577BFEA8800252B80D43FFFA662A1252D11FFFED5F105424A5A24DDABE18A8494B44F7C19509FC459BB25FB08A4FF9F8318581463400437DFF8318581463400427E6003210010700084F78006280020E0010500083C894D291C0B) (b 5 0x9041068009C0033C60028D8FE998A000880032512EC0C844DC1E42BD321168D6FE084103305D32B4571699B7D474CF6800006800002A3BFFFFEB1CA85F00646C100037C9C9001C4F4C8D0B45A633A5D332D0011D8E98B4E4A2F2E225C0B)))

theorem d_6_5_6 : Dead 16 G 6 5 t_6_5_6 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_7 : BinaryTree ℕ := (n 0x251AB81DD0D (b 5 0x868221C805E1315089FFF58C54227FFD6315090F3758C500044001928976064226E0F215E9908B466C7A6520000031508CFFF58C5421BFFD6315087FFFA8D61640E20A0010500084A3532269C0B) (n 0x252E215C0E3 (b 5 0x150A700C9EC7A652A119FFEB18A8478400661600209001110009C00313F825040E00062C00440019EA0015D9D474CEE000000082A14A5701987D474CC542F80322BFF83E9A0A85340645E00232F76AE9A057F484A35703BA20B) (b 5 0x15089FFF58C542E86BFFD641508FFFFFFD50C120082140010700082800474360031F37A8E9A0A849FFFAC62A143FFEB18A8437FFAC62A113E6EB18A000880032512EC0C844DC1E42BD321168CD8F4CA4A5C443821AB)))

theorem d_6_5_7 : Dead 16 G 6 5 t_6_5_7 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_8 : BinaryTree ℕ := (n 0x352E22524E0 (b 5 0x15093FFF58C5422006033210010C00086BF0412082140010F1800A2ECEA3FA8894AE033ABB5A8E9A0A85295C0661F51D33150BE00C8AFBF6C00850676B51D35150A680C928280061FFFD333400169BFFE60000133ABC5EA3A6A2A127FFEB18A844A895E381C6B) (n 0x3532225C0EE (b 5 0x18482C06330002090010700094003A0018A00138006282800610000031600001A00000A2000006C000029F1DA8E9A0A8507FFAC62A12FFFEB18A84D79BAC6280022000C944BB03211370790AF4C86A5C44A4E1AB) (b 5 0x150ABFFF58C54227FFD63150AC10FFF59054237FFFFD641508FFFFFFED06160518D0011600082800458220030E0000189BB58ED474D654283FFD631508DFFF58C5424FFFD63150AC10FFF59054277FFFFD341845046A6444B81F2B)))

theorem d_6_5_8 : Dead 16 G 6 5 t_6_5_8 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_9 : BinaryTree ℕ := (n 0x5C44B81C6E8 (b 2 0x602EC14A84B8896EB81C6B) (n 0x5C44B81D10D (b 1 0xB889703961AB) z))

theorem d_6_5_9 : Dead 16 G 6 5 t_6_5_9 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0xF000FFF111144447777, t_6_5_0), (0xF0011112222BBBBF222, t_6_5_1), (0xF00111144448F88FF00, t_6_5_2), (0xF00200031114444F000, t_6_5_3), (0xF0022229999CCCCF000, t_6_5_4), (0xF0044448888F222F333, t_6_5_5), (0x111122224F448888F222, t_6_5_6), (0x11118888BBBBF000FF00, t_6_5_7), (0x44448888DDDDF000FF00, t_6_5_8), (0x44448888F000F222FF00, t_6_5_9)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 16 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 (dcons d_6_5_3 (dcons d_6_5_4 (dcons d_6_5_5 (dcons d_6_5_6 (dcons d_6_5_7 (dcons d_6_5_8 (dcons d_6_5_9 dnil))))))))))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 97 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 16 6 97 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 16 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 97) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0xA25180D512E0 (b 5 0x374F577BFC28C2C0A3160B4A8004ABA5CD002070009589400679A002A90010400087F0340A06800700033BEE0032D00117BDF9CD612041086540F4713377BBE30404E2D0000175C5A46FFFFFFFD35168A000000011380000659D3216895C503C251A97112C) (n 0xE1E12A2578E0 (b 5 0x4A250018400000DF34005520027000D74C64A210B8448009FDC0052C000032D00117BDF9CC408210E081FFF5F23A5A964000000022700000CB400420000057420000019380085A21E8E266EA94F6289C5A5716AABB1D2D47F55295C06613800000048FA8E998A002B8B5144A302E225C0C) (b 5 0x1020542BA07E3D79BAA5F19295C5A6708000000050FF600184F4C84A29B51DB30A08504C0A3420026F001050C000C48000061FFFFF2B580061E000019680083FFFFF874C00C20DC5A5740FC713377BBE30A85295C066D0200000433A5A8E9A252B8B4CDD8ED6A3F6A60518B05A540025400000011C3C262E225C0C)))

theorem d_6_6_0 : Dead 16 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x2C1E12A255CE0 (b 5 0x10000000000030800000000001840000138B400C20404E00442087E3D7C0D5DF183EA3A669A2D23840000000284FE0936A3B6614108682C130B028D08009BC00414300036000014608000011000000073FFFDFBEA9E76570C91680083FFFFEC74C00C120020FFFFFFFF700310000000000018303C252E225C0D) (n 0x3C21128D4B8E5 (b 5 0x10886042221310A09F8C62C0042D109E990407000C7640054E002168860AFFF4D0805C5CDD5348C138B4AE054C000000022700000CB40041FFE46AEFE0060DC5A540024FFFFFFFFFFE19019BFFF83405695C83FFFFEC74B52C2000009C000060FC7BF57DB0032D12800C584A352E225C0D) (b 5 0x30742582A0B84B0289C003100023407D4995C465EF206781921AE99050561609854261211704504C111B420D2B936A47CAE32001FBE0C5047842251A971F2D)))

theorem d_6_6_1 : Dead 16 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x3C2212A25A0E0 (b 5 0x3A1B0018FFB000C27F0430A8000298616800C65EFCE6781920D00106FE086150890010A00083FA642817BF577F02A652A000C3FFFA66281404A26FFFF50B4AE456AF17A942C0011D0D800C7FD800613D321288C27842252E225CAD) (n 0x3C25180D4D8E0 (b 5 0x128B00020AEAF4C0079C000032D0013D8E9800F38000065A00217B1D30022700000CB4004763A6003CE00001968009F0EC74BA692D14000000022700000CB3A642D17BFB1D3002600000001138000065A0027BF577BFDA5814729500061FFFD331408A270001507844301AA25C0D) (b 5 0x217BF39A002B864ED5EE4007280020E001050008E86C0063F72003140010F00090003E00189E990945410380018D001050B800C4F4C0065A00216000018CBDF9CD61640E20A00105000843A6425109041068008784A301A9CDC0D)))

theorem d_6_6_2 : Dead 16 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_3 : BinaryTree ℕ := (n 0x3C251A93534E0 (b 5 0x128A02240041A0027000C7F4C84A28089D3001A00000AB40047A6002A000015695C85EF205B0B71FFF09ED00000D5C0042D140000001DD2D47E0F67FFB662813028DC80084400413D321288E8208784A322E1B1C0D) (n 0x3C251A9710AE0 (b 5 0xA0906467A6325140448008200045D31928A03400330DD32D70010B45000005351E72AA0C90900086BA641F13060224004280021E30015680084DEFCE6B0B2071050008784A3526A91C0D) (b 5 0xE98C9450110002100010474C84A280E000C78008BA632514060006240042001AE98C94441036001B000C80067A231710888C2811A10DC8CB44784A352E221C0D)))

theorem d_6_6_3 : Dead 16 G 6 6 t_6_6_3 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_4 : BinaryTree ℕ := (n 0x3C251A98D12E0 (b 5 0x400001600000ADEF9C5208844250024160020A0AFA8641B0C8742BBE3141585833AC320884426140A86824130B8602784A352E381C8D) (n 0x3C251A9CDBAE0 (b 5 0x1800108800827F0480890010FB800A800005400002FA8E99450561609858146840041C00214001138009FA8005400002A000014E800878C005351E72D85E03886BA64251090410A0008784A35321B1C0D) (b 5 0x1000CF4C64A280D000C8006280047F81C058006400320019000CD9F4CA2000286FFFEC28A0AC2C130B028D08008380042800214110018480087DC005751D328A08504784A3539B81CAD)))

theorem d_6_6_4 : Dead 16 G 6 6 t_6_6_4 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_5 : BinaryTree ℕ := (n 0x3C251AA25CAF9 (b 5 0x30675864110884C2813090502C140B8442A1309020C80063F0380880010800638004200188E99094501C001B000C8006784A3544AC9C0D) (n 0x3C251AAB9BAE0 (b 5 0x13DBE99AC321B0B04C2C0A3420020E00109E6F4CC2821413028D08008600041B87E7358590388500042741D330B00105057D4320D8642A16090577C6784A3544B961AD) (b 5 0x3E1D3001CA000000102000000081800000046F78FE71D42C150A0457B886160F05837E2390AFD8D42C1509FA8EC380BEA5B099FFFA99400000D6137FFE130A08504784A3557381CAD)))

theorem d_6_6_5 : Dead 16 G 6 6 t_6_6_5 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_6 : BinaryTree ℕ := (n 0x3C252697134E0 (b 5 0x9E99094458104E0018800109FFED80102000000081F4B51F243052020838004B39BD1310450561609858146840042A0023000C8800827A2420928A82070003280020A1000189E9800C784A4226A25C0D) (n 0x3C252E18D12E0 (b 5 0x4000015D4D474CF695C006174B5225410041160008C06C00614000031FF600184F4C84A2574B51DB41288C24160318D00116000828004E001AC0A0018700000C40000061F51D331288C24160318D001160008784A4D2E291C0D) (b 5 0x3A8E9945042826051A10010C00084400413F8240448008FDC005800002DB90014A000888004E00189E99094501A001C000C6800827A8006B880028900114800827A642515040E0006784A5C32201C0D)))

theorem d_6_6_6 : Dead 16 G 6 6 t_6_6_6 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_7 : BinaryTree ℕ := (n 0x3C252E2253CE0 (b 5 0x4060006BA632511040F00064003355D32E001514FFF58A50220B018DC80083800460019000C47E09EA3B6525118482C0631A0022C001050009C00313F8211F6041850008784A5C3BA25C0D) (n 0x3C252E225C102 (b 5 0x205822140B0482212088500C63F038088001180067A632514044800842031F0188E99094437B642515040D0006BA632514068006784A5C44A7DC0D) (b 5 0xB00104800838004E001B000F000700032741D330B0012FF8641B0C8542C120AEF8C50561609ED8C944BAC32088442411088442784A5C44B8212D)))

theorem d_6_6_7 : Dead 16 G 6 6 t_6_6_7 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_8 : BinaryTree ℕ := (n 0x3C2532225A0E0 (b 5 0xE001050008E86C0063E6F51D340A08504C0A34FF9D331288C24160318D001058008BFD40062800213DBE9985042826051A10010C0008370F9C6508A0AC2C13090580C6784A5C49B75C0D) (n 0x3C2544A91C10D (b 5 0x486C2C130B028D080083800427BC00314001070008280041BD00030E0012C09EF0010500041C0020A0010DFFE1F4D0282B0B04C2C0A3420020E0010A0008B044006301C000047C5A8F91D82784A6444B81D0D) (b 5 0x90410A0009F8C0054000029400001968009FFF874C0092000000000530000000002840000000015ABC5EA3A6914158582616051940D00189F7F4CC4A23090580C634004160021BE4E9989446120B018C68008784A8957341C0D)))

theorem d_6_6_8 : Dead 16 G 6 6 t_6_6_8 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_9 : BinaryTree ℕ := (n 0x3C3526971130D (b 5 0x1D0410DFFF180109E9E96A3F0A30B028C68008B0004140022C110018700000C26F16A3A49108A0AC2C130B028C40008640041C0021000120006B0440063C000030FA8F398504C0A342002180010D74C87860352E2261AD) (n 0x3C352E225BB0D (b 5 0x404400084000411D3212893020846D7A662813028D3FE74CC2821413028D0800828CC0061F7751FB43028E22A000CAEEEA3A6825118581470C00458220031E0000187D474CC5026051B9001088008786A4D2E24DC0D) (b 5 0xA0981468400443B7E730A09814684004275DCE31044221280120B0012FF8641B0C8742BBE3141585833AC3208844261908F090106786A5C44B79C0D)))

theorem d_6_6_9 : Dead 16 G 6 6 t_6_6_9 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_10 : BinaryTree ℕ := (n 0x3C3544AB9C0E5 (b 5 0x27FCE9985042826051A10012C10EDF4D02821413028D08008EFFF6FA08308A0AC2C130B028CC0008240043EAFB7D341044842824051C1FDE998A04C0A3300022FE4E99AC2786A5C5238204D) (n 0x3C5C39A25C0E5 (b 5 0x390010880086FFECBA6825118581470C00458220031FD3A8FC20C2C0A3720023A1B0018680FE2D47E16616051E74B57FCE9A882242B0B04C280A324020032FFCE998944616051980010DF274CC786A89573821AD) (b 5 0x2FA0C43E1B0D85000661C05D829048C46120A018CCFEF4CC5026051D7FCE99AC234230B028C9FE74CC5026051B900106E1FE0C616051C30012C09DCF4D078B87344B821AD)))

theorem d_6_6_10 : Dead 16 G 6 6 t_6_6_10 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_11 : BinaryTree ℕ := (n 0x4A302E22526E0 (b 5 0x68100000219D2D474D05429A0324A0A00187D474CC5429A03209E99128B48CF6C0065A0027FFCBD300247E7B1D2D474D820271680000B1EFEC74C002A6080000000002C4E0000001368000061FFFFF4C000064A570198C2F0000103FFF9D5EA3A6C2A14A5701987FFF4CC5424A5A22E46AEF77BBD308278B889703A21AD) (n 0x4A352E1918AE0 (b 5 0x1800108800827F0412082110011800678C00576751D338800001521FFFFF58E54294AE03320000155D9D474D054294AE0330FA8E998A85F0064574B07D344A5716987D474CD345A4F2F4B65D3489C00000027B200000A92226FFFFFACA94AE2D30F63B5A8E9A8A8494605C44B81C6D) (b 5 0xA0850580BB052A141FFEB18A84BFFFAC62A121FFEB18A844F9BAC6280022000C944BB03211370790AF4C845A3363D32E0015144FFF58C5424FFFD6315087FFF4CC611410A098146946A5C32375C0D)))

theorem d_6_6_11 : Dead 16 G 6 6 t_6_6_11 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_12 : BinaryTree ℕ := (n 0x4A3544A69C0E3 (b 5 0x5814001520DFFFFF5907FFFFFFA8308A0AC2C13090580C63400416002090010700094003A0018A00138006282800610000031600001A00000A2000006C000029F177BE720822110940090A0008946A5C703961AD) (n 0x4A5C32225BAE0 (b 5 0xB0010E00094003140027000D405000D00000510000036000014680FE2D474D65429A0324A0A001B3A583C7F4D42BFA430E000D800680031415858261C0602299FFEB19400000C54237FFD6315089FFF58C946A89523821AD) (b 5 0x50680000000030A8534064941400368100000205763717BD074DAC0034001898AC2C1109044380C04533FFD63150ABFFF58C54228000030DFFEB18A8560500000837FFFFD641508FFFFFF4D0612511848294B86444B81C6D)))

theorem d_6_6_12 : Dead 16 G 6 6 t_6_6_12 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_13 : BinaryTree ℕ := (n 0x6A5C44B81C70D (b 4 0x602EC14A85C7FFAC644000037414000020FFFFFFF50612813028CC00088400422002340A001B00000AD4B86436225C0D) (n 0x6A5C44B821B10 (b 2 0x8540048D4B889703961AD) (b 1 0xD4B8897043624D)))

theorem d_6_6_13 : Dead 16 G 6 6 t_6_6_13 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0x4440F00111122228888F000, t_6_6_0), (0xF000FFF111144448888F0FF, t_6_6_1), (0xF001111200031114444F000, t_6_6_2), (0xF00111122224444EFEEF000, t_6_6_3), (0xF00111122228888BFFFF000, t_6_6_4), (0xF0011112F2233334444F000, t_6_6_5), (0xF00111144446F668888F000, t_6_6_6), (0xF00111144448F88DDDDF000, t_6_6_7), (0xF001F11222244448888F222, t_6_6_8), (0xF0022224444AAAAF000F888, t_6_6_9), (0xF0044448888F000F222FAAA, t_6_6_10), (0x111122224444F000F0FFFF00, t_6_6_11), (0x22222F2244448888F000FF00, t_6_6_12), (0x222244448888F000FF00FF88, t_6_6_13)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 16 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 (dcons d_6_6_3 (dcons d_6_6_4 (dcons d_6_6_5 (dcons d_6_6_6 (dcons d_6_6_7 (dcons d_6_6_8 (dcons d_6_6_9 (dcons d_6_6_10 (dcons d_6_6_11 (dcons d_6_6_12 (dcons d_6_6_13 dnil))))))))))))))

noncomputable def a_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_3), (1, T_6_4), (2, T_6_4), (3, T_6_5)]

noncomputable def b_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_4), (3, T_6_5)]

theorem u_7_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 5 1 PR4 [0, 1] SN4 PX PY a_7_4 t = true)
    (h2 : chunk 16 4 64 5 0 PN4 [2] SN4 PX PY b_7_4 t = true) : Dead 16 G 7 4 t :=
  dead_of (n := 2) (k := 6) (PN := PN4) (S' := 64) (Ln := b_7_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_6_3 (qcons D_6_4 (qcons D_6_4 (qcons D_6_5 qnil)))) (qcons D_6_4 (qcons D_6_5 qnil))

noncomputable def t_7_4_0 : BinaryTree ℕ := (n 0x1A99112E0 (b 1 0x1E2E225D08) z)

theorem d_7_4_0 : Dead 16 G 7 4 t_7_4_0 := u_7_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_4 : List (ℕ × BinaryTree ℕ) := [(0x22224F448888F000, t_7_4_0)]

theorem D_7_4 : ∀ p ∈ T_7_4, Dead 16 G 7 4 p.2 := (dcons d_7_4_0 dnil)

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 16 5 80 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 16 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 80) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0x1E129B112E0 (b 5 0x14001110009C00313D32128A820700031A0021DEA001968008580000632F7E7358590388280041400210E990944241041A0027000C7F4C84A2C000828FFA002BA1000000C9C0042D1600BFFFFBE2A0000000001541E128D5C0A) (n 0x251A99112E0 (b 5 0x150BE00C8DD8E960FF0A30B028C68008B0004140022C110018700000C26F16B0009420020E0010A0008B0440063C000030FAC0019080086000435D32128848208500043BC60032D0010A17E98010AD5EE4008280020E0010500083C2544A91C0B) (n 0x352E225C10D (b 3 0x4A57019BFFFDAD474D454294AE03309BB5A8E9A4A844A3544B81C6B) z)))

theorem d_7_5_0 : Dead 16 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0x222244448888F000FF00, t_7_5_0)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 16 G 7 5 p.2 := (dcons d_7_5_0 dnil)

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 96 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 16 6 96 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 16 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 96) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (n 0x3C251A908B8E0 (b 5 0x4E00001968009EC74C0079C000032D0010BF5D8E980150000000089C000032D0013DFD8E980130000000089C000032D00115C43005EFEC74B52D8000000044E00001968009FFFEFEC74C00C8000000044E00001968008BFFEFEC74C00C8000000044E000019680087FFEFEC74C00C8000000044E0000196800943C251A971C0C) (b 5 0xA0A0018400000C68000061C00003100000187D474CC282B0B04C24160318D0010A000838004140020A0013800627A642515040E000634004E001880013ED800AB40042BA60032D0010AE9800C784A3521225C0D))

theorem d_7_6_0 : Dead 16 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_7_6_1 : BinaryTree ℕ := (n 0x3C252E225C0F9 (b 5 0x304C24160318D0010A000838004140020A00138006282800610000031A000018700000C40000062020000042C00000021600000010CE96A3A68141585826120B018C68008500041C0020A001050008784A3544A69C0D) (n 0x3C352E22578E0 (b 4 0xA001050009C003141400308000018D00000C380000620000031010000021600000010B000000083068000000510000000002ABB1D2D474D4784A5C44B821AD) (n 0x3C352E225C10D (b 3 0x585826120B018C68008786A5C44B41C0D) (b 2 0x150A52B80CC946A5C32225C0D))))

theorem d_7_6_1 : Dead 16 G 7 6 t_7_6_1 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0xF001111222288888F88F000, t_7_6_0), (0x1111222244448888F000FF00, t_7_6_1)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 16 G 7 6 p.2 := (dcons d_7_6_0 (dcons d_7_6_1 dnil))

noncomputable def a_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_6), (1, []), (2, [])]

noncomputable def b_7_7 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_7_7 (t : BinaryTree ℕ) (h1 : chunk 16 7 112 2 1 PR7 [0, 1] SN7 PX PY a_7_7 t = true)
    (h2 : chunk 16 7 112 2 0 PN7 [2] SN7 PX PY b_7_7 t = true) : Dead 16 G 7 7 t :=
  dead_of (n := 5) (k := 6) (PN := PN7) (S' := 112) (Ln := b_7_7) h1 (.inr h2) rfl rfl hSN7 hPX hPY hcov hPR7 hPN7 (by decide) (by decide) (qcons D_6_6 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_7_7_0 : BinaryTree ℕ := (n 0x784A352E21112E0 (b 4 0x1A000018700000C40000062020000042C0000002160000001060D0000000A20000000005305800000000308000000000018600C00000000000F2000000000000007E00000000000003A00000000000001C28784A352E225C0F) (n 0x784A352E225C0E3 (b 3 0xD0010A000838004140020A00138006F0946A5C44A4DC0F) (n 0x784A352E225C0F9 (b 2 0x304C2F0946A5C44B81CAF) (b 1 0xF0946A5C44B821AF))))

theorem d_7_7_0 : Dead 16 G 7 7 t_7_7_0 := u_7_7 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_7 : List (ℕ × BinaryTree ℕ) := [(0xF001111222244448888F000FF00, t_7_7_0)]

theorem D_7_7 : ∀ p ∈ T_7_7, Dead 16 G 7 7 p.2 := (dcons d_7_7_0 dnil)

noncomputable def a_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_4), (1, T_7_5), (2, T_7_5), (3, T_7_6)]

noncomputable def b_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_5), (3, T_7_6)]

theorem u_8_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 5 1 PR5 [0, 1] SN5 PX PY a_8_5 t = true)
    (h2 : chunk 16 5 80 5 0 PN5 [2] SN5 PX PY b_8_5 t = true) : Dead 16 G 8 5 t :=
  dead_of (n := 3) (k := 7) (PN := PN5) (S' := 80) (Ln := b_8_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_7_4 (qcons D_7_5 (qcons D_7_5 (qcons D_7_6 qnil)))) (qcons D_7_5 (qcons D_7_6 qnil))

noncomputable def t_8_5_0 : BinaryTree ℕ := (n 0x1E1A97112E0 (b 2 0x4E000019680083C251A971C0B) z)

theorem d_8_5_0 : Dead 16 G 8 5 t_8_5_0 := u_8_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_5 : List (ℕ × BinaryTree ℕ) := [(0xF00222244448888F000, t_8_5_0)]

theorem D_8_5 : ∀ p ∈ T_8_5, Dead 16 G 8 5 p.2 := (dcons d_8_5_0 dnil)

noncomputable def a_8_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_5), (1, T_7_6), (2, T_7_6), (3, T_7_7)]

noncomputable def b_8_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_6), (3, T_7_7)]

theorem u_8_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 96 4 1 PR6 [0, 1] SN6 PX PY a_8_6 t = true)
    (h2 : chunk 16 6 96 4 0 PN6 [2] SN6 PX PY b_8_6 t = true) : Dead 16 G 8 6 t :=
  dead_of (n := 4) (k := 7) (PN := PN6) (S' := 96) (Ln := b_8_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_7_5 (qcons D_7_6 (qcons D_7_6 (qcons D_7_7 qnil)))) (qcons D_7_6 (qcons D_7_7 qnil))

noncomputable def t_8_6_0 : BinaryTree ℕ := (b 1 0x784A352E225C0D)

theorem d_8_6_0 : Dead 16 G 8 6 t_8_6_0 := u_8_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_6 : List (ℕ × BinaryTree ℕ) := [(0xF001111222244448888F000, t_8_6_0)]

theorem D_8_6 : ∀ p ∈ T_8_6, Dead 16 G 8 6 p.2 := (dcons d_8_6_0 dnil)

def L : List ℕ := [61440, 34952, 17476, 8738, 4369, 3840]

def W : List (ℕ × ℕ) := [(1, 9), (2, 14), (1, 0), (10, 11), (2, 0), (3, 0), (10, 9), (13, 15)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], T_8_5, T_8_6]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 16 G 8 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_8_5 (tcons D_8_6 tnil)))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 16 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 16 ∧ p.2 < 16 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

theorem hr : ∀ S ∈ L.sublists, rok 16 W TT S = true := by decide +kernel

end c1

namespace c2

def WT : List ℕ := [0xF010F0008F0088F08880880080007FF077F0770070F070001FF01F101F0010F0101010000FF00F800F100F000E0008F008000700010000F0009000800010000, 0x666666061FFF1FF11F1F1F1119F119911911177111FF11F911F111F011911171111F111911111110110110F110110FFF0FF10FF00FE00F8F0F800F0F0F090F08, 0xEE00E88EE0EEE00E9FF99F9999FF99F9999F9999999199908FFF8FF88F8F8F88898F8989898888FF88F88898888F888988888880777F7777777077077077666F, 0xFFF0FF8FFF1FFF0FFF00F8FFF88FF0FFF0F0F00FF000EFEEEF0EEEFEEEEFEEEEEEE0EE8EEE0FEE0E]

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun x _ ih q => bif Nat.beq q 0 then x else ih (Nat.sub q 1)) l

noncomputable def wt (r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (nth WT (Nat.div r 32)) (Nat.mul 16 (Nat.mod r 32))) 65536

noncomputable def cd (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x => bif Nat.beq x 0 then 0 else
    fc (Nat.mod x 128) fun r => fc (Nat.div x 128) fun y => Nat.add (Nat.mul (ih y) 65536) (wt r)) f

noncomputable def bt (d : ℕ) : (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ :=
  Nat.rec (motive := fun _ => (BinaryTree ℕ → ℕ → ℕ → BinaryTree ℕ) → ℕ → ℕ → BinaryTree ℕ)
    (fun k x y => k .nil x y) (fun _ ih k => ih fun l x y =>
      fc (Nat.mul 4 (Nat.mod x 32)) fun a => fc (Nat.shiftRight x 5) fun x =>
        fc (Nat.add y (Nat.mod x (Nat.pow 2 a))) fun y => fc (Nat.shiftRight x a) fun x =>
          ih (fun r x z => k (.node (cd 6 y) l r) x z) x y) d

noncomputable def b (d x : ℕ) : BinaryTree ℕ := bt d (fun t _ _ => t) x 0

def z : BinaryTree ℕ := .nil

noncomputable def n (c : ℕ) (l r : BinaryTree ℕ) : BinaryTree ℕ := .node (cd 6 c) l r

def G : ℕ := 5758

def PX : List ℕ := [1, 2, 3, 4, 5, 6, 9, 10, 12]

def PY : List ℕ := [0, 7, 8, 11, 13, 14, 15]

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

noncomputable def t_3_2_0 : BinaryTree ℕ := (b 1 0x15603)

theorem d_3_2_0 : Dead 16 G 3 2 t_3_2_0 := u_3_2 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_2 : List (ℕ × BinaryTree ℕ) := [(0x70F1171, t_3_2_0)]

theorem D_3_2 : ∀ p ∈ T_3_2, Dead 16 G 3 2 p.2 := (dcons d_3_2_0 dnil)

noncomputable def a_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, []), (2, [])]

noncomputable def b_3_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_3_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 2 1 PR3 [0, 1] SN3 PX PY a_3_3 t = true)
    (h2 : chunk 16 3 48 2 0 PN3 [2] SN3 PX PY b_3_3 t = true) : Dead 16 G 3 3 t :=
  dead_of (n := 1) (k := 2) (PN := PN3) (S' := 48) (Ln := b_3_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_3_3_0 : BinaryTree ℕ := (b 3 0x1A1801467863063B031896AF14C0000A23C9E5)

theorem d_3_3_0 : Dead 16 G 3 3 t_3_3_0 := u_3_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_3_3 : List (ℕ × BinaryTree ℕ) := [(0xF0F19F18F8F, t_3_3_0)]

theorem D_3_3 : ∀ p ∈ T_3_3, Dead 16 G 3 3 p.2 := (dcons d_3_3_0 dnil)

noncomputable def a_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_2), (1, T_3_3), (2, T_3_3), (3, [])]

noncomputable def b_4_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_3_3), (3, [])]

theorem u_4_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 3 1 PR3 [0, 1] SN3 PX PY a_4_3 t = true)
    (h2 : chunk 16 3 48 3 0 PN3 [2] SN3 PX PY b_4_3 t = true) : Dead 16 G 4 3 t :=
  dead_of (n := 1) (k := 3) (PN := PN3) (S' := 48) (Ln := b_4_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons D_3_2 (qcons D_3_3 (qcons D_3_3 (qcons dnil qnil)))) (qcons D_3_3 (qcons dnil qnil))

noncomputable def t_4_3_0 : BinaryTree ℕ := (n 0x89CC7 (b 3 0x1844EDF4A325345101002B6301050748214605) z)

theorem d_4_3_0 : Dead 16 G 4 3 t_4_3_0 := u_4_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_3 : List (ℕ × BinaryTree ℕ) := [(0xF0F19F18888, t_4_3_0)]

theorem D_4_3 : ∀ p ∈ T_4_3, Dead 16 G 4 3 p.2 := (dcons d_4_3_0 dnil)

noncomputable def a_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_3_3), (1, []), (2, [])]

noncomputable def b_4_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_4_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 102 2 1 PR4 [0, 1] SN4 PX PY a_4_4 t = true)
    (h2 : chunk 16 4 102 2 0 PN4 [2] SN4 PX PY b_4_4 t = true) : Dead 16 G 4 4 t :=
  dead_of (n := 2) (k := 3) (PN := PN4) (S' := 102) (Ln := b_4_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_3_3 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_4_4_0 : BinaryTree ℕ := (n 0x348942D (n 0x8CE8D9 (b 5 0x8442FA210885DFC6411061C00840C6200317F0028A3BF95FFFC9DCEE4E8A1887FFBC9E119116C0CA044FD0651831FC3490FE0090023FFE2207E12FFF89053A9E6) (b 5 0x3EA00518C2A85FA530CBBC3E9870000A200317F0028A3C015FFE08C1FD0227FFC11825790451AC58034000127E043CC2F5CE54FC18E8AFB8485020C5139822D7F8779840065103500802906282491D3C9A6)) (n 0x66D63D1 (b 5 0xCEE0789E030B044C18F23F4011E9AC8B263209845F462003FD80223F0CFE0890024001208450BFCA21800D22EDDF89840064040051C797E31263BC187E0E90C2F2E253F000031800E426912D667) (n 0x6742C73 (b 2 0x283C4146FC68ACDAC9A27) z)))

theorem d_4_4_0 : Dead 16 G 4 4 t_4_4_0 := u_4_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_4_4 : List (ℕ × BinaryTree ℕ) := [(0x11F18F8899F9FFF0, t_4_4_0)]

theorem D_4_4 : ∀ p ∈ T_4_4, Dead 16 G 4 4 p.2 := (dcons d_4_4_0 dnil)

noncomputable def a_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_4_3), (2, T_4_3), (3, T_4_4)]

noncomputable def b_5_3 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_3), (3, T_4_4)]

theorem u_5_3 (t : BinaryTree ℕ) (h1 : chunk 16 3 48 4 1 PR3 [0, 1] SN3 PX PY a_5_3 t = true)
    (h2 : chunk 16 3 48 4 0 PN3 [2] SN3 PX PY b_5_3 t = true) : Dead 16 G 5 3 t :=
  dead_of (n := 1) (k := 4) (PN := PN3) (S' := 48) (Ln := b_5_3) h1 (.inr h2) rfl rfl hSN3 hPX hPY hcov hPR3 hPN3 (by decide) (by decide) (qcons dnil (qcons D_4_3 (qcons D_4_3 (qcons D_4_4 qnil)))) (qcons D_4_3 (qcons D_4_4 qnil))

noncomputable def t_5_3_0 : BinaryTree ℕ := (b 1 0x250B05)

theorem d_5_3_0 : Dead 16 G 5 3 t_5_3_0 := u_5_3 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_3 : List (ℕ × BinaryTree ℕ) := [(0xF8F8899F9, t_5_3_0)]

theorem D_5_3 : ∀ p ∈ T_5_3, Dead 16 G 5 3 p.2 := (dcons d_5_3_0 dnil)

noncomputable def a_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_3), (1, T_4_4), (2, T_4_4), (3, [])]

noncomputable def b_5_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_4_4), (3, [])]

theorem u_5_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 90 3 1 PR4 [0, 1] SN4 PX PY a_5_4 t = true)
    (h2 : chunk 16 4 90 3 0 PN4 [2] SN4 PX PY b_5_4 t = true) : Dead 16 G 5 4 t :=
  dead_of (n := 2) (k := 4) (PN := PN4) (S' := 90) (Ln := b_5_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_4_3 (qcons D_4_4 (qcons D_4_4 (qcons dnil qnil)))) (qcons D_4_4 (qcons dnil qnil))

noncomputable def t_5_4_0 : BinaryTree ℕ := (n 0x8CE250 (b 5 0xBD3B1442FE21C1EB2E8C8CC2206331E3268E8DF40086BDE4FB80223B0E82300331119400CBE8630C3308AB8C81F00AEACC4308BDBE94D7C49961246601DE00C40400B03145A6) (n 0x387932D (b 5 0xFFCB31847C0C00E3FA0055EF5F135078FFFF88BDF8E6618F1A400E04421BEFE20A1CD14C006274CC53089CBE94F20E00CE6DCDE6202191E7515030701500002904A187FE210F10874519C7A26) (n 0x44B5E47 (b 4 0x70683C65E23D0A85DEA944CA1110592218808014CD7A4B01A0F1A84800BF4C7512D8E7) (n 0x671E873 (b 3 0x3F3FFF996946200328018808015D7748896C7D47) z))))

theorem d_5_4_0 : Dead 16 G 5 4 t_5_4_0 := u_5_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_4 : List (ℕ × BinaryTree ℕ) := [(0x11F188888F88FFF0, t_5_4_0)]

theorem D_5_4 : ∀ p ∈ T_5_4, Dead 16 G 5 4 p.2 := (dcons d_5_4_0 dnil)

noncomputable def a_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_4_4), (1, []), (2, [])]

noncomputable def b_5_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_5_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 129 2 1 PR5 [0, 1] SN5 PX PY a_5_5 t = true)
    (h2 : chunk 16 5 129 2 0 PN5 [2] SN5 PX PY b_5_5 t = true) : Dead 16 G 5 5 t :=
  dead_of (n := 3) (k := 4) (PN := PN5) (S' := 129) (Ln := b_5_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_4_4 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_5_5_0 : BinaryTree ℕ := (n 0x422896C7 (n 0x414B60D6 (b 5 0x1418C519DCB003C4EB5421870EC006CFE390887827FD2440002200011000482150F86026F2E253F8024008FFF89FF60CE67CFD3D0F38A18014C05FFC4FAF9781E710019210014A07FFC0E228F2FAE8) (b 5 0xF0001187F400A3B06006800027E801040000A31F70061C00028800C5FC00A28F0057FFE27E8113FFF883862E661D1802880001440024A7F30C54F71E331470D60200A37FFC5208BE75948546FE210BF08428296D0AE8)) (n 0x43CB59C3 (b 5 0x3C084006617E7D2200010C006E5C64A1D197F0C82613FFD218F192C6C660C3B0F970110442ACC3DFE0061000028F80801BE5C486003909430EF0E998C6123C2FD30F80001840000A848F2D8E8) (b 5 0x844221308848221508B98E02204318B1C20A004E22D0904C22FA31FE1904C2FA2701504C24110884428796B38A8)))

theorem d_5_5_0 : Dead 16 G 5 5 t_5_5_0 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_1 : BinaryTree ℕ := (n 0x43CE9E56 (n 0x43CCDE49 (b 5 0x187B851E21001E10010C26BC8480AC88D1C0621D0A84FDF490022E6721050FF8440E310BB0A43CE2A0B8442A110F488828796C7CE8) (b 5 0x3C71916746E5C6430C1904DC87611088442A110F4884241108858221108844221608B68F024128F1C00A0048799BD8E8)) (n 0x444B59C4 (b 5 0x70683C65E23D0904C2E5C04E0D078CBC47A1509F1E7E98800000C306005400020B55B19BEBF482120904FF86811001963BE15030120BF00107F86879D47B08) (b 5 0xA8A34289000041EF2E3320050E9865B9BCCA0EE85C090542215091C00841200ADCAE41812C10D42211E6188643015088542C70023801F88B428896B3928)))

theorem d_5_5_1 : Dead 16 G 5 5 t_5_5_1 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_2 : BinaryTree ℕ := (n 0x4671EC6C (n 0x45AF23EC (b 5 0xDFF214704F0C843141904A187C821B1087884611A10B28C70431235FFCDB30C00015000000C211A1084E5C5A0C4168A1029400FA8436210F288C28996C7D08) (b 5 0x1840D02A11090482A12C46528E0A00008280005807FE430E08E2E180C302202189EF5148586200350BFBF12044EFCC440019CC8C42E4250985428B63D0A68)) (n 0xA44B5D44 (b 5 0x800CBC0621D0A85F44380FC55E3F023160801472E5F8CE4AC48012C40C53888A2E3CA5B1B19830EFBF093E81EC611D398A39634017FFE08C11EFF0237D00118006785EE262D1802AC5A35BF20A08E3B0E8CE3E4D88) (b 5 0x17F0D42381FFFA71E3F0000470A35AA1D61E20A57E345E610D0A821628C200328019800D0503F8CF6E5CA6E08E2C79440065003F6E32705A3C670036E5423438C4246C15961F88B434896BA928)))

theorem d_5_5_2 : Dead 16 G 5 5 t_5_5_2 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_5_5_3 : BinaryTree ℕ := (n 0x1E5ACE373 (n 0x1E44B5E47 (b 5 0x788B42A1135E02D0E8CBF864130BFFD90C2040A7103EFA74CC8143002B840C000207FF4F40102C786007E9EFD0038F7F418021FACB6CC36210B448CE0064003141002C00011F8CB70D444320018E08017CB949A79147C88) (b 5 0x1F4012FC9C821A080D83404FFFBE0DA543141002BE997299030120A8602A0438011C00C40400AE7E2450F08890421DC1306430150B8541463C896BD8E9)) (n 0x225ACDAC7 (b 5 0x128A41062003A075D43385A946B0033FF3D43110A02B04310019C00C80062820053E58245443000C400658F0051C02A2C03FEB18A8473F0AC6FB0022000CB2200A380005788023400C42063CB59C7D69) (n 0x2D671E873 (b 3 0x12896106374A8570AD28C400644B59BA8E9) (b 1 0x5ACE3ECE69))))

theorem d_5_5_3 : Dead 16 G 5 5 t_5_5_3 := u_5_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_5_5 : List (ℕ × BinaryTree ℕ) := [(0xF0F0011118888EE8E, t_5_5_0), (0xF0FF011118888EEFE, t_5_5_1), (0xFF0F000F0F11F18888, t_5_5_2), (0x111111F18888F0FFFFF0, t_5_5_3)]

theorem D_5_5 : ∀ p ∈ T_5_5, Dead 16 G 5 5 p.2 := (dcons d_5_5_0 (dcons d_5_5_1 (dcons d_5_5_2 (dcons d_5_5_3 dnil))))

noncomputable def a_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_3), (1, T_5_4), (2, T_5_4), (3, T_5_5)]

noncomputable def b_6_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_4), (3, T_5_5)]

theorem u_6_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 4 1 PR4 [0, 1] SN4 PX PY a_6_4 t = true)
    (h2 : chunk 16 4 64 4 0 PN4 [2] SN4 PX PY b_6_4 t = true) : Dead 16 G 6 4 t :=
  dead_of (n := 2) (k := 5) (PN := PN4) (S' := 64) (Ln := b_6_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons D_5_3 (qcons D_5_4 (qcons D_5_4 (qcons D_5_5 qnil)))) (qcons D_5_4 (qcons D_5_5 qnil))

noncomputable def t_6_4_0 : BinaryTree ℕ := (n 0x8CE3D0 (b 3 0x1660497D79C901A0F1A853C5B8B0550AC6) (n 0x3C899C7 (b 2 0x80001446ECB6CF19C7D86) (n 0x44996C7 (b 1 0x799C7E67) z)))

theorem d_6_4_0 : Dead 16 G 6 4 t_6_4_0 := u_6_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_4 : List (ℕ × BinaryTree ℕ) := [(0xF0F0FF011118888, t_6_4_0)]

theorem D_6_4 : ∀ p ∈ T_6_4, Dead 16 G 6 4 p.2 := (dcons d_6_4_0 dnil)

noncomputable def a_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_4), (1, T_5_5), (2, T_5_5), (3, [])]

noncomputable def b_6_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_5_5), (3, [])]

theorem u_6_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 97 3 1 PR5 [0, 1] SN5 PX PY a_6_5 t = true)
    (h2 : chunk 16 5 97 3 0 PN5 [2] SN5 PX PY b_6_5 t = true) : Dead 16 G 6 5 t :=
  dead_of (n := 3) (k := 5) (PN := PN5) (S' := 97) (Ln := b_6_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_5_4 (qcons D_5_5 (qcons D_5_5 (qcons dnil qnil)))) (qcons D_5_5 (qcons dnil qnil))

noncomputable def t_6_5_0 : BinaryTree ℕ := (n 0x4147A264 (b 5 0x1478C9C4631E31FE1A87F443003701504C24110884424140FC0840A68A80031786629845E5F4A37F2C66D1D19FFE8018800C00C611DFFFD30FB08000204003FC010228F2F8E8) (n 0x414B64D1 (b 5 0x7108C221181084594638218918A50015CB8C9C1A0F19788F42A1BFFD21971938341E32F11E8542FFFA44000215B190C3866E43FE130602828F47B08) (b 5 0x7E7E90840C00CC0073461FF966308001801D780000C3FA0051C35DB30E0853424B00004100002F971938341E32F11E85423FFFFA620000030AD22D99C0066103E0A8235147042F0C8531619430F9048296C9D88)))

theorem d_6_5_0 : Dead 16 G 6 5 t_6_5_0 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_1 : BinaryTree ℕ := (n 0x43CCDAC7 (b 5 0x372B90604B04360F00890421D9108482A1A0C0582C115C19288410660033801F88B42A175D42669491CB8C9C1A0F19788F4287932D928) (n 0x45B1E5EC (b 5 0x10540790A382E17FE03204704A17FFFDB3128A8106286005800023BD22B99C0063025741E0482A03CC540C05030120B0542411821A000C40068799BA8E8) (b 5 0x3400C4106817810800EAA86282045172E32F0683C65E23D0A867FFFF4C242000075C32DB30E0853424B00004100002F971938341E32F11E854240BFFFFA83B95A05747000C7848B63D0A48)))

theorem d_6_5_1 : Dead 16 G 6 5 t_6_5_1 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_5_2 : BinaryTree ℕ := (n 0xD3CB63F3 (b 4 0xE6949440000A5C2D40A88E001F3424018534B0AFD65A8670B528D600638200577A45433800D41E00B4799C7E68) (n 0x1E5ACE3F3 (b 3 0xA69615FACB5CC4A2A0418A18016000083C8932D8E9) (n 0x1E5B1F873 (b 1 0x3CB63CBE69) z)))

theorem d_6_5_2 : Dead 16 G 6 5 t_6_5_2 := u_6_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_5 : List (ℕ × BinaryTree ℕ) := [(0xF0F000FF011117777, t_6_5_0), (0xF00F0011119999FFF0, t_6_5_1), (0xF0011118888FF0FFFF0, t_6_5_2)]

theorem D_6_5 : ∀ p ∈ T_6_5, Dead 16 G 6 5 p.2 := (dcons d_6_5_0 (dcons d_6_5_1 (dcons d_6_5_2 dnil)))

noncomputable def a_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_5_5), (1, []), (2, [])]

noncomputable def b_6_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, [])]

theorem u_6_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 97 2 1 PR6 [0, 1] SN6 PX PY a_6_6 t = true)
    (h2 : chunk 16 6 97 2 0 PN6 [2] SN6 PX PY b_6_6 t = true) : Dead 16 G 6 6 t :=
  dead_of (n := 4) (k := 5) (PN := PN6) (S' := 97) (Ln := b_6_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_5_5 (qcons dnil (qcons dnil qnil))) (qcons dnil qnil)

noncomputable def t_6_6_0 : BinaryTree ℕ := (n 0x20A3CB57C4 (b 5 0x2040110000900004400023FFF13CB949C1A0F19788F42A1BFFD20E020001C7C0000C2000051C398031634017FFF883FFFE66DDC32F239000050EA08000000110250785E297FD7C3D0F4941E1789DE75F0FC3D25820055FFD3D0040E18014A07FFC4F0828F2DAC9) (n 0x20A3CB64D6 (b 5 0x879446120884422130984C24110B045B47C128F18C00E004E22D0A845F462003F1168543FA2F0108742414796AF92A) (b 5 0x3048E004700320018A0801600008EF48BE620885C04668F005E08DFF915030120AC78C40065003F6E32705A3C670036E542784C3865003EA140742414796C9AEA)))

theorem d_6_6_0 : Dead 16 G 6 6 t_6_6_0 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_1 : BinaryTree ℕ := (n 0x20D3CB5AC7 (b 5 0x1000C50400B0000410000290080001CB056916D0E0033081D0502A13446528E086FF90A382FFE420E0A01FF90CC000106E0AC78C4006700320018A08015FACB6CC2170F0542414896C7A2A) (n 0x21E5ACE3CB (b 5 0xC10D000620032801FB6B9094520831001A03AEB9A7FFFF4DE1E0E856086200338019000C50400AFD65AE62515020C50C00B00004507E3D0045800000023FFFD76CF01E0B05A24641A796BA8EA) (b 5 0x4008E0064003141002F840C000207FF4CB8D1C168F19400C400640031410028C00014BBB85A915D4E0031812BA0F0241341E6292896106374A8530A060281809058243CB59C7A0A)))

theorem d_6_6_1 : Dead 16 G 6 6 t_6_6_1 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def t_6_6_2 : BinaryTree ℕ := (n 0x51E5ABE3C9 (b 3 0xA000001E02E1E0A8602A3C896C792A) (n 0x51E5B1EB73 (b 2 0xE0001440000AA3CB57C7E6A) (b 1 0xA3CB63E4E6A)))

theorem d_6_6_2 : Dead 16 G 6 6 t_6_6_2 := u_6_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_6_6 : List (ℕ × BinaryTree ℕ) := [(0xF00F00F0F111188888F88, t_6_6_0), (0xF00F000F0F11111F1F8888, t_6_6_1), (0xF00F0011118888EEEEFFF0, t_6_6_2)]

theorem D_6_6 : ∀ p ∈ T_6_6, Dead 16 G 6 6 p.2 := (dcons d_6_6_0 (dcons d_6_6_1 (dcons d_6_6_2 dnil)))

noncomputable def a_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, []), (1, T_6_4), (2, T_6_4), (3, T_6_5)]

noncomputable def b_7_4 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_4), (3, T_6_5)]

theorem u_7_4 (t : BinaryTree ℕ) (h1 : chunk 16 4 64 5 1 PR4 [0, 1] SN4 PX PY a_7_4 t = true)
    (h2 : chunk 16 4 64 5 0 PN4 [2] SN4 PX PY b_7_4 t = true) : Dead 16 G 7 4 t :=
  dead_of (n := 2) (k := 6) (PN := PN4) (S' := 64) (Ln := b_7_4) h1 (.inr h2) rfl rfl hSN4 hPX hPY hcov hPR4 hPN4 (by decide) (by decide) (qcons dnil (qcons D_6_4 (qcons D_6_4 (qcons D_6_5 qnil)))) (qcons D_6_4 (qcons D_6_5 qnil))

noncomputable def t_7_4_0 : BinaryTree ℕ := (b 1 0x10F338E6)

theorem d_7_4_0 : Dead 16 G 7 4 t_7_4_0 := u_7_4 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_4 : List (ℕ × BinaryTree ℕ) := [(0xF0F0011F18888, t_7_4_0)]

theorem D_7_4 : ∀ p ∈ T_7_4, Dead 16 G 7 4 p.2 := (dcons d_7_4_0 dnil)

noncomputable def a_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_4), (1, T_6_5), (2, T_6_5), (3, T_6_6)]

noncomputable def b_7_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_5), (3, T_6_6)]

theorem u_7_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 4 1 PR5 [0, 1] SN5 PX PY a_7_5 t = true)
    (h2 : chunk 16 5 80 4 0 PN5 [2] SN5 PX PY b_7_5 t = true) : Dead 16 G 7 5 t :=
  dead_of (n := 3) (k := 6) (PN := PN5) (S' := 80) (Ln := b_7_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_6_4 (qcons D_6_5 (qcons D_6_5 (qcons D_6_6 qnil)))) (qcons D_6_5 (qcons D_6_6 qnil))

noncomputable def t_7_5_0 : BinaryTree ℕ := (n 0xA1A796C7 (b 4 0x128A810638600522200003AE196D9870439A125100002F971938341E32F11E8542828F2D888) (n 0xA3CB63F3 (b 1 0x147912D8E8) z))

theorem d_7_5_0 : Dead 16 G 7 5 t_7_5_0 := u_7_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_5 : List (ℕ × BinaryTree ℕ) := [(0xF00F0011118888FFF0, t_7_5_0)]

theorem D_7_5 : ∀ p ∈ T_7_5, Dead 16 G 7 5 p.2 := (dcons d_7_5_0 dnil)

noncomputable def a_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_6_5), (1, T_6_6), (2, T_6_6), (3, [])]

noncomputable def b_7_6 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_6_6), (3, [])]

theorem u_7_6 (t : BinaryTree ℕ) (h1 : chunk 16 6 96 3 1 PR6 [0, 1] SN6 PX PY a_7_6 t = true)
    (h2 : chunk 16 6 96 3 0 PN6 [2] SN6 PX PY b_7_6 t = true) : Dead 16 G 7 6 t :=
  dead_of (n := 4) (k := 6) (PN := PN6) (S' := 96) (Ln := b_7_6) h1 (.inr h2) rfl rfl hSN6 hPX hPY hcov hPR6 hPN6 (by decide) (by decide) (qcons D_6_5 (qcons D_6_6 (qcons D_6_6 (qcons dnil qnil)))) (qcons D_6_6 (qcons dnil qnil))

noncomputable def t_7_6_0 : BinaryTree ℕ := (n 0x20A3CB63D0 (b 4 0x1046086A00338019000C70400A200005A1000030B000001C800000C60C00000820000000408080000002A00000000130828F2D8E9) (n 0x20A3CB63F0 (b 2 0x40782414796C7ACA) (b 1 0x414796C7E6A)))

theorem d_7_6_0 : Dead 16 G 7 6 t_7_6_0 := u_7_6 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_7_6 : List (ℕ × BinaryTree ℕ) := [(0xF00F00F0011118888FFF0, t_7_6_0)]

theorem D_7_6 : ∀ p ∈ T_7_6, Dead 16 G 7 6 p.2 := (dcons d_7_6_0 dnil)

noncomputable def a_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(0, T_7_4), (1, T_7_5), (2, T_7_5), (3, T_7_6)]

noncomputable def b_8_5 : List (ℕ × List (ℕ × BinaryTree ℕ)) := [(1, T_7_5), (3, T_7_6)]

theorem u_8_5 (t : BinaryTree ℕ) (h1 : chunk 16 5 80 5 1 PR5 [0, 1] SN5 PX PY a_8_5 t = true)
    (h2 : chunk 16 5 80 5 0 PN5 [2] SN5 PX PY b_8_5 t = true) : Dead 16 G 8 5 t :=
  dead_of (n := 3) (k := 7) (PN := PN5) (S' := 80) (Ln := b_8_5) h1 (.inr h2) rfl rfl hSN5 hPX hPY hcov hPR5 hPN5 (by decide) (by decide) (qcons D_7_4 (qcons D_7_5 (qcons D_7_5 (qcons D_7_6 qnil)))) (qcons D_7_5 (qcons D_7_6 qnil))

noncomputable def t_8_5_0 : BinaryTree ℕ := (b 1 0x828F2D8E8)

theorem d_8_5_0 : Dead 16 G 8 5 t_8_5_0 := u_8_5 _ (by decide +kernel) (by decide +kernel)

noncomputable def T_8_5 : List (ℕ × BinaryTree ℕ) := [(0xF00F00F0011118888, t_8_5_0)]

theorem D_8_5 : ∀ p ∈ T_8_5, Dead 16 G 8 5 p.2 := (dcons d_8_5_0 dnil)

def L : List ℕ := [34952, 4369, 3840, 240, 15]

def W : List (ℕ × ℕ) := [(1, 0), (1, 13), (5, 7), (5, 13), (9, 13)]

noncomputable def TT : List (List (ℕ × BinaryTree ℕ)) := [[], [], [], [], [], T_8_5]

theorem hTT : ∀ l, ∀ p ∈ TT.getD l [], Dead 16 G 8 l p.2 := t0 (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons dnil (tcons D_8_5 tnil))))))

theorem hL : L.Nodup ∧ ∀ w ∈ L, w < 2 ^ 16 := by decide +kernel

theorem hW : ∀ p ∈ W, p.1 < 16 ∧ p.2 < 16 ∧ G.testBit p.2 = !G.testBit p.1 := by decide +kernel

theorem hr : ∀ S ∈ L.sublists, rok 16 W TT S = true := by decide +kernel

end c2

def BX1 : List ℕ := [0, 15, 240, 0, 3840, 546, 0, 273, 1092, 2184]

theorem hBX1 : ∀ w ∈ BX1, w < 2 ^ 12 := by decide +kernel

theorem hb1 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX1.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev1 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX1.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb1 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m1 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([0, 3, 6] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev1 hr) hBX1 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX2 : List ℕ := [0, 15, 240, 0, 3840, 546, 273, 0, 1092, 2184]

theorem hBX2 : ∀ w ∈ BX2, w < 2 ^ 12 := by decide +kernel

theorem hb2 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX2.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev2 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX2.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb2 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m2 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([0, 3, 7] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev2 hr) hBX2 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX3 : List ℕ := [273, 546, 1092, 2184, 0, 15, 0, 0, 240, 3840]

theorem hBX3 : ∀ w ∈ BX3, w < 2 ^ 12 := by decide +kernel

theorem hb3 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX3.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev3 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX3.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb3 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m3 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([4, 6, 7] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev3 hr) hBX3 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX4 : List ℕ := [273, 546, 1092, 2184, 0, 15, 0, 240, 0, 3840]

theorem hBX4 : ∀ w ∈ BX4, w < 2 ^ 12 := by decide +kernel

theorem hb4 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX4.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev4 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX4.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb4 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m4 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([4, 6, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev4 hr) hBX4 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX5 : List ℕ := [273, 546, 1092, 2184, 0, 15, 240, 0, 0, 3840]

theorem hBX5 : ∀ w ∈ BX5, w < 2 ^ 12 := by decide +kernel

theorem hb5 : ∀ p : Fin 12, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX5.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c0.G).testBit p.val := by decide +kernel

theorem hev5 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 12, C.eval (BX5.map fun w => w.testBit p) = (c0.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb5 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m5 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([4, 7, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev5 hr) hBX5 c0.hG (K := 7) (by decide) (by decide) (by decide +kernel) c0.hL (by decide +kernel) c0.hW c0.hTT c0.hr

def BX6 : List ℕ := [8738, 4369, 34952, 0, 17476, 3840, 15, 240, 0, 61440]

theorem hBX6 : ∀ w ∈ BX6, w < 2 ^ 16 := by decide +kernel

theorem hb6 : ∀ p : Fin 16, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX6.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c1.G).testBit p.val := by decide +kernel

theorem hev6 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 16, C.eval (BX6.map fun w => w.testBit p) = (c1.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb6 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m6 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([3, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([6, 7] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev6 hr) hBX6 c1.hG (K := 8) (by decide) (by decide) (by decide +kernel) c1.hL (by decide +kernel) c1.hW c1.hTT c1.hr

def BX7 : List ℕ := [15, 0, 3840, 61440, 240, 4369, 8738, 17476, 0, 34952]

theorem hBX7 : ∀ w ∈ BX7, w < 2 ^ 16 := by decide +kernel

theorem hb7 : ∀ p : Fin 16, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX7.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (c2.G).testBit p.val := by decide +kernel

theorem hev7 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 16, C.eval (BX7.map fun w => w.testBit p) = (c2.G).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb7 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem m7 {C : Circuit} (hg : ∀ g ∈ C.gates, okg g) (hs : C.gates.length ≤ 10) (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) :
    (∀ i ∈ ([1, 8] : List ℕ), Us C.output C.gates 10 i) → (∀ i ∈ ([3, 6, 7] : List ℕ), ¬ Us C.output C.gates 10 i) → False :=
  member hg hs (hev7 hr) hBX7 c2.hG (K := 8) (by decide) (by decide) (by decide +kernel) c2.hL (by decide +kernel) c2.hW c2.hTT c2.hr

def BX0 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

theorem hBX0 : ∀ w ∈ BX0, w < 2 ^ 25 := by decide +kernel

theorem hb0 : ∀ p : Fin 25, ∃ u : Fin 5, ∃ v : Fin 5, PEqualNP.Represents.oneEach u v = BX0.map (fun w => w.testBit p.val) ∧
    (7387710 : ℕ).testBit (5 * u.val + v.val) = (7387710 : ℕ).testBit p.val := by decide +kernel

theorem hev0 {C : Circuit} (hr : PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) : ∀ p < 25, C.eval (BX0.map fun w => w.testBit p) = (7387710 : ℕ).testBit p := by
  intro p hp
  obtain ⟨u, v, e1, e2⟩ := hb0 ⟨p, hp⟩
  rw [← e1]
  exact (hr u v).trans e2

theorem hG0 : (7387710 : ℕ) < 2 ^ 25 ∧ ¬ ((7387710 : ℕ) = 0 ∨ (7387710 : ℕ) = 2 ^ 25 - 1) := by decide +kernel

def MB : List (List ℕ × List ℕ) := [([], [0, 3, 6]), ([], [0, 3, 7]), ([], [4, 6, 7]), ([], [4, 6, 8]), ([], [4, 7, 8]), ([6, 7], [3, 8]), ([3, 6, 7], [1, 8])]

def DP : List (ℕ × ℕ × List ℕ) := [(21, 16, [3, 4]), (21, 23, [6, 8]), (3, 23, [0, 4]), (22, 23, [7, 8]), (9, 19, [1, 3])]

theorem hDP : ∀ q ∈ DP, q.1 < 25 ∧ q.2.1 < 25 ∧ (7387710 : ℕ).testBit q.2.1 = !(7387710 : ℕ).testBit q.1 ∧ (∀ i ∈ q.2.2, i < 10) ∧
    ∀ i < 10, i ∈ q.2.2 ∨ (BX0.getD i 0).testBit q.1 = (BX0.getD i 0).testBit q.2.1 := by decide +kernel

theorem hMB : ∀ m ∈ MB, (∀ i ∈ m.2, i < 10) ∧ ∀ i ∈ m.1, i < 10 := by decide +kernel

theorem hcover : allb 10 0 (cov MB DP) = true := by decide +kernel

end PEqualNP.Outside.L_meta_19497

open PEqualNP.Outside.L_meta_19497 PEqualNP.Represents in
theorem PEqualNP.Outside.L_meta_19497 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) C) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, okg g := fun g hg => ⟨(show _ ∨ _ ∨ _ from (hm g hg).1), (hm g hg).2⟩
  have hM : ∀ m ∈ MB, (∀ i ∈ m.2, Us C.output C.gates 10 i) → (∀ i ∈ m.1, ¬ Us C.output C.gates 10 i) → False :=
    (mcons (m1 hg hs hr) (mcons (m2 hg hs hr) (mcons (m3 hg hs hr) (mcons (m4 hg hs hr) (mcons (m5 hg hs hr) (mcons (m6 hg hs hr) (mcons (m7 hg hs hr) mnil)))))))
  exact cover hg (hev0 hr) hBX0 hG0 rfl hDP hMB hcover hM
