import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

-- RunD engine adapted from V_meta_126460__k10 and V_meta_126403__k10 by foudress, Apache-2.0.
namespace PEqualNP.Outside.V_meta_126736__k10_aux

theorem engine_credit_foudress_V_meta_126460_k10_Apache2 : True := trivial


open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩


def rootCheck (dm T : Nat) (pairs : List (Nat × Nat)) (pool : List Nat)
    (S : Nat → Nat → List Nat) (htAt idxH : Nat → Nat → Nat)
    (count : Nat → Nat) (ori : List Nat → List Nat)
    (cutHitH : Nat → Nat → List Nat → Bool) (seed s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || scr dm T s pool ws ||
    (let zs := ori ws
     let h := hk seed zs
     cutHitH s h zs || foundH S count htAt idxH s h zs)

theorem lower_dag {dm T k : Nat} {roots : List Nat}
    {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH}
    (hd : dm &&& mask256 = dm)
    (hnc : isConstB dm T = false)
    (hnodup : (roots.map (· &&& dm)).Nodup)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd)
    (hm : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (ho : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hdag : ∀ s ≤ k - 1, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hroot : ∀ s < k, ((roots.map (· &&& dm)).sublists.all
      (rootCheck dm (T &&& dm) pairs pool S htAt idxH N ori cutHitH seed s)) = true) :
    Lower dm roots T k := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst dm T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd hnc' hr ha
  let full := roots.map (· &&& dm)
  let zs := full.filter (fun x => decide (x ∈ ws))
  have hzsub : zs.Sublist full := List.filter_sublist
  have hp : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnodup)).2 ?_
    intro x
    simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have h := Run.perm hp hrun
  have hc := List.all_eq_true.1 (hroot s (by omega)) _ (List.mem_sublists.2 hzsub)
  have hl := run_len h
  simp only [rootCheck, show ¬ (s + 1 < zs.length) by omega, decide_false, Bool.false_or,
    coversP_ok hd pairs hpairs h, Bool.not_true, scr_no pool h, Bool.or_eq_true] at hc
  rcases hc with hcut' | hfound
  · exact hcut hcut' (ho h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd hr1 hr2 hm hSD hpairs ho hcut hdag s (by omega) _ hfound.1.1 (Run.perm hfound.2 (ho h))

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def stateWires {α : Type} (read : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, ids => read (fld ids width 0) :: stateWires read width n (ids >>> width)

theorem stateWires_map {α β : Type} (f : α → β) (g : Nat → α)
    (h : Nat → β) (heq : ∀ i, h i = f (g i)) (width n ids : Nat) :
    stateWires h width n ids = (stateWires g width n ids).map f := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWires, heq, List.map_cons, ih]

def dom_40 : Nat := 0x40404040
def goal_40 : Nat := 0x404000
def roots_40 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_40
def pairsG : List (Nat × Nat) := [(6, 22), (6, 14), (30, 22), (30, 14)]
def r1sG : List Nat := [0x6, 0x6, 0x1e, 0x1e]
def r2sG : List Nat := [0x16, 0xe, 0x16, 0xe]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e0e0e0e, 0x1e1e1e161616]
def goalM : Nat := goal_40 &&& dom_40
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x74813a3d4c5cdb703d9f673f
  | 3, 0 => 0x7664e91a4c5cdb703d9f673f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0x39338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000100010000020002000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_40 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_40 == dom_40) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_40 goalM u ys) : RunD dom_40 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_40.map (· &&& dom_40)).sublists.all
  (rootCheck dom_40 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_40 roots_40 goal_40 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_40

theorem low_40 : Lower dom_40 roots_40 goal_40 4 := S_40.noCircuit

def dom_41 : Nat := 0x4040404040404040
def goal_41 : Nat := 0x40404000404000
def roots_41 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_41 : Lower dom_41 roots_41 goal_41 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404000000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_40

def dom_44 : Nat := 0x4444444444444444
def goal_44 : Nat := 0x444444400404400
def roots_44 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_44 : Lower dom_44 roots_44 goal_44 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 18, 22)] (by decide +kernel) (by decide +kernel) low_41

def dom_57 : Nat := 0x4400440044004400
def goal_57 : Nat := 0x400440000004400
def roots_57 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_57
def pairsG : List (Nat × Nat) := [(26, 58), (26, 10), (62, 58), (30, 14), (62, 46), (26, 14), (30, 58), (26, 42), (30, 46), (30, 10), (62, 14), (62, 42), (26, 46), (30, 42), (62, 10)]
def r1sG : List Nat := [0x1a, 0x1a, 0x3e, 0x1e, 0x3e, 0x1a, 0x1e, 0x1a, 0x1e, 0x1e, 0x3e, 0x3e, 0x1a, 0x1e, 0x3e]
def r2sG : List Nat := [0x3a, 0xa, 0x3a, 0xe, 0x2e, 0xe, 0x3a, 0x2a, 0x2e, 0xa, 0xe, 0x2a, 0x2e, 0x2a, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x1a1a1a0a0a0a, 0x1e1e1e0a0a0a, 0x3e3e3e0a0a0a]
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0d76fed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x110011000000000022000000220000004000400040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x13053fffef5c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7540229538
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_57.map (· &&& dom_57)).sublists.all
  (rootCheck dom_57 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_57 roots_57 goal_57 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 4 := S_57.noCircuit

def dom_66 : Nat := 0x4444000044440000
def goal_66 : Nat := 0x444000000400000
def roots_66 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_66
def pairsG : List (Nat × Nat) := [(18, 50), (18, 22), (26, 58), (30, 22), (62, 58), (62, 54), (18, 54), (18, 58), (26, 50), (30, 58), (30, 54), (26, 22), (62, 22), (62, 50), (26, 54), (30, 50)]
def r1sG : List Nat := [0x12, 0x12, 0x1a, 0x1e, 0x3e, 0x3e, 0x12, 0x12, 0x1a, 0x1e, 0x1e, 0x1a, 0x3e, 0x3e, 0x1a, 0x1e]
def r2sG : List Nat := [0x32, 0x16, 0x3a, 0x16, 0x3a, 0x36, 0x36, 0x3a, 0x32, 0x3a, 0x36, 0x16, 0x16, 0x32, 0x36, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e161616, 0x3e3e3e161616, 0x3e3e3e323232]
def goalM : Nat := goal_66 &&& dom_66
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x722bcb7b06d9bae4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000000110000001100000020200000202000000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ff3cb63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7f502945c6aa395
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_66 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_66 goalM u ys) : RunD dom_66 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_66 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_66.map (· &&& dom_66)).sublists.all
  (rootCheck dom_66 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_66 roots_66 goal_66 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_66

theorem low_66 : Lower dom_66 roots_66 goal_66 4 := S_66.noCircuit

def dom_69 : Nat := 0x44444444
def goal_69 : Nat := 0x404400
def roots_69 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_69 : Lower dom_69 roots_69 goal_69 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40404040, 18, 22)] (by decide +kernel) (by decide +kernel) low_40

def dom_324 : Nat := 0xc000c000c000c00
def goal_324 : Nat := 0x400040000000400
def roots_324 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_324
def pairsG : List (Nat × Nat) := [(26, 58), (26, 10), (11, 10), (43, 42), (59, 58), (11, 42), (26, 42), (27, 58), (43, 58), (43, 10), (27, 10), (59, 42), (11, 58), (27, 42), (59, 10)]
def r1sG : List Nat := [0x1a, 0x1a, 0xb, 0x2b, 0x3b, 0xb, 0x1a, 0x1b, 0x2b, 0x2b, 0x1b, 0x3b, 0xb, 0x1b, 0x3b]
def r2sG : List Nat := [0x3a, 0xa, 0xa, 0x2a, 0x3a, 0x2a, 0x2a, 0x3a, 0x3a, 0xa, 0xa, 0x2a, 0x3a, 0x2a, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x1a1a1a0a0a0a, 0x1b1b1b0a0a0a]
def goalM : Nat := goal_324 &&& dom_324
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3d01fb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c0000000000c0000000c000000800080008000800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12c63669ffbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7e48c88000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_324 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_324 goalM u ys) : RunD dom_324 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_324 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_324.map (· &&& dom_324)).sublists.all
  (rootCheck dom_324 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_324 roots_324 goal_324 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_324

theorem low_324 : Lower dom_324 roots_324 goal_324 4 := S_324.noCircuit

def dom_330 : Nat := 0xc0c
def goal_330 : Nat := 0x408
def roots_330 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00]
namespace S_330
def pairsG : List (Nat × Nat) := [(2, 10), (2, 3), (11, 10), (11, 3)]
def r1sG : List Nat := [0x2, 0x2, 0xb, 0xb]
def r2sG : List Nat := [0xa, 0x3, 0xa, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xb0b0b030303, 0xb0b0b0a0a0a]
def goalM : Nat := goal_330 &&& dom_330
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5b76e9bb4cb7dc8142fb18c9
  | 3, 0 => 0x4cb7dc8142fb18c9322cd32e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0080840400c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 12 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_330 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_330 == dom_330) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_330 goalM u ys) : RunD dom_330 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_330 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_330.map (· &&& dom_330)).sublists.all
  (rootCheck dom_330 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_330 roots_330 goal_330 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_330

theorem low_330 : Lower dom_330 roots_330 goal_330 4 := S_330.noCircuit

def dom_331 : Nat := 0xc0c00000c0c
def goal_331 : Nat := 0x40c00000408
def roots_331 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_331 : Lower dom_331 roots_331 goal_331 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_330

def dom_334 : Nat := 0xc0c0c0c0c0c0c0c
def goal_334 : Nat := 0x40c040c00080408
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_334 : Lower dom_334 roots_334 goal_334 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0000, 10, 26)] (by decide +kernel) (by decide +kernel) low_331

def dom_342 : Nat := 0xc0c00000c0c0000
def goal_342 : Nat := 0x40c000000080000
def roots_342 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_342
def pairsG : List (Nat × Nat) := [(18, 50), (18, 19), (26, 58), (27, 19), (59, 51), (59, 58), (18, 51), (18, 58), (26, 50), (26, 19), (27, 51), (27, 58), (59, 50), (59, 19), (26, 51), (27, 50)]
def r1sG : List Nat := [0x12, 0x12, 0x1a, 0x1b, 0x3b, 0x3b, 0x12, 0x12, 0x1a, 0x1a, 0x1b, 0x1b, 0x3b, 0x3b, 0x1a, 0x1b]
def r2sG : List Nat := [0x32, 0x13, 0x3a, 0x13, 0x33, 0x3a, 0x33, 0x3a, 0x32, 0x13, 0x33, 0x3a, 0x32, 0x13, 0x33, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b131313, 0x3b3b3b131313, 0x3b3b3b323232]
def goalM : Nat := goal_342 &&& dom_342
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc5741ee67d436ea5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c0000000c000000808000008080000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ff3cbc3843c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddf508a4665a99a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_342 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_342 goalM u ys) : RunD dom_342 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_342 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_342.map (· &&& dom_342)).sublists.all
  (rootCheck dom_342 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_342 roots_342 goal_342 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_342

theorem low_342 : Lower dom_342 roots_342 goal_342 4 := S_342.noCircuit

def dom_345 : Nat := 0xc0c0c0c
def goal_345 : Nat := 0x80408
def roots_345 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_345 : Lower dom_345 roots_345 goal_345 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0000, 10, 26)] (by decide +kernel) (by decide +kernel) low_330

def dom_348 : Nat := 0xc0c0c0c0c0c0c0c
def goal_348 : Nat := 0x40c040c00080408
def roots_348 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_348
def pairsG : List (Nat × Nat) := [(2, 10), (18, 50), (18, 19), (2, 3), (2, 34), (26, 58), (26, 10), (11, 10), (43, 42), (27, 19), (59, 51), (59, 58), (11, 3), (43, 35), (2, 19), (2, 50), (2, 42), (18, 51), (18, 58), (2, 35), (26, 50), (11, 42), (18, 10), (26, 19), (27, 51), (11, 19), (43, 51), (26, 42), (18, 3), (11, 35), (27, 58), (18, 34), (43, 58), (59, 50), (43, 10), (59, 19), (27, 10), (59, 42), (43, 3), (43, 34), (27, 3), (59, 35), (2, 51), (2, 58), (11, 51), (18, 42), (26, 51), (11, 58), (18, 35), (43, 19), (43, 50), (27, 42), (27, 50), (26, 3), (27, 35), (26, 34), (11, 34), (59, 10), (59, 3), (59, 34), (11, 50), (26, 35), (27, 34)]
def r1sG : List Nat := [0x2, 0x12, 0x12, 0x2, 0x2, 0x1a, 0x1a, 0xb, 0x2b, 0x1b, 0x3b, 0x3b, 0xb, 0x2b, 0x2, 0x2, 0x2, 0x12, 0x12, 0x2, 0x1a, 0xb, 0x12, 0x1a, 0x1b, 0xb, 0x2b, 0x1a, 0x12, 0xb, 0x1b, 0x12, 0x2b, 0x3b, 0x2b, 0x3b, 0x1b, 0x3b, 0x2b, 0x2b, 0x1b, 0x3b, 0x2, 0x2, 0xb, 0x12, 0x1a, 0xb, 0x12, 0x2b, 0x2b, 0x1b, 0x1b, 0x1a, 0x1b, 0x1a, 0xb, 0x3b, 0x3b, 0x3b, 0xb, 0x1a, 0x1b]
def r2sG : List Nat := [0xa, 0x32, 0x13, 0x3, 0x22, 0x3a, 0xa, 0xa, 0x2a, 0x13, 0x33, 0x3a, 0x3, 0x23, 0x13, 0x32, 0x2a, 0x33, 0x3a, 0x23, 0x32, 0x2a, 0xa, 0x13, 0x33, 0x13, 0x33, 0x2a, 0x3, 0x23, 0x3a, 0x22, 0x3a, 0x32, 0xa, 0x13, 0xa, 0x2a, 0x3, 0x22, 0x3, 0x23, 0x33, 0x3a, 0x33, 0x2a, 0x33, 0x3a, 0x23, 0x13, 0x32, 0x2a, 0x32, 0x3, 0x23, 0x22, 0x22, 0xa, 0x3, 0x22, 0x32, 0x23, 0x22]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xb0b0b030303, 0x1b1b1b030303, 0x2b2b2b030303]
def goalM : Nat := goal_348 &&& dom_348
def NN : Nat → Nat
  | 3 => 3
  | 4 => 54
  | 5 => 44
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe67f5b326d39d5882e7c9dda
  | 4, 0 => 0xffa75f2eff14d5a9f59680e0f203bebbeb03a75aea711dd5e9192453e61125e6e41ec675e31a6a06dfd1e2ffd3bf9045d19f084bca6f5696c9d631a9c58c5d95c5337344bdf90e75bcc88165b5cb9ec2b22b2abab198a135aeb4890eae74eaf3a3c8655d9d7c5a0c9cf989389cc84dfc9bb118849873da7a9868917d97db91808616c06c826ce0277e15c4ca7d855b52796180cb6f22e64a68d6daf96822cee96336126d5e791ae550062c894d502f074acb0aa136c1f42c361c09d034fe281c2b8817f729d39bd223eb8a490da6f27a0798af04025d5cb0
  | 5, 0 => 0xffa75f2efdfa6221fb44649ffab1db1af4c06312ee3b92f9eb03a75ae4b629c4e1ae2b57e0646c84d45219cace272de9cb01e01bbd9b6c79b99613e6b9837615b870ddf1b65e2847ad090b41a2d1e885990663ff98fb1b029865536d973564b28dc61897869e04d681b3c5dd8083d72279b2ca3b678632ba677ae9bd6689c3065d7bf1045430805251f885c35108065a5098b60e4de2b88c4d502f0746681012465cc71537547db118aaaff41653aa6a
  | 6, 0 => 0xfb44649f4de2b88c1c628747193d3979
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1e48b389228dd30b3
  | 4, 0 => 0x75238a489b48e45d2381485748b474b20647572c648922c5474f2c646d22c2475640e448b245485748e47522c447522c3475a48b48922c84
  | 4, 1 => 0x75448b448e24849a248b47522ca475240e489b48b448b202474b18545cb18245d22c1496248b448f2c2489758d46d22c9475244b49a248e4
  | 4, 2 => 0x8923cb489748d448b142448b24845cb246495d2c6475240b4897386448f2c947522c048dd48b489748747dd48b475b386475848b47582c64
  | 4, 3 => 0x89748b48972c6475548e499d48b475b48b475b2c64
  | 5, 0 => 0x75758e355d59238555d648e096475748b57574d22d6275748b581d5d2395d5d648b501d48b210075748b401d5cb191d48e2c555d238b09407523cb401d5ce191d5d234b5
  | 5, 1 => 0x225d2391d71748b575748e1d5d6d648e575748b194075b48e489748e2d6575648e501d48b15005d22c2475b48e2d5d6d748b55d238b256075748b595d48e2d6575748b5
  | 5, 2 => 0x225d22d1d48e2c8575748e2d5d5ce2c657595d22d5d5d22c7501d6d22d1d48f38b575748e35405d22c940257522d225d648e5
  | 6, 0 => 0x75748e2d4075748b4757592394075748e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c00000080808080808080880008000800080040c000c040c000c40404040404040440404040404000040404040000000040400000404000040004000400040000c000c000c000c0000c0c00000c0c0000c0000000c0000004040000040400000000c0c0c0c000000004040404000000000000c0c
  | 1 => 0xc0c0c0c04040000c0c0c0c00000c00c0c0c0c00000000c0c0c000c0c0c00c0c08080c0c0808c0c08000c0c0800c0c04040c0c0404c0c000c0c0c000cc0c00000c0c0000c080c080c080c08c080c080c080000c0808080c080808c040c040c040c04c000c000c000c00c000c000c000000c0008000c000800
  | 2 => 0xc0c0c0c0c0c0808c0c0c0c0c0c0000c0c0c0c0c000c00c0c0c0c0c000000c0c0c0c08080808c0c0c0c08000800c0c0c0c04040404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xddf0867493201cc17d7a4ffd9c80fe02faf49ffb3901fc020a16c0098dfc07f4142d80131bf80fe828580026358019800000000000000020a1600098d6006641408000112000c00004b002413f007c8834e629314f8cc910690c5262031800000180000138033c7e7f443efff4bfd050b6004c6fe03f91009c002229d099
  | 1 => 0x5d4ec5df39ac5acc7c1a4bbc9880f6007030177820016807ffff3fffff63fe6ffffe7ffffec7fcdffffcfffffd8ff9b77cb79d6cefe73feef96f3ad9dfce7fddf2c675b3ac1ccdfffb4ffdbec0ff8377f21ffa6c817b07ffed3ff6fb03fe0fffffffffffffffffffb4ffdbec0ff8377f21ffa6c817b07ffed3ff6fb03fe0
  | 2 => 0x1ffffcfffffd8ff9b77fb1ffeeeb17b37ffed3ff6fb03fe0ddfc87fe9b205ec17d7a4ffd9c80fe02faf49ffb3901fc02ea76eef9cdfed7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1100280081040918d5d20de29d8300000000000000007df7dfcbf79efe3eb739516f90eb13e76672a28f20d624cacce5451e41ac49910148803401488220411506a90ca13c3f7dd5f2ade6bd87b7f491fa5c3498ec82082034086101c19710416910c203a2188805704b014b34100000a0020006086200154104010c9
  | 1 => 0xf3bbfd47da7f5a65ef77fadfb5feb7cfceeff51f69fd699121efc3f4ff7cfe768efbe96ef3dfc5c405b702d1e5b389adcf7e5fe7fbe7fbfdf7dfcbf79efe3e202db8168f2d9c4c99affdf5ffbdffb5025ff14b7d7b7922463df49778e7e2cb739516f90eb13e60822a0d5219427840045410a41284900000880140040820
  | 2 => 0x1f7ffffaffefffcfbcefff55f7dff79b7bddfeb7ed7fadf3f3bbfd47da7f5a65f7ffffaffefffcfbceeff51f69fd6997bddfeb7ed7fadf3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840800a10100244100091020024404006104001840800610100084100021020008404000004000000c0000020000004000000
  | 1 => 0x34482040234408048104012040800e102003440800a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 39 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 39 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 39 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 39
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 6 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 6 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 62
  | 5 => 44
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5f2f11e0
  | 4, 0 => 0xf6e298e4f2bb8387e0646c84d9e18caed9a0588ad922a3dbd9017367d45219cad2f32ff1ce304fe8cdb7dd9dcb01e01bbf070d04be160474bd5e3fa8b7e4370eb65e2847b473a540aff86b1fad790257abbeed71ab2c63eca86dbcfb9fac9ab79f1a11329c3351b09a45205b998587bc995bc50e990663ff98fb1b029530b2967cf322227a0f09fb73c83de8670b997166d3cdc26460e4ec64559bef63ce5b6763c3126a58e1f8e05098b60e4de2b88c48dfdc3f37547db1322e4eaf2da8dcce22e216a622431eda1f6a7c401bf336fb1b60ad761a6c0a32193d397918aaaff416a4af4b16258b8e103abc7c04ab092402aefe9e01768abd
  | 5, 0 => 0xfcca7366fb965c02fa0b462ced843c26e3863b09df4d0051cecb9a1bc824f453c565c719c01ae3ffbd9a4a59b8debd13b499c325aee0bbf6abbeed719fac9ab79a261b0888f5ed6688f4cb4683cb5ede7ff444126805567764e008a96460e4ec64559bef628fe59f4bde580f453821573771cd1234ed8da831e443f330d9d58628d671f11f8b013f1c6287471bf336fb1bcffdc2193d39791111c6011092a2440f0f2aca05d44c6c02aefe9e00480e95
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x16
  | 4, 0 => 0x20539ca519c635c4a16858b71c8a2d545094e53d0010b8ef92145299a521ce5385071256b2126d
  | 5, 0 => 0x280e7290a120ce42848408480080212042501c80010010082100024
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_324 roots_324 4 s ws hint
  | 1 => checkCutEntry dom_331 roots_331 5 s ws hint
  | 2 => checkCutEntry dom_334 roots_334 6 s ws hint
  | 3 => checkCutEntry dom_342 roots_342 4 s ws hint
  | 4 => checkCutEntry dom_345 roots_345 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_348 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_324 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_331 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_342 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_348 goalM u ys) : RunD dom_348 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_348 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 54 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 54 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_348.map (· &&& dom_348)).sublists.all
  (rootCheck dom_348 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_348 roots_348 goal_348 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_348

theorem low_348 : Lower dom_348 roots_348 goal_348 7 := S_348.noCircuit

def dom_349 : Nat := 0xcccccccccccccccc
def goal_349 : Nat := 0x4cc44cc00c84488
def roots_349 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_349 : Lower dom_349 roots_349 goal_349 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 18, 22)] (by decide +kernel) (by decide +kernel) low_348

def dom_351 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_351 : Nat := 0xc040c000c04080
def roots_351 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_351 : Lower dom_351 roots_351 goal_351 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 6, 7)] (by decide +kernel) (by decide +kernel) low_41

def dom_377 : Nat := 0xc0c0c0c0
def goal_377 : Nat := 0xc04080
def roots_377 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_377 : Lower dom_377 roots_377 goal_377 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080, 6, 7)] (by decide +kernel) (by decide +kernel) low_40

def dom_389 : Nat := 0xcc00cc00cc00cc00
def goal_389 : Nat := 0x400440000004400
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_389 : Lower dom_389 roots_389 goal_389 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 10, 11)] (by decide +kernel) (by decide +kernel) low_57

def dom_405 : Nat := 0xcccc
def goal_405 : Nat := 0x4488
def roots_405 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_405
def pairsG : List (Nat × Nat) := [(2, 10), (6, 7), (2, 3), (6, 14), (15, 7), (11, 10), (15, 14), (11, 3), (2, 14), (2, 7), (6, 3), (11, 14), (6, 10), (11, 7), (15, 3), (15, 10)]
def r1sG : List Nat := [0x2, 0x6, 0x2, 0x6, 0xf, 0xb, 0xf, 0xb, 0x2, 0x2, 0x6, 0xb, 0x6, 0xb, 0xf, 0xf]
def r2sG : List Nat := [0xa, 0x7, 0x3, 0xe, 0x7, 0xa, 0xe, 0x3, 0xe, 0x7, 0x3, 0xe, 0xa, 0x7, 0x3, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b030303, 0xf0f0f030303, 0xf0f0f070707]
def goalM : Nat := goal_405 &&& dom_405
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x987a322d
  | 3, 0 => 0xb3461ea81bfdc4d0
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc008888444400cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9969669699696696
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xac1af89
  | 3, 0 => 0x25ad47810ac1af89
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_330 roots_330 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_405 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_330 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_405 == dom_405) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_405 goalM u ys) : RunD dom_405 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_405 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_405.map (· &&& dom_405)).sublists.all
  (rootCheck dom_405 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_405 roots_405 goal_405 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_405

theorem low_405 : Lower dom_405 roots_405 goal_405 4 := S_405.noCircuit

def dom_406 : Nat := 0xcccc0000cccc
def goal_406 : Nat := 0x44cc00004488
def roots_406 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_406 : Lower dom_406 roots_406 goal_406 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_405

def dom_410 : Nat := 0xcccc0000cccc0000
def goal_410 : Nat := 0x4cc000000c80000
def roots_410 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_410 : Lower dom_410 roots_410 goal_410 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 18, 19)] (by decide +kernel) (by decide +kernel) low_66

def dom_416 : Nat := 0xcccccccc
def goal_416 : Nat := 0xc84488
def roots_416 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_416 : Lower dom_416 roots_416 goal_416 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_69

def dom_417 : Nat := 0xcccccccc
def goal_417 : Nat := 0xc84488
def roots_417 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_417
def pairsG : List (Nat × Nat) := [(2, 10), (18, 19), (6, 7), (6, 22), (2, 3), (6, 14), (18, 22), (26, 10), (30, 22), (15, 7), (11, 10), (27, 19), (30, 14), (15, 14), (31, 23), (11, 3), (2, 19), (2, 14), (18, 23), (6, 23), (2, 7), (2, 22), (6, 3), (18, 10), (26, 19), (26, 14), (11, 14), (27, 23), (11, 19), (6, 10), (18, 3), (30, 23), (26, 22), (15, 23), (11, 7), (31, 22), (31, 7), (15, 3), (27, 10), (30, 10), (31, 14), (15, 10), (27, 3), (31, 19), (2, 23), (18, 14), (26, 23), (11, 23), (6, 19), (18, 7), (30, 7), (15, 22), (27, 14), (26, 3), (30, 19), (27, 22), (27, 7), (15, 19), (31, 3), (31, 10), (26, 7), (11, 22), (30, 3)]
def r1sG : List Nat := [0x2, 0x12, 0x6, 0x6, 0x2, 0x6, 0x12, 0x1a, 0x1e, 0xf, 0xb, 0x1b, 0x1e, 0xf, 0x1f, 0xb, 0x2, 0x2, 0x12, 0x6, 0x2, 0x2, 0x6, 0x12, 0x1a, 0x1a, 0xb, 0x1b, 0xb, 0x6, 0x12, 0x1e, 0x1a, 0xf, 0xb, 0x1f, 0x1f, 0xf, 0x1b, 0x1e, 0x1f, 0xf, 0x1b, 0x1f, 0x2, 0x12, 0x1a, 0xb, 0x6, 0x12, 0x1e, 0xf, 0x1b, 0x1a, 0x1e, 0x1b, 0x1b, 0xf, 0x1f, 0x1f, 0x1a, 0xb, 0x1e]
def r2sG : List Nat := [0xa, 0x13, 0x7, 0x16, 0x3, 0xe, 0x16, 0xa, 0x16, 0x7, 0xa, 0x13, 0xe, 0xe, 0x17, 0x3, 0x13, 0xe, 0x17, 0x17, 0x7, 0x16, 0x3, 0xa, 0x13, 0xe, 0xe, 0x17, 0x13, 0xa, 0x3, 0x17, 0x16, 0x17, 0x7, 0x16, 0x7, 0x3, 0xa, 0xa, 0xe, 0xa, 0x3, 0x13, 0x17, 0xe, 0x17, 0x17, 0x13, 0x7, 0x7, 0x16, 0xe, 0x3, 0x13, 0x16, 0x7, 0x13, 0x3, 0xa, 0x7, 0x16, 0x3]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xb0b0b030303, 0xf0f0f030303, 0x1b1b1b030303]
def goalM : Nat := goal_417 &&& dom_417
def NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 13
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe8381c6843816ed
  | 4, 0 => 0xf8e885e1f06599fad24bb4bdb170642a89b31c47766ba55c6da54a9d5891abe94a1d245c0f18658e
  | 5, 0 => 0xf9a9f36ce3c1466ad54cbeddc2521106b699f34998800e0c7b95347b7aa8e24d5d7b4f3e3c9ffeab3551540217c3d8a917376ec5
  | 6, 0 => 0x41c98dca23afa88d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x16511bd433
  | 4, 0 => 0x73145441440441840471482402d45351480471441471ca24734a246a8a04
  | 5, 0 => 0x10729065039472a01cd5151ca4a0aa0720a24039061201482811ca4140a0520c040394522394828960e520aae520c25
  | 6, 0 => 0x729054729064
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc8888cccc0000ccc0ccc0ccc0cc00ccc00000cc00cc00cc000000c0c0c0c0c0c0000088888888444444440c0c0c0c0404444400cc00cc00c000c00000cccc
  | 1 => 0xcccccc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffddfffbf09ff8577d9b7672e11670bffee7ffdfa47fd67ffccfff9f00ff80bbe89bb31600b301fff33ffe7c03fe02efa26ecc5802cc04e4d0bbaa048732c988813310000a200be623df87003b802833b840f1ff88ffb1b2f4455fb78cd32046e002c7fe01fe000cc00183fc01fc00080001024001622099226347ba63d
  | 1 => 0x7ffeefffdf84ffc2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xefdfb87fb2fb96bc8b27602e64b52529ccf79efd75f3bf6a898f3cbaeae75e94111a0171058829020408f009a08d284000000000000000319ef11f8e3e736c4111a017105882915d9f70db6577285944c11e493511af4ce610ee071c18c93102047804d046943dfbf70ff65f72d798c7680fc41e21a65d3627f466d2b6b5
  | 1 => 0x2ad9fbcbbfaf7deb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040000061040001840800061010001840000051000000841000021030000840800021010000840000000040000000c0000002000000040000000
  | 1 => 0xd0124812300520000130410004910400038410000a10400028408000a101000284000009102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 17 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 0 = true)
def wireS (i : Nat) := if i < 17 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 17
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 5 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 5 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 53
  | 5 => 38
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc0aad8a0a6d4e8b493b58ce589b31c476b99370a
  | 4, 0 => 0xff3cbcb5f8d4e51ef8c0b3f7f8c00c34f6351bd5f0fe8051ede34853ed084ca3e4ac1505e122d778e048a0a3ddddfa35dabaffe1cda18adbc5a7612dc5711604c2016013b732d9a0b699f349b6776b6fab778ca998800e0c93567eed88c6ca197b95347b7aefc6b575e40e1174f3b960666390f965361bd45d7b4f3e5c2616255851c01f5298d4684f8b65604f02c86b44244cdb41c98dca3ba66fc23b8075293adf4f433a77c6ac38a67e2d32aba30630e8e32e2c033f1f2b5ed22b25a67e202571814723afa88d1e86196e1d8ced1b125b78cf
  | 5, 0 => 0xff3701b3f516ccaaf1932b7ae16b1164c8f32a73c5c0a2fec5a7612dc3512c27b76cde41b732d9a0b0a11bc8afb4c99aa6572a78a5debb4ba4382bc9965e3e33954d27cb888c59237a17d1966a7273e65c8efd105bfdec595739e4445050ce6a42e3151341c98dca3edb0e7a3b43d111391fff0732e0451c23afa88d20c1293d204715181f2d8dcf1e86196e17b2cca50113a892002353e1
  | 6, 0 => 0x42e31513
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x18c2319
  | 4, 0 => 0x8340cf99ce09c0e155ce7b2e05a311182d6b455f27b0ca498b1642216c60b23911
  | 5, 0 => 0x18000840200000180063846130000380202040008000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_69 roots_69 5 s ws hint
  | 1 => checkCutEntry dom_345 roots_345 5 s ws hint
  | 2 => checkCutEntry dom_377 roots_377 5 s ws hint
  | 3 => checkCutEntry dom_405 roots_405 4 s ws hint
  | 4 => checkCutEntry dom_416 roots_416 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_417 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_377 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_405 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_416 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_417 goalM u ys) : RunD dom_417 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_417 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_417.map (· &&& dom_417)).sublists.all
  (rootCheck dom_417 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_417 roots_417 goal_417 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_417

theorem low_417 : Lower dom_417 roots_417 goal_417 7 := S_417.noCircuit

def dom_420 : Nat := 0xcccccccccccccccc
def goal_420 : Nat := 0x4cc44cc00c84488
def roots_420 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_420
def pairsG : List (Nat × Nat) := [(2, 10), (18, 50), (18, 19), (6, 7), (6, 22), (2, 3), (6, 14), (2, 34), (18, 22), (6, 38), (26, 58), (26, 10), (47, 39), (30, 22), (15, 7), (62, 58), (11, 10), (43, 42), (27, 19), (59, 51), (62, 54), (47, 46), (63, 55), (30, 14), (62, 46), (15, 14), (59, 58), (31, 23), (11, 3), (43, 35), (2, 19), (6, 39), (2, 50), (2, 14), (18, 54), (18, 23), (2, 38), (2, 42), (18, 51), (6, 46), (6, 23), (2, 7), (6, 54), (18, 58), (2, 22), (2, 35), (26, 50), (43, 46), (11, 42), (6, 3), (18, 10), (59, 55), (26, 19), (27, 51), (6, 34), (26, 14), (30, 58), (11, 14), (27, 23), (11, 19), (43, 51), (26, 42), (15, 39), (6, 10), (18, 3), (47, 55), (43, 39), (30, 46), (11, 35), (30, 54), (27, 58), (18, 34), (30, 23), (62, 55), (26, 22), (15, 23), (11, 7), (43, 58), (15, 46), (31, 55), (59, 50), (63, 39), (43, 10), (59, 19), (31, 22), (47, 7), (63, 58), (31, 7), (62, 22), (15, 3), (47, 35), (27, 10), (59, 42), (30, 10), (62, 14), (43, 3), (63, 46), (62, 50), (43, 34), (63, 54), (47, 14), (63, 23), (47, 38), (62, 42), (31, 14), (15, 10), (47, 42), (27, 3), (59, 35), (62, 38), (31, 19), (63, 51), (2, 46), (18, 55), (2, 23), (2, 54), (2, 51), (6, 55), (2, 39), (2, 58), (43, 55), (11, 51), (26, 46), (26, 54), (18, 14), (26, 23), (11, 23), (18, 38)]
def r1sG : List Nat := [0x2, 0x12, 0x12, 0x6, 0x6, 0x2, 0x6, 0x2, 0x12, 0x6, 0x1a, 0x1a, 0x2f, 0x1e, 0xf, 0x3e, 0xb, 0x2b, 0x1b, 0x3b, 0x3e, 0x2f, 0x3f, 0x1e, 0x3e, 0xf, 0x3b, 0x1f, 0xb, 0x2b, 0x2, 0x6, 0x2, 0x2, 0x12, 0x12, 0x2, 0x2, 0x12, 0x6, 0x6, 0x2, 0x6, 0x12, 0x2, 0x2, 0x1a, 0x2b, 0xb, 0x6, 0x12, 0x3b, 0x1a, 0x1b, 0x6, 0x1a, 0x1e, 0xb, 0x1b, 0xb, 0x2b, 0x1a, 0xf, 0x6, 0x12, 0x2f, 0x2b, 0x1e, 0xb, 0x1e, 0x1b, 0x12, 0x1e, 0x3e, 0x1a, 0xf, 0xb, 0x2b, 0xf, 0x1f, 0x3b, 0x3f, 0x2b, 0x3b, 0x1f, 0x2f, 0x3f, 0x1f, 0x3e, 0xf, 0x2f, 0x1b, 0x3b, 0x1e, 0x3e, 0x2b, 0x3f, 0x3e, 0x2b, 0x3f, 0x2f, 0x3f, 0x2f, 0x3e, 0x1f, 0xf, 0x2f, 0x1b, 0x3b, 0x3e, 0x1f, 0x3f, 0x2, 0x12, 0x2, 0x2, 0x2, 0x6, 0x2, 0x2, 0x2b, 0xb, 0x1a, 0x1a, 0x12, 0x1a, 0xb, 0x12]
def r2sG : List Nat := [0xa, 0x32, 0x13, 0x7, 0x16, 0x3, 0xe, 0x22, 0x16, 0x26, 0x3a, 0xa, 0x27, 0x16, 0x7, 0x3a, 0xa, 0x2a, 0x13, 0x33, 0x36, 0x2e, 0x37, 0xe, 0x2e, 0xe, 0x3a, 0x17, 0x3, 0x23, 0x13, 0x27, 0x32, 0xe, 0x36, 0x17, 0x26, 0x2a, 0x33, 0x2e, 0x17, 0x7, 0x36, 0x3a, 0x16, 0x23, 0x32, 0x2e, 0x2a, 0x3, 0xa, 0x37, 0x13, 0x33, 0x22, 0xe, 0x3a, 0xe, 0x17, 0x13, 0x33, 0x2a, 0x27, 0xa, 0x3, 0x37, 0x27, 0x2e, 0x23, 0x36, 0x3a, 0x22, 0x17, 0x37, 0x16, 0x17, 0x7, 0x3a, 0x2e, 0x37, 0x32, 0x27, 0xa, 0x13, 0x16, 0x7, 0x3a, 0x7, 0x16, 0x3, 0x23, 0xa, 0x2a, 0xa, 0xe, 0x3, 0x2e, 0x32, 0x22, 0x36, 0xe, 0x17, 0x26, 0x2a, 0xe, 0xa, 0x2a, 0x3, 0x23, 0x26, 0x13, 0x33, 0x2e, 0x37, 0x17, 0x36, 0x33, 0x37, 0x27, 0x3a, 0x37, 0x33, 0x2e, 0x36, 0xe, 0x17, 0x17, 0x26]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xb0b0b030303, 0xf0f0f030303, 0x1b1b1b030303]
def goalM : Nat := goal_420 &&& dom_420
def NN : Nat → Nat
  | 4 => 75
  | 5 => 394
  | 6 => 420
  | 7 => 62
  | 8 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2ba716bd2910b23d0d04f73cfa4a983ce19be08cd251689c89d101ac41115f6c3d01798bbedd4c2bbd3ec44babb12bcb7a39191b1da70b8ab8db2bca5beaf8da168c91c9c4119fd9a8fec5695461e4d90a23aed86fd310980e384927f4902e97de0e3b77dcacf737bfc17c07a005a0776ba169275b4c15b73fde5037095a9986ed196d06c915f7a65f335bc647d7f9460b85e2c5ee7c0505e7c600b511868ce4f811c654c549a1f496d6bfb4168bad03e290cee3a867665352644302fc71c412aa332d529f780f929a5a4d028d681501c8d8fd5192fec5615aa654a15a6cfa614fb1dca14a941a1122b67ea07f14c3207912ca6068f04800348a5bf024ae2ef
  | 4, 1 => 0xfa94b963f82174eff15d08d1e9088445e78d6e52e3162137e21fbc89e1770281df585e2cdd8061f3d853d9c0
  | 5, 0 => 0x295ec3bd28c9357e28235a8f276d889026cebb9026cc457125c5c66c24e192ea24b981d6240eea1423640a0622b07dfb2240b5092215f0d021c0c24c20a6aea9204924e51faa6a131f2ff31b1f2d624c1ed0ec531ebea3341ca2648b1c187d7c1b9ff8591ab8a6001ab55c861970f55518bd83ab1819928618121b2817cc67e71781bac416561a251550975e14adca0f130006c412fba93c1209994a10185f740feaca340dd313a00d924c2f0d2100030cf7f6fb0b4cc1b60b3fc8b7097982b008e7efd508bb5fa108500a8f07813515060ad6a40564de280463caff0278a233024ae2ef01e31e8b01d4dabc01bd52a501b3fb790159b6f6001dfe7f000e1575
  | 5, 1 => 0x50bf9d0e50710a584fc029dd4f99dbd04f5cb6384f270b764f18c2d44efd31a94e31ea334e0331ba4cfc24ff4c998e2a4c521f0e4b63896349cf0a37495ad216493369f8486a87ee48147ebb476f37ed4709bacd46760e9b45f7b21145b03498456a1bb04557235e4542472144e384fb449166a6442cb60743a6b0d441c9bf6941c371163fde5e653ea047003ca3bb9c3bcb1ebf3bb187173bb1351f3b939ffd3b24a8323a9d78a13938af32374c558936f35b2b34be7fcc33932969329db33730f489a330a3fd15301a67462ff5e4fb2f8bb0462f6eb56a2f27defb2ddbd4842dc0ac192db9e6da2d1da8c02cc70de72c1d92522bc497f42b9dadb42b136e80
  | 5, 2 => 0x7d39367b7d361b9a7d0bf95a7cf333567c891a027bd0ce197b2bf5cc7a399a5d799a88457919d1097903714278f1451178ae152b78349c2a7755fb8174fc365c749ed25774221b0773ada65e72b29e4f723ee13671e4b53170feb15c70fd92c67073dd097064c5916f87dc9e6d8c7dea6d3de4926cc8c8f96c27384a6b95ef6f6b01ec0a69f4b40568d751e4679a5e53663c5725658de0ea6507a2f264ecdcbd64bc8d0c627f0c29625dbab36245b79e619a05c2615fc24b611d956b5fdcde445fc762465fa26f285ecb6d665e149ba75cd92d325b9eb7cd5a8b796f5a43bf4f5963d59856960e38551f5dcd5473abf1544b6b295421cfc8529dfb2451117937
  | 5, 3 => 0xa620e033a5a35da0a5998c27a348790ba2b3c147a1ce91f2a030ec53a01e9d5da00729dc9fcf48c79df4ee329d6142009d5744d79d03c2399c7c7f869c67b8c49bad8e039b571c329aba720b99c0143297664ef7960e9c5f960637ed953503a294d866a59473f1a79463079993c2d58b9216a0d6920fdb978f8eae088f69633d8ef9aa8c8e794de68d8520d98d5f2d028c7096998c64a3b88bd528048b7308948b595c178b29bf818b223a2e8b1173138aee733a88f88b038864ded18778414786e7dd9f86e11860865ab9038583c768852a3c0884c94b7c83e0009083cb270881c2009d7ff376f77f749ebc7f56ec8c7f4be6637e5af3997de161867d66b9a2
  | 5, 4 => 0xcf57e0c7cdfcb638cda1a42acd77810acd2fec3fcc9e94e6cbdbdd06cb44b6dec95d97afc91051c8c89990c6c87bfba4c836f858c7dd6cf8c6f831ccc67d860ac64ae358c60f37edc5b5b708c5738a28c3d74167c33166a6c3138c76c2c76d7dc278c6d3c26a9064c248bdd3c11ad613c05c12b9c049c3cfc032472dbf6ae6c0bf0ab381beeadf9bbe5a893ebe302684be2ed478be10c346bd1ac602bcbe1614bc8c068fbc2ce23abbb6a232ba86f3d1ba5e5aaeba44c6f1b978e82eb886095bb830d090b82644b8b7ad2a51b73bcd2db6bb61d1b271862cb0d84cadb0961fcdb087defbad574624ab791b9eab5faf8aa8b8ac05a8a2023ea7a00dada791608f
  | 5, 5 => 0xf92a02b5f8adfca2f7ea47b1f71c1fb8f63584b2f5f1914ef4109150f4057d92f2c77160f264f123f1a5a570f138bf6ff02b1cc1f00ad7afef6767d0ef46165aedc19cc4eda51a99ed04a2c3ec1b159bebc55aeae9a9eae9e8b90551e8ac517ce88d55a8e7a485b0e7164654e5373db4e4fc598ae4e45675e438a499e3e6c870e3c2b3dee3a9be63e21fbc89e0117dacdfe06d52dd646bccdd45ec68dca94241dc57c237db1f94c2db140ef9da898114d9cb5e05d8b968ddd766f393d6ceb375d591ea7dd54b4e25d54626fed4ad91c9d4898dc3d402162fd35a332ad29d666ed284cecdd22aa2c8d2172931d17a7f0ad0b30561d04e093dcff0d18bcf5abddd
  | 5, 6 => 0xfde70d03fddd2157fd2b2d75fc6782a6fbd61b9afb4c7a6bfadc136dfab8ce39fa6248b0f9cbf5cc
  | 6, 0 => 0x1fc908771fc019d01efdb0ac1e5649a31e495e091e1504011d03ae7c1cd1f4261cbe7a8f1c27d9191c21d0681bcd4e961b79aca21a9822e91a020f3b196b6dc51910e34218bf9dae1787dbae1603325a15fc7fa715c9e437154cc7e514cfc44a14a7a27f13a4f93811cb057e11a330ef1161a992114faa8f0f09785c0ea53e3e0d90da770d65bb4e0cf00f310c4ead360c2cb6a70af84cd10ad46f230a9eb4610a2ba4320a1e04ae09daff7009c2575e09b7ff970911be4c08d625d6083be17d08121eed07f489cb07e2490d07c217600689dc580631ab42052e452f0505ac0c04ec184f045f554203f4b86e03f3c86502b787c8026a6b7f01e31e8b01375d11
  | 6, 1 => 0x4b6821434ac54fdd48f210d748abb5ef48772b99485b6f61480e9fc447631d2346dd86f14677dd4a4651e714458364cb44ec814343ea1c1143d39c794291d48d423015ef41c371164184244e4142533040d2451d3f6357b93df979f83deb36293d953fda3d5f9b2a3d24159b3cca04b93c7b6b613c3459ec3be010cd3b3d0ea43b2ecad53ab3a70f3a28f28a39ed67b838268ac93762d5d835ef8f4f35d21acf356a1f7535405e2233f5ada832f26e5c3283f2ce30dd2b5c30275ead2fa3aae82edff5f72ebea4812d5f6dab2cc70de72be3e5e62ab4821929c9003e29850cda27c3ab25276b8e9b257dd24624af234723bae11d21984ab020fe75c9202793fe
  | 6, 2 => 0x74bb1dab74b0d3f673eae6cf736da38872da1dad72929f4b724f70577181d629706d17ca6f77c3956f44b0ab6edc24d66eb40ea46cbb58416c6813aa6c3f9c0e6bba06556ae4a1f86a1ecc71698c5a7468fd9b0168e3f82768dd6954679949b86729c9ed664749b76620fe0064df90eb64a4bcf1646d5e99645a21116383e3fd634271fd62e2a0de62290c2261395073600c383d5f7a65735edb0a095e6481b95c1e9eb55bc2d62b5a5fc0fd5a1745c65996def358750e76583611d257a265a0578aa94f56f56408566ad63355983fd255726d955166f2cb4fee77654f63585b4f17959a4df89eee4dc097c44d395fa54c7085224bf3b0184bf042204bc6a0d1
  | 6, 3 => 0x9f1afd4f9e61930b9cb507d99c51bb599c4c7c049bb8ca959a2af7149a04079699c014329921525f97871008976e8bc094caa4b494b110f793803b95935d6035923273999216894b91c9932191a817339110526891065a6190382b358feffe518fe9987f8f874a9e8f38b8048f0d27cd8efc39d98e9150fb8d7bbfe18c584cd18c118ae58bd742078ba8ff108b138d168b0ea0518af42901899be17d8947985e891ad6b38912806c88646c3e87b17c3286b491278656151885e565a4855ad7cf84e2a9d783e00090838f967f80baa5c380734ae07cd9fbb77cb099607c9c8f347ab6a26d7a9d36597a1606c879384e7e76c4e3b0766be95275cf2c2174ff110f
  | 6, 4 => 0xc52f181dc50ee670c441d9a3c3baa650c38e9cb4c3810653c2ba7676c2703d31c2527b1cc1cd07d3c0d83c1dc0d23160bff65bfdbd59efadbd39f0a9bc8c068fbc6bc17dbc01a829bb8bb5c6ba7ac17cb9698b6db8b0dca5b87bff69b80ad84fb78bb33fb6ce89a8b6786e4eb5302c76b273c122b18e8c43b15d4358addd0c1badcb4b68ad050c11acb672b9ac8a3876ac837337ac564deeac415720abe6c910ab98d14fab8e27ceaa5d1b91aa4a52e5a9dcfadda9c707e3a828501aa7807e90a7208f89a60a12b5a5b4e54ca5998c27a595d1cea56c62a1a4efdf88a4e309d9a33f834fa3140f99a2d87671a11dfe5fa117b2a9a01c0b1d9fe7dff09fa139d0
  | 6, 5 => 0xeaf1a9c5ead83db1e81f9391e7a0de41e6e71622e6d9e29be67c55c8e5dfc2aee5686feae4b85dabe3d12f4fe1fbf257e1b9b90de114c3fbe08da55ce0294ea8dfe721c8df7fb803defd4db9de78e0aaddc632e4dd661e15dd5eab9adcde2804dbf50daddb3ba296dac7fdfbda8a4885da88d2ebda21bcb0d93a5481d938a259d91a1da6d7c12226d65db252d4898dc3d3d30b75d37a69e3d2dfa591d22f84ebd18f2efdd18869bed0c03f10d0973dc5cf688c78cf4e297dcf0c0cb9cee1f164ce9c799fcd5194a7cba50975ca9ac855ca0d0861c8b015cec871192ac7eb8371c7dd6cf8c7896401c7306b60c729f5cbc6b91d1bc67e7297c65e8d5cc5d3472a
  | 6, 6 => 0xffc251f6fe997139fe8f2240fe3e2b19fc935429fc601f3cfc0494b6fbc4807dfb2f3059f9d6e8d5f9a3b3e8f8e10c15f844cfb4f7fe9782f7ccfd9ff788c491f674b61bf63aff45f6206cfcf60c425ff5a91eb7f56c1e05f41f19b9f2e4e515f2d1bd3ef21a95cdf18ac0a9f1427cb8f1071a6af0d906dbf095bd46f02879c1efcd3835efc83db9edda1d6dec9e3a68
  | 7, 0 => 0xfc0494b6ec29f245e6f90cb7dd2e0e16d938a259d6ff9e2fd44332dbc55df3cbbd39f0a9bc292787b433abd2abe0a1d1a855f77ba5998c279834fa2297ed9c9d966df22f9510ff9c8d3925eb86dbab4a85ca753b846bc21d7a2c35367965f5df736e3bcf726afc837120178b6c3f9c0e6a2d104068fd9b016620fe0060c57eb45c4a824d5af23ac958382bd5557bc08155273eaf54c5560c514393a54d6605fc493ae585473aa587447e3a3343f8a47a423015ef411c07793bd8ad633b3d0ea4391c420f37458bc635ed44423598fb2330bb0adf2435eefe1d2b1f681638181d0828a3f506a8f98704877497033334770233049d01cb0943
  | 8, 0 => 0xd4898dc3a5998c27809495a0
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7f53490845315080645349080547a6b534347a53420848873531747a534a0847f6b491246b15120646b491205473534c174806b531747a6b421246b5317164736b53454734912084
  | 4, 1 => 0x534a08064736a53424806b533e48053490846b42120646b53490247a49120846c6b49124806b491246b65491247a6b534847a6b53174806b533f480534c4247315120846b5349034
  | 4, 2 => 0x6b492d124736e421246b531706485734c4247e6b534246b53150547342120847c6b53494816b53494847353424735f4c494734a120847d6b534245342080647a534c42473594c424
  | 4, 3 => 0x6b53420547e6b491247a53150847553322b4806b42124534c42064747353424735342134736b4512480534c4947a6b151247353170844912080647a53322a4735352424736b17124
  | 4, 4 => 0x735f4c4247d6b534947353422a46b53490447e53490848053420846b4912064736d491248873421246b5342024734c42124
  | 5, 0 => 0x877a53322b5736453432c5736453302b5735b53362b5732b241d1257353322b00573645315085736b534212500734912084736b534b4957a6b534f49588736b531557353322b2a585736b491256b532b1c065736b5453495
  | 5, 1 => 0x534b322b06585735349085736b532b1a5877353412b57a726b53495736b5342175007e6b5349473716b493f57a64412c125534b322b27500806b53424736b491210587736b49125736b2b1c1257353362b22573362c12085
  | 5, 2 => 0x73532b1c0857a644f362157e6453492b5736b5e5349500887353424806b6453495736b6a53495736b53491456b534941065806453422b573532c1f0b5736b49120657a6b6449125735d53362b5642b271c1250073534c424
  | 5, 3 => 0x7a64362f125736b533625573534c322b57a6b5349465736b49411257a6b53493f56b5349080657a362c120b5736b5f534257a6b534c495736b59493f5734b322b125887a53412c564532b271a5642b1c12065736b594c495
  | 5, 4 => 0x736b49120857353322c2a57f6b53492c56b6453420657a6458534956b532c15065887353322b584736b534957a6453392b57a645349085736653322b500736b4912453362e2b06564532b1a0657353422b0b5887a6b53495
  | 5, 5 => 0x735349084736b492f1256b5336240657a6453492f57353494108573716b531557a532b1c0b553322b270b5736b6442125736b2c151256b53491206573362e2b12573642b1a125736b534b155736453422157a736b53155
  | 5, 6 => 0x736b53423f5877353422b585736b493f56b53412c065007a6b53424736b534c4257353392b085736b5349185362b27120b585736b4c49553322b0b06580736b534256b53332b0656453322b0557a6453211c5736b5349195
  | 5, 7 => 0x64492c1205573322b120b5736b332b12573532c150856b5349420657f6b5349415362b120b065736b59531557473534908564362b12055736b53490d5736b5349105736e6b491257e6453362b5736b36241257e736b53495
  | 5, 8 => 0x736b534901500736b15124735336240857a6b534b495642b1e12065736b5352495736b49421257a6b69534957353491208577736b49125007f6b53494006b5315064837353322b5006b5349054736b412c125642c1512065
  | 5, 9 => 0x7a532c150b5806b53492c57a6453362f57353412c08573362e2c1257973532b1d57a716b534957a6453432c57353332b085736b53150b553492b0b0657f6453492b564532b150657a53392b0b57a5a53362b5736b4944125
  | 5, 10 => 0x735315084736b534913585736b5315553322b24065736b58534956b6449120657a5336210b5736b53423e5736b53392b57e6b53493f57353494208573492b120b58773322b12573642b15125726b5349065736b5351495
  | 5, 11 => 0x6453392b2756b534c4906573532e2b1c564362c12055362b2412065736b53494356b53422c0657353382b0b56453412b065736b61534957a64322b125736b684912574736b53495736b49120f573726b49125736b6453175
  | 5, 12 => 0x6453392b06564534908065736b422c1257a6453482c57a64534c4957364412b125736b5349125736b60491257364594c4956b53493f0657a645336295736b53492f587736b531557a736b5342573322b241257353372b0b5
  | 5, 13 => 0x806b534947f6453362b57a645336235736b66491257f736b53495736b53494757a6b53490b5736b5349055887a53322b5532b271c0b5736b493f1257a6b64531557a6453362a5007a6b49124736b4c4912586736b53495
  | 5, 14 => 0x7353362b0a57353422c085736b595342573362b120b5736b555349577736b534957a645336265736b49120e5532b1c0b06573534a2c085736b534917564532b1c0557364392b12573644912085736b53241c588736b49125
  | 5, 15 => 0x736b5f53495736b534f4957364533b365736b53150857353492e0857e6b6453495006b53420647353493f085732b1c120b5877a53412c5007a534908473534c49085806b6453425857a6b5349573492c120b5736b5349485
  | 5, 16 => 0x736b63534957364532b1f5736b53490f56b534b49065736b5315125736b532b1b553392b270b55a53362b2756b53322b0656453422b065362c241206500736b42124756453362b5877a6b53495736b53432c57364534c425
  | 5, 17 => 0x73534c412c576736b534957a534b322b57353372b085716b534906573726b493f56b492c12065806b5349425736b644912573534c332b5736b322b12553392b0b0656b362b120655a53362b0650073534a0847364422b125
  | 5, 18 => 0x80736b53495887353412c573392b120b5735a362b12553492c0b055887353332b564532c150557353362b0c57a6b5349415736b4b49125532b241c06553362b0b055007353420847a736b49125736b532c17585736b53425
  | 5, 19 => 0x732c15120b588735349425736b53362a5732b241c125736b53492e57a6b5349085735351322b5736b491211573716b49125645336210557a642b1c12564322b27125736b53482c5736b534c49573534c49425736b4e49125
  | 5, 20 => 0x735453490857a6b61534957a735349085736b53490e573645340365736b5333245736458534957a64532b1a5735853322b564322b1206553492c080656b5953490657353322b0857a645336285532b1e0b06553362b08065
  | 5, 21 => 0x7372534c495867a6b53495006b49120647a6b534912573532b150b5797353322b573492c12085736b59491257553362b0b5732b1e120b56453412c05573362b12085736453432b5736b533626573534b490857a6b6453425
  | 5, 22 => 0x736b53493d57366322b1257e6b53492c57a53322b0b573532b1f0b573726b531557353322b095736b53372b5806b53422c57a6b53490557364532c1f500736b531746b53490b0657f6b64534956b6453150656b645349055
  | 5, 23 => 0x736b57534957a492c120b57a642c15125005349080647a6b53494257a362b120b57a64533221583736b5349573534c422c5736b53493e573595349085532c241c065736b49120b553362c0b055736b641512564492b12065
  | 5, 24 => 0x7a64362112573534b422b57a64492f125732c241c1258873534c495007a6b53154532b241d065736b534c155736453482b5887353422c5
  | 6, 0 => 0x7a64532b1c5006453322b275736b53362b0b600736b492c125736453362e2b673666453362b6007353392b0b500736b362b12500735a53362b5735553362b0b67364533f362b67364534c492c6737164362b126735c53362c24600736b534b4957364534c362b6
  | 6, 1 => 0x645953492c0667353362b242060073532b241c5736453362c23673645953322b688736453492c6645953362b066736b53492c0b6857353362c246645349362b066736b64532c1567b7364362b126736453362c2a6736b534b362c60073716b5349588736453362b6
  | 6, 2 => 0x85736b53362b6736459492c126797353362b246736459362b12673716453492b6877353362c246736449362b126736453362c2666453362b270b6736b6453491260064362b27125006453322b0657a646153492c6736b5c53362b67364534b492b67a646153362b6
  | 6, 3 => 0x7353362c120b6867a6453492c6736b6453332b66453362b0b0667353362b24126645c53362b276867a6453362b6007364322b125007353492c0857a6453492c12600736b595349585736b53492c60064362b120650073532b1e0b5007353362b0857a6453362b126
  | 6, 4 => 0x736b6453155006453492b06583736453362b60000736b49124767353362b0b673644b362c126736b6453494267364362b120b6645c53362b06687736b53492c673646253362b687736b53362b67a6453492c05600006b53490647a6453362b056736453362b286
  | 6, 5 => 0x7a64534f362b6857364362b1267353362e2b0b6007364492b125007a53492c0b5007a64532c155736453362b256736f53362b0b6007a53362b0b573645753492c600736b362c12573645c362b12673645753362b685736453322b67364534c362c600736b53490b5
  | 6, 6 => 0x73716453362b600007353490847364534b2b1c6736b5349412c60085736b534957a7364532b1c67364534b492c67a64534f492c67a646153362c6007a64533621573534b322c2b6736453492b0b687736453322b664532c2b1c0660073532c241c57364534b362b6
  | 6, 7 => 0x736b53492c08600736b532b1c5007353362c085736b53362b086737164532b1c67a6453362c1267371534b362b673642c2b1c1267364362b120d6797353362c246877364362b1260073532b241d573716453492c6736453322b21673645653362b66453362b21066
  | 6, 8 => 0x64532b271c57364362b2412673533c362b246736b6453422c6736453362b1467364532c2b1a67a6453362c056007a6453412c5736453362c28685736453492b67364362b211267353362c241260087736b53495867a6453362c673645350362b66453362b24066
  | 6, 9 => 0x736f53362b2467a6453493f2c60073534b322b50064532b1c06578736453362b6736459493f2c6736b53492c1267a6f6453362b6736b53362b126736459532b1c6736b6453493f673706b53362b687736453492b67364362c120b6007a6b6453495736b64534c496
  | 6, 10 => 0x736453492c0b67353322c2b0b67a64534f362c653362c2b0b066736453362b0b66453362b27126007364492c1257353362e2b246887a6453492c600736b5349415007364362b125736453362c256736453362b076887a6453362b6007a53362c0b57a645349462c6
  | 6, 11 => 0x73362c2b120b67a73645336216736453322b12673645349412b6736453322c2166453362b1206673643a362b1266453362c2106600736b53490857a7353492c0b67364532b1c0b673534b362b0b67a7364532c1567a7353362b0b60073642b1c1250000736b53494
  | 6, 12 => 0x53362b270b500736b5349125737164532b1e67371644b362b6857364532b1c67b7353362b0b67364362c211267364534b2b1e66453362c2406600736b645342500736b532c1557364362f2b126007353362e2b5007364532b1a5737153362b0b6736b5349422c6
  | 6, 13 => 0x877364532b1c6735953492c0b68773534b362b6736459532c156736b53362c126736b6453322b66b6453362b06600736b5336245735953362b0b6736453492c0d6735349362b0b6877353322c2b67a736453412c6736453362b0d67364362c2412673533c362c246
  | 6, 14 => 0x736f53362c24600736b53412c573726b53492c6736b64534b4967364595336216736453492b126006453492c055777364362b126007353322b0b57a736b645349600736b53332b573726b53362b678736453362c60053362b0b065006453362b0556b6453492c066
  | 6, 15 => 0x736b531547a716453362b67364532b241c60064532b1e06573534b362b2460073642c151257a64534b492c600736b53494250073362b120b5736453362b016736b64492c1267a64534b362b6736b64362b12673645a53362b67364532b211c6887a6453362c6
  | 6, 16 => 0x88736b53362b6735c53362b0b6007353362e2c573645336312b6736b53493f2c67b7a6453362b673645351362b6735653362b246737153362b24673645953412c6736b534c492c67a716453492c6736f6b53362b6736b534c362b687736453352b673645341362b6
  | 6, 17 => 0x857353362b0b6007353492b0b500877353322b5736453392c2b6736453492c086736453362b206007364532b155736b64595349673645853362b673676453362b67364532b1e0b67b7353362b24688736b53492c6736453362b0867364362f2c1260073642b1e125
  | 6, 18 => 0x6453362c0550053362b24065857364532b1e673532c2b1c0b6877353362b0b6736453362f2b6007a6453322b5735953362c0b66f6453362b0660073726b5349579736453362b673646153492c673646153362b67364362b120f6006b6453490656f6453362b276
  | 6, 19 => 0x7a6453362b0b6007a64492c12500736453412b5736b64362c12686736453492c67364532b1c126736f64362b1267364532c211c6007a64362b125736453362b0967353362b210b686736453362b6736453492c126007353322b245736453362b12600736b6449125
  | 6, 20 => 0x7a645c53362b67a716453362c67364532c241c600736b53493f57353362b240b60073362c120b500007a6b534947a6453492c0b600736b534c495736453492c0560073362b24125877364532b1e6736664362b1267364534d362b67a64534b362c600736b53422c5
  | 6, 21 => 0x857a6453492c6736453493f2b6857a6453362b673645336312c6735653362c246735c53362b24673716453342b6737153362c24600736453392b5007364534908573645553362b685736b645349677736453362b6736453362b296736b534c362c60088736b53495
  | 6, 22 => 0x735a53362c2b60073532b1c0b57364534f362b6736453362b00689736453362b67353362b0b086736453362b236736b534b492c6007353492c0b5857353362b246736453362b2a6736b64532b1c673645853362c6736b534b362b67b7353362c246007353362b0b5
  | 6, 23 => 0x53362c240650000736b534247b736b53362b6736453362f2c664534b362b276877353362b246857b6453362b6736453362b26679736453362c6877a6453492c673716b53492c6877a6453362b67364534f492c673716b53362b6735339362b0b67353392c2b0b6
  | 6, 24 => 0x736664362c1267353362b0b0967a6453362c0b673726453492c67364532c15126877b6453362b673646353362b6007a64362c125736453362b0f67353362b120b664534b362b06673726453362b67a736453322b67353362c210b6716453362b2766453322c2b066
  | 6, 25 => 0x6b53492c0657a7364492c12600736b645349573644b362b12600736b53322b5006b53362b0657a7364362b12673716453322b676736453362b600736453422b57364322c2b126716453362b06664362c2b12066827a6453362b60073362c24125736b645349416
  | 6, 26 => 0x7a736b534957364532b1e1267a645349412c6736453362c296
  | 7, 0 => 0x7a736453492c6007364534b362b6007a736453362b600736453322c2b6006453362c2b06600007353362c24500007a6453362c57b736453362c2b773716453362c2b77364534b362c2b700007353362c0b500007353362b24500007a6453492c500736b6453362c600736f6453362b600007a6453362b5
  | 7, 1 => 0x7364362b12587736453362c2b70000736453322b500006453362b0650073645953492c60073645953362b685736453362c2b70073645349362b600006453362b27573645c53362c2b7007b736453362b60000736b53492c50000736b53362b5736453362c2b0b70073716453362b6007364362c2b126
  | 7, 2 => 0x736453362c2b12700736453362c0b600736453362b24600007364362c12500736453362b216007364532c2b1c60087736453362b60073645953362c60085736453362b60000736453492b50000736b53362c50073645c53362b60073716453362c6000000736b53494007364534b362c600736453362b0b6
  | 7, 3 => 0x736b645349500736453362c12600007364532b1e5736f6453362c2b700007353362b0b500736b6453492c600736b6453362b600736453362c24600736453362b12600736453362c216007353362c2b0b600007364532b1c50000736453492c50000736453362b5
  | 8, 0 => 0x736453362c500736453362b5736453362c2b6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000cc000000c800c800c800c80044004400440044000ccccc000ccccc0000cccc0000cccc0000ccc00000ccc00000cc000000cc000000444400004444000000cc000000cc00000000cccccccc00000000444444440000000004cc04cc000000000404cccc00000000040444440000000000cc00cc000000000000cccc
  | 1 => 0x4040444440404444404040404040404040400000404000000c0c0c0c0c0c0c0c0c0c08080c0c08080c0c00000c0c000004cc04cc04cc04cc0404cccc0404cccc04044444040444440404444400000000040404040404040400cccccc00cccccc00cc44cc00cc44cc00cc00cc00cc00cc00cc00cc0000000000cc008800cc0088
  | 2 => 0x88cc88cc88cc88cc8888cccc8888cccc88888888cccccccc8888888888888888444444444444444444444444444400004444444444004400444444444040404044444444000000004444440044444400444440404444404044440000444400004440444044404440444000004440000044004400440044004400000044000000
  | 3 => 0xc800c800c800c800c8008800c8008800c8000000c8000000c4c4c0c0c4c4c0c0c4444444c4444444c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0ccc0c0c0ccc0c0c0c4c4c0c0c4c4c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0c000c0c0c000c0c08080c0c08080c0c00000c0c00000c0000000c00000008c8c88888c8c8888
  | 4 => 0xcc00cc0088008800cc00cc0000000000cc00c000cc00c000cc008800cc008800cc000000cc000000c8c8ccccc8c8ccccc8c8c8c8c8c8c8c8c8c8c8c8c8c80000c8c8c8c8c800c800c8c8c8c888888888c8c8c8c800c800c8c8c8c8c800000000c8c8c800c8c8c800c8c88888c8c88888c8c80000c8c80000c8888888c8888888
  | 5 => 0xccc8cc88ccc8cc88ccc8cc00ccc8cc00ccc88888ccc88888ccc0ccc0ccc0ccc0ccc08880ccc08880ccc00000ccc00000cc88cc88cc88cc88cc888888cc888888cc880000cc880000cc44cc00cc44cc00cc00cccccc00cccccc00cc44cc00cc44cc00cc00cc00cc00cc00cc00cc008800cc00cc00cc000000cc00cc00c000c000
  | 6 => 0xccccc0c0ccccc0c0cccc88cccccc88cccccc88cccccc8888cccc88cc00000000cccc8888cccc8888cccc8888cc008800cccc888888888888cccc888800000000cccc4400cccc4400cccc00cccccc00cccccc00cc00000000cccc0000cccc0000cccc0000cc000000cccc0000c0c00000cccc000088880000cccc000000000000
  | 7 => 0xccccccccc8c80000ccccccccc800c800ccccccccc8008800ccccccccc8000000ccccccccc0c0c0c0cccccccc88888888cccccccc44440000cccccccc44004400cccccccc00cc00cccccccccc0000cccccccccccc0000cc00cccccccc00004444cccccccc00000000cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8
  | 8 => 0xcccccccccccccc00cccccccccccc8888cccccccccccc0000cccccccccc88cc88cccccccccc00cc00cccccccccc008800cccccccccc000000ccccccccc8c8c8c8ccccccccc8c8c800ccccccccc8c88888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x90020000000000810004084c000001060020000000000000804205808000025890ff00000000008180463fffc00003ffd3ff065486247897da47bffff22353ff43fd065486247816da43b7b3f22352f94320065486247816da438580b223525843000654862478165a0180003223500000fd000000000000804237b3c00002f900fd000000000000804237b3c00002f9feff4b002a90ddf9eff77fffda856fffbcff0000200005a9a1d67fffc0802fffbcff000000000481a0d67fffc0000ffffeff020002005c91ead77fffd2014fffbcff000000000481a0d67fffc0000fff90ff00000000008180463fffc00003ff42fd020002005810ca4337b3d20142f9
  | 1 => 0xfd208261000328814237b3c190a2f90020208261000328814205808190a2580000208261000328010000000190a000ffdf1804980d34d53ebdfa7f740f0da7ff021804980d34d53ebdc84c340f0d06bc021800180904c124bc484c040c0d06bcff000000000481a0d67fffc0000fffffff065486247c97fad7fffff2235fffbcff000000000481a0d67fffc0000fff00000000000000000000000000000000bcdf00000000048120947a7f40000da7d3ff065486247897da47bffff22353ff90ff00000000008180463fffc00003ff90ff00000000008180463fffc00003ff0000000000000000000000000000000090020000000000810004084c00000106
  | 2 => 0xd3ffdf7d9efff8d7de6fbffffe6f53ff43fddf7d9efff856de6bb7b3fe6f52f9ffffdf7dbefffdfffffffffffeef7fff4300df7d9efff8565e2980003e6f5000bcff2082610007a9a1d67fffc190afffbc022082610007a92194484c0190ad062c00208261000728219040000190ac000020208261000328814205808190a25800002082410002000000000001108000bc022082610007a92194484c0190ad06bc222082610007a9a1d64dcc8190af5ebc022082610007a92194484c0190ad062c20208261000728a1d245808190ae582c00208261000728219040000190ac002c00208261000728219040000190ac002c00208261000728219040000190ac00
  | 3 => 0x4300fffffffffb7e5f2980003ffff0004300fffffffffb7e5f2980003ffff0000000f9ab79db8368052800000ddca000bc22e7fb67f2cfabe1d64dcc8bf0ff5ebcffe1ab61d287a9a1d67fffc9d0afff90ffe7fb67f2cbabc1463fffcbf0f3ff43fde7ffe7f6fb3edb43b7b3fbf3f2f94320e7ffe7f6fb3edb438580bbf3f25800fde7fb67f2cb2ac14237b3cbf0f2f90020e7fb67f2cb2ac14205808bf0f2580000e5fb65f2832a0100000009f0b0000000e7fb67f2cb2a410000000bf0f0000000e7fb67f2cb2a410000000bf0f0000000e1ab61d283280100000009d0a0000000e1ab61d283280100000009d0a000ff02df7d9efffcd77ebdc84c3e6f5d06
  | 4 => 0x4300ffffdffffa565e2980003f7fd0000100b4ffd56f220610088000257a90002c00fffb7ffbcf6a65b840000ffcfc006f00ffffffffff7e7fb9c0003ffffc002c00f9ab79db876825b840000ddcac0043fdfffffffffb7edf6bb7b3fffff2f94320fffffffffb7edf6b8580bffff2580100fdfffdffa36e152880002dfeb0004300fffffffffb7e5f2980003ffff0004300ffffdffffa565e2980003f7fd0000120b4ffd56f2206904a8580a57a92580100b4ffd56f220610088000257a90004300fffffffffb7e5f2980003ffff0004300fffffffffb7e5f2980003ffff0000000f9ab79db8368052800000ddca0004300fffffffffb7e5f2980003ffff000
  | 5 => 0x6f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc006f20ffffffffff7efffbc580bffffe586f00ffffffffff7e7fb9c0003ffffc002c00f9ab79db876825b840000ddcac006f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc002c00f9ab79db876825b840000ddcac00ff02ffffffffffff7fbdc84c3ffffd066ffdffffffffff7efffbf7b3fffffef96ffdffffffffff7efffbf7b3fffffef96f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc002d00fdfffdffa76e35b8c0002dfebc000100f7fff7ffeb2e510880002ffaf000
  | 6 => 0xbc22fffb7ffbcfebe5fe4dcc8ffcff5effffffffffffffffffffffffffffffffff02ffffffffffff7fbdc84c3ffffd060100b4ffd56f220610088000257a9000ff02ffffffffffff7fbdc84c3ffffd066f00ffffffffff7e7fb9c0003ffffc004300ffffdffffa565e2980003f7fd0000100b4ffd56f220610088000257a9000bc02f9ab79db87e925bc484c0ddcad06bcfff9ab79db87e9a5fe7fffcddcafff0000b0ab514b02000008000005588000bc02f9ab79db87e925bc484c0ddcad062c00f9ab79db876825b840000ddcac000000f1ab71db8328010800000dd8a0000000f9ab59db8240042800000d5c80000000b0ab514b02000008000005588000
  | 7 => 0x100fdfffdffa36e152880002dfeb0004300fffffffffb7e5f2980003ffff0004300fffffffffb7e5f2980003ffff0000100fdfffdffa36e152880002dfeb0000120f7fff7ffeb2ed14a8580affaf2584300ffffdffffa565e2980003f7fd000bd02b4fff56f27af319cc84c25fabd062d00b4fff56f272e3198c00025fabc0091ffb4ffd56f2287904ebfffe57a93ff43fdb6ffd76f7a16da4bb7b3f77bd2f94300b6ffd76f7a165a098000377bd00001fdb4ffd56f2206904ab7b3e57a92f90100b4ffd56f220610088000257a9000ff02ffffffffffff7fbdc84c3ffffd06ff02ffffffffffff7fbdc84c3ffffd06ff22ffffffffffffffffcdccbfffff5e
  | 8 => 0xff02ffffffffffff7fbdc84c3ffffd06ff02ffffffffffff7fbdc84c3ffffd06bd02fdfffdffa7ef35bcc84c2dfebd066f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc006f00ffffffffff7e7fb9c0003ffffc002d00fdfffdffa76e35b8c0002dfebc004320fffffffffb7edf6b8580bffff2584300fffffffffb7e5f2980003ffff0004300fffffffffb7e5f2980003ffff000
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6b3ec02a01198f221c38554d485c2116eb7ef86887ba9f375c3a375cf85c733c8808204e011104a000405415001023929651ffd7feaf509dfaf7e2f3f3af5aef94413fd5fea6509de2c7a2b2b3a35ae9944127d178a6500ce28582b283a35a491401079178044008a28580a203a30841940127d578044088a2c580b203a30ac18040384486a2109540422210b00052a870044b30ebbc1d018e96130a5a85697d1000031069140400828410020281295160044a20abbc1d018c1613085805693d10000b10eaa410018286020212814869100003106804000082840002028108416004482083b81d010c1213085804613c10000b10eaa410018286020212814869
  | 1 => 0x9c0927dd791444a8a2c594b603b32bd19c092159411044280280949603b02350080800080110042000001404001021100290de86be4d20d1b9776861740f8ca70290d8028649205119326841740c84260290c0020049204019304841440c8406ebfefeeebfffbff7fd7f7f7dfc5fffbf94c13fd7fee770dde3c7eab3b7a3deeb948127d7784560c8a3c5c8b307a38ec3848124c7104160c82141c8b10522868200800686384520c0a145482104038c83ff7fffffffbfdfbffefff7fffbff7bffff7fffffffbfdfbffefff7fffbff7bffeb7ef86e87bb9fb75c7a775df85c73be8b7ab04e040382b650686455a05812826b7ed82a87bb9f375c3a774df85c713e
  | 2 => 0xeb7ef86e87bb9fb75c7a775df85c73bef777fff5feaedb9ffeffa3fafbef5aed7376db30efbe9f17debe334afacd797d6376d82086aa9b175c3a2348f84c502c9c8927df795564e8a3c5dcb707b3afd38c8924cf115164e82141dcb50532a7929c8927df784560e8a3c5ccb707b38ec39c8925df515164e823c1dcb707b2a7d28c8924cf104160e82141ccb5053286821c89079b79556468a385dca707b3ad539c89215b415164680380dc9707b0a7520888000a0151246001005c050410a5129c8927d979546468a3859cb607b3af51088800080150246001001c040410a5101481079178446048a38588a207a38c4100800000004020400100080004008400
  | 3 => 0x14010111400040080280808203a000400000000000000000000000000000000000000000000000000000000000000000fdef217b41f3ff6e4788df9f8ff0f75a9c8927df795564e8a3c5dcb707b3afd3ff7ff97fc7bbdfbf5efaf7dffbfc73fefd6f3ffdffb6dfbfe6cfb7bebbf37bf9fd6f27f979b6df2ee68d97be8bf37b59fd6f27fd79b6dfaee6cd97be8bf37bd9fd6f217941b2df2e4688979e8bf07358ed6f20690112cf2e4408959c897033107d2f01394110cf2a0688958e0bf02150696e002801b29f264408170c88507118692e002801108f220408150c085021100000000000000000000000000000000063f6d82286ebbb575d3a6b49fc4cd42e
  | 4 => 0x481048110406048210188a0052284000481048110406048210188a00522840014810111404060480380888207a084400080000000402040010008000400840000800000004020400100080004008400ff7ffffdffbedfbffeffb7fefbff7bfdff7ff979c7badf3f5ebab7defbfc737cef7ff069051acf3e5c38b5dce97c33149f7bb1594402c23e52a8a4d6a3f81240ef7ff86986aadb3f5c3aa7dcf97c522cef7ff86987badf3f5c3ab7dcf97c733c8f7bb0490402c23e5028a4d4a17812007f3fc1394118cf2a1eb895ce4bfc21546b7ed82887ba9f375c3a374cf85c713c6b3ec02801188f221c38154c485c21146376d82086aa9b175c3a2348f84c502c
  | 5 => 0x7fffdfb9fffeff7fffbfbfeefffffd7d7fbfc7b9795cef6abfbd9dee4fffad556bfed82887fabf775d3a3f4cfc5cf53cfdef27f979f6ff6ee78d9fbe8ff3ff5969ee002801f2bf6645081f0c8c50f51869ae00280150af6205081d0c0c50a51077f7dfb1feeefb5fffbfabeaffefdc6d63f6d82086eabb575d3a2b48fc4cd42c63b6c0200048ab421d3809484c4c84041c89079b79556468a385dca707b3ad5394c13fd5fee670dde3c7aab2b7a3dee9948127d5784460c8a3c588b207a38ec11481079178446048a38588a207a38c410481048110406048210188a0052284000481048110406048210188a0052284001481059150406048238188a207a28440
  | 6 => 0xffffe17b41fbff6e5fb8dfdfcffcf75eebfef86e87fbbff75d7a7f5dfc5cf7beebfef86e87fbbff75d7a7f5dfc5cf7be8bfab04e0443a2f651686c55a45896826bfed82a87fbbf775d3a7f4dfc5cf53e0bfa900a0443a27651286c45a45894026bfed82a86ebbb775d3a6f4dfc5cd42e0bfa900a0443a27651286c45a45894027fbfc7bb795def6abfbdddef4fffad57ebfef86e87fbbff75d7a7f5dfc5cf7be8bfab04e0443a2f651686c55a45896826bbec02a0159af621d385d4d4c5ca5160bba800a0041a26211284c45045884026bbe802a0151af6215285d4d0c58a5126bbec02a0049ab621d384d4d4c5c84060bba800a0041a26211284c4504588402
  | 7 => 0xeffff4ef155beffe7d79fdfded7eb7969ffbb5df5443e2fe73e9ecf7a7fa96c28ffbb4cf1443e2fe7169ecf5a57a96828ffbb4cf1443e2fe7169ecf5a57a9682ffffb5ff55f3fffe77e9ffffaffaf7daeffffcef96ebfbff7d7beffdfd7ed6ae8ffbb4cf1553e6fe7169fcf5a57ab7929ffbb7df7c47e2fef3edecf7a7fb9ec3effffcef97fbffff7d7bfffdfd7ef7be9ffbbfdffee7f2fff3efeef7b7fbdeeb9ffbb7df7c47e2fef3edecf7a7fb9ec39ffbb7df7c47e2fef3edecf7a7fb9ec38ffbb4cf1443e2fe7169ecf5a57a96827fffdfbbffffff7fffbfffeffffffd7f7fbfc7bb795def6abfbdddef4fffad57fffff97bc7fbff7f5fbaffdffffcf77e
  | 8 => 0xfffff7ff7d5feffefffdfdffefffbfd7effffcef97fbffff7d7bfffdfd7ef7beeffff4ef155beffe7d79fdfded7eb796fffffffffeeffbffffffefffffffdeef9ffbb7df7c47e2fef3edecf7a7fb9ec38ffbb4cf1443e2fe7169ecf5a57a96828ffbb4cf1443e2fe7169ecf5a57a9682fffffdffd7fbffff7ffbfffffffef7fefffff5ff555beffe7ff9fdffeffeb7d6effffcef97fbffff7d7bfffdfd7ef7be
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288080000010404000000420e000000210500000010818000000840800000042020000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x508080000028400000001220e00000091030000004881000000244040000010202000000810000000030838000001840c000000c204000000610100000030800000001441c000000a20c0000005102
  | 2 => 0x908100000044408000001c20e000000e105000000708100000038404000001c200000000d10700000068828000003440c000001a204000000d1010000005083800000284140000014206000000a102
  | 3 => 0x488810000023441c000011a204000008d10100000460838000023040800000a2204000004d107000002688100000134404000009820e000004c10200000248838000012440800000922020000048101
  | 4 => 0xc049008000600881c0003004404000180220100004469008000213081c0001098404000084820100004089010000203481c000101a404000080d20100004049008000201481c000100a40400000d1102
  | 5 => 0x14069010000a034804000500c40e000280620200014031008000a01481c000500a404000280220700014011010000a008804000480c406000188d2010000c2410080006044808000301a404000180d201
  | 6 => 0x1c031008000e01481c000700a40400038022070001c011010000e008804000689840400034482010001a049018000d024804000680a40e000340520200014261038000a1308080005022404000280d207
  | 7 => 0x22241008001103881c0008814402000440820200022029010000e13081c000709840400038482010001c089010000e02881c0007014404000380a2010001c049018000e024804000700c40e0003806202
  | 8 => 0x242610100012120804000901c404000480d20700024069010001203480400090144040004809203000240490080012018808000900a40e000480520200024011010001123081c000889840e000444c202
  | 9 => 0x118261038008c130808002a81c404001500d202000a8011010005103881c002811a4020014009201000a0011038004d02480c000b022404000580d2020002c0290100015130808000a824404000540e202
  | 10 => 0x1a204901800d102480400688104020034404201001a024903800d001881c006800440e00340022010012206900800910188040048808402002404d201001200290080090008804004681a4020023409203
  | 11 => 0xb01a0298385805034c1c2a6809260e152304c3070a898461838544c038c1c2a2601460e0045002202001aa04101000d4124808006a00c4040035005202001a801101000d11308080068890402003440a201
  | 12 => 0x8c82a2618136415130c09aa0889860e1a0544c3020d01a0298106805034c083226118604191300a302
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 138 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 138 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 138 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 138 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 138
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 8 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 8 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 4 => 120
  | 5 => 751
  | 6 => 848
  | 7 => 80
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6d2aaa3b6c3f9c0e6c07786b6bfb8d036b1651d769df04e568c855c268ac7e9a657551da625baba75fa26f285f79f8e65d99928b5ce6f1ea5607720c551f5dcd5473abf151d2197a505068db4d0e9ec54addc81a4918fda44809878f46528fa844e4fa8b43f4788141c37116418afad1417f620b41093eea40269042401a17b03fdaf4613f121aa33d10b56f34eb547934d3516433d5c35f315209702cc70de72c82fedc2b3cad5528c870c121984ab021543ba51ed0ec531d1ee72e17cc67e717b8922714a0823813bcb88412598b531226f1f41209994a0ed9da8a0d924c2f0c7b017e0c30047d0bc593460b6539f3081fcb7f07bed5db072ac81c04726105
  | 4, 1 => 0xfdf74d95fd7c20f8f890fd2df71c1fb8f2395db1f1bd8ce1ead83db1e5373db4e3f51326e30fd7fadfc6e346dd4e27f1dd469464dbefa989dbc422f3dbb9a824d5350e1fd4299af5d3b7ff70d223ce6ecfbd0b83c871192ac82d0a1fc2eb58c4c22ddc25c1d50bcdc1d3b020c05c12b9be739604bd547012bb84ea5eb978e82eb8df3101b82508fcb6652c4bae039696ac245a0bab5faf8aa840e3e9a70f4536a47c84ffa030ec539f1afd4f994dc1c88ef9aa8c8d9762da8c93814987fabf0e7f5eabf27b02696f77d1f2507633c97e749ed2576ead9e236d97d6986d8a6ede
  | 5, 0 => 0x15e90e5315006c45149b505413b43cd7138cd82012ffa3bc11cb057e11c708960fdef4720f846cad0f83024a0ed06eee0ece390d0e6fb99f0d5bc0050d5b04170d50c4800cf00f310c7b017e0c546d680c3e571f0b3892100b332df90abd45050a0f965e09991dd1098f42580936892d0927fe57092155d008d625d6088febf00872d43c0828a3f508266e1407f489cb07c217600767ea5306a8f987066b584e05f61431052e452f05277ff005200d750505ac0c048774970463130a0443658c03b1fbac039f75d6031369a9029ce1c8028faffb02674ab302324d0801e6626801cb094301c933c401b2f5670174d069014c3e4700fde35f007f309900714944
  | 5, 1 => 0x2b8006ed2b4accd82a2da7e62a283d6d2a1f31f529cc1509296a8f2628c6ea71288eafaa2826a80726ee991e26d0f17125d8d19325514703254052642522956924df38f224ba83292437bc4023f3202a23ca9c3c2361e87c22b1d1f922922c3e226eeb2e2204c44621f45a2a21984ab0213703e920c6643c20abf882208638b420825d0620799649207356bf200b6e931f75324b1f44f8bc1f30cd321e3617f61dee0e0e1db8e4f11d22d1431cf7b2b01cd1f4261cbe7a8f1c951c351c6eb9dd1c644d821be873f81bd9dd801b79aca21b0b17371a9822e91a020f3b198b6cc9194282dc1906934b1876be2718130d9d176d1a561743435116958a7d15ebe9bd
  | 5, 2 => 0x40bb071a40a574874093328b402b06823ff88e843f73d7bc3f02575a3eb4cd513d73a4203d7357de3cc7f5ad3cc3153c3c4bc1a13c27a59e3be010cd3b6276d13b3669653ae2bf823a999afa3a3cc3523a2fca533a2893ac39f2dfe739ed67b839d4da2738d1757238891f6d38268ac9373156433708ddb6370274db3702208936e48b6736b27fdb367026423669ecdf365f552036491bc9363367183598fb23356a1f7535672b4b355700a434fad84034dfe7d7347e3798341e46cb33f5ada833dc19eb33cc3f7333ad818b329e9c5d30bb0adf30946cbb2fa3aae82f1cd9412eeecfef2edff5f72ecc433c2ebe6fbc2e6d58842d75d9d62ccd22f32c606ded
  | 5, 3 => 0x575c7ca95750d6a6571e209257135c2b56e46ee1567285df563363fa55ab437b5541e23053aa84c5532a860e5251ea18522ada57521e0565521c9f3b51d2197a51a07f9751637758514393a55105f26c50210b615001c24a4fb665d84f3926814e46c7344e02b8294dda5d8e4d7a93074c7085224bf38fa54bc1f5c24b8b49f64b59c9b94b26052c4addc81a4ab120374a69ae3e49c7a37049882485493de0d6492b48f848f210d747e8f5d947dbeeb3473aa58747030f3947021cc446f6967c46e0787a469a842b46652c9c464b98df45fb3d4e45c69a99458364cb451f835f44f8b451447e3a334260197a41dfd8da41dc56d2418c705440d2451d40bffa64
  | 5, 4 => 0x6a83a19969e831fb693b8dfc6930f84969218c4d6903f72b68dd695468a4b21368995a496850902c684cbbbd67b6888a67960d19664749b7662d5b166620fe0065f8df5265885721645a211163f3947c63cfe9736393f427634e02ac632687af62290c226227914d620f215b618e9df9618c9b386149838061482999613015bd60db801860af921060aa66dd609d36d26085257260562ce85f2d94275e9ba4e85db0f12a5daea61d5cc432525cb0adb55c6ed3295c4a824d5c355f1c5b6bc08a5b618fcb5b506f895b0d93ee5af23ac95a8daf50596ff04c590e04e258e9837c58af138f587e4f2458607a37585b208457eb5e9e57ba9a33578aa94f576cadce
  | 5, 5 => 0x848eb5d4843aa006836fca978358a577833bed628320163a83026e8d81d8a7a1810e070180f36c7580f1e61980c17326809952c7807bc02e803e68b5803395417f92a5d77f610bf47f0490cb7eb02b797e08c4707cf5a5ca7c5e6b137c3cebaf7af64b0a7aae18a07a9d365979b5517979814f047965f5df7921e6d478eff7ab775a898a76c9a00576c4e3b0766be95276338c57753b9a7b74e7b3ad74d9417374cf8ecb74736667745a1d4c73e3e869736e3bcf731cb7a372da72de71bd62e9717f742c7102ea0e70fd92c670a64feb706d17ca7039320c6febe1216fbb1cb66e6b2d656e467eba6c6813aa6c5a57e26c3f9c0e6bfb8d036b32b79c6aa136bb
  | 5, 6 => 0x9a8ea0979a5adca79a042abf9a04079699cca60d9947bc069922aaf898c78a3798223430981dc6cf98118de997bbcc0d9758892996e3458e96827d3f965063e2963a022b961ee4d4961059fe9510ff9c94d13655947de2869320dd0b927a98e59216894b91afbeaf9150897d914dbc4f91190dbe908a075e904fc3e790382b359029520f90272ac4901dfee98fe9987f8fce11e18e9150fb8deda8408d7bbfe18d63ac058cf370f98c525eb08c00ae9a8bcaad358bc92ece8bc4e4bd8b5ed4c58ae196c78a84beaf8a188a1a89435bcc887317ba876ec77987507bd386f4238786d0d81786ca24b9867aaaeb8625d26b85ae8a3884e2a9d784deacef84a918e8
  | 5, 7 => 0xacd16322acb672b9ac293817abfbfaf6abe0a1d1ab37d0f0aaa3f568aaa14098aa784450aa69b97aaa4ebbecaa3ab658aa0aff84a86ea4fda855f77ba840e3e9a8250cc1a811e870a7f372dea7bd9fc5a7b6af4ba7807e90a7592200a75198e9a6e1ec8da6d937d7a5f56052a5b4e54ca5acb89aa5998c27a55beaeea5238df3a51ef091a4fb6944a46c42cba465c66ca3c75d6ea3aac484a3a89f00a377da95a35d97cda338f4fea3378474a311f596a2ba8686a22cba6aa1ab8729a1a29feba04fab699f727d619f556c6b9f1afd4f9e3ec94c9dd9df9d9d5b2f019d3680569c6cc8549c5f80119c5784819c51bb599bb8ca959b5815469b2a75689afcd518
  | 5, 8 => 0xc4b18749c46bf84ec441d9a3c343b52fc32453a1c2e3b29cc2b2d727c2527b1cc246c480c237f705c16a9a81c106a272c0720a3dbfa8d6babef01c9fbed99a1bbebe137dbe5c6465be28b9a0bd815297bd59efadbce10f2cbc6bc17dbc01a829bbdc60bcbba6cb63bb9d0e75bb5f1143bb5367e9ba495db3ba19c11db9323770b89a16afb894faeab869d338b8246440b7f515ddb6ce89a8b5d2b89fb59f4ef4b51b0098b4bf9303b49e8bd4b475a08cb3d2ab73b3b94d18b3991a84b3172599b2ec62fcb24f041db15d4358b0db7bd1b0afb38ab078082cb024d68fafdc01e1afb1c033ae95e4fbae3c4c8bad801d70ad219b62ad1e975fad050c11ad02fd05
  | 5, 9 => 0xda315434d938a259d8d215c4d8b88207d84bcd3ed79ac257d782251fd77b56b2d6bb1898d670802cd64783e4d5f97056d5defc2bd5c8f209d5b2cc20d58cd5b1d57f5f1fd52dc9d5d4898dc3d3eb6ae0d3da8ca8d3424b6cd1f033cbd18f2efdd18869bed1010be7d0ec3d82cef72b78cee7578fcee1f164cedb4071cda3528dcd8b3eb1cd6cd7f3ccdf68d7ccd7bb29cc0c7d47cb861f37cb41bcf5cb3c0b74cb1005f9cb0926c5cacf1bceca9ac855ca7427ccca4c4a3dca206378c9ecd6b4c9680db1c8bca7a9c8b015cec8a9dcb6c82203a2c7e8c62bc7306b60c6488ac5c6422a67c5d3472ac5ac16b9c59580b1c53b7f37c527185fc50ee670c5005b9a
  | 5, 10 => 0xf074b18df057493ef02444c9ef716a64ef6c37d6ef05b96dee8b2d41ee480667edce78f3edc19cc4ed4a8adaed202820ec6281daec49f149eba1ca6beb453479eb1ce3d6eaf1a9c5ead83db1eaa6a3ceea528140e94e5c4ae8e43512e8ccd5fde85341b5e8350f02e8228ee2e7760af7e76c0105e6f90cb7e5976f36e566aacbe4dfeb5ae473f76be4573f56e3f51326e3baefc2e350d665e325a0a3e28d2174e1f32347e1971222e0e15743dfcb7d6ddfc8afd3dfc84e49df862169df7fb803df76458ddf608d8adf4833b3dedcfbf5de59fadede0a24bddc4747c0dbf50daddbe5567bdba67455db79e939db3158bcdac2b935da9b01cdda8102bfda37e794
  | 5, 11 => 0xffa306fdfee0d327fe4abf79fe124233fdf10253fd762996fd6128b9fd1fa3d6fcdb4a90fc39271cfc0494b6fbd5c3fffbc085abfb86e987fb3d7104fb2f3059fb1f598afa8da3f7fa0991fff9638287f942b389f9106514f7e0efd5f79d9723f7899262f76bfd40f6d08da2f66f575bf63293cdf62af3bff6206cfcf61f1670f5ec8849f5ca5689f54b46c6f505a971f4c51302f4a5b8a4f3560d0ef331db3ff2cfd183f264f123f25d9785f1427cb8f136c61cf12d6c49f11b6cf7
  | 6, 0 => 0x13b11dc41363f907131c6e0212fdde62126180b6123af76c11a87bf6119da0491144254210f4b270106528ee1027b18c1004c5970f7da6f80f4c24390ee5bedb0e6fb99f0d24b3f20ce8abc70cb634800c561fb10b850b6e0b764c320aa21fe809d668b509b9adfa097a4a21096564db087a1a470828a3f507dbcbfb07d9c0db075266e106f0f1b706e52eca06dfe51e06b123c206a8f98705f6143105df2421057e9222049ea6f704877497047e62480478e9c104385f0f0364ecc1036277710333347702f0b05a02e4baf20233049d01cfa72d01cb094301b26ae10132d8280126a0610125c7ff00cba435007f3099006f5d8a0069c2f5003e991f00321072
  | 6, 1 => 0x272155ef271b8cdd26ee991e2678c62d266fddbb2624b00a2610806425d63cb425c0595625becc0625b13a25252b00e1250ffd5d24e784b224df38f2245c1fa1244b6a6f23d4ee9f2367da4423507029229a05b42242e291223e252b21db81f3218f70e720e2c4f820de066620b3c4ed1ff71c061fae91271f8d22531f85bee21f7943ac1f440b941f413dfa1f187b5d1ed6192f1e89ea001e1caa541de717c71d074f3d1cca1f091b3654b11a9750881a3b475c1a20802a19229fec190c910618820d1618645886185aa4a3184aa3eb17d951ae173f70fa170f952d170150bb16d205551667b0ac15e90e5315d717be15a2b36b1587f3d914e8713113df45d6
  | 6, 2 => 0x3bd8ad633baa9b893b54773b3b2323dd3b1cb84339c470bf3992218438e32d6938bb41b038b258fa37a9e27a379d44f437458bc6372be3193702208936e48b6736dd5fbd36d24aa936491bc935ed44423598fb233579ddf43552a03b3521acde34ec4c89341e46cb33e48cf5338ea893334f56de33311b4b32ea097c3285b2c83254ee5d3205f6e631e0b1f631a7896431747cb93161a233312821a13123063930bced4930bb0adf303cbb7a2fbba5d12f960db92f84e3d82f1a65132ec777bf2e7b4c902e635e4d2e5f998a2d8972d52c3e9d1e2c3aa0362c1dd3f72a1f31f529482a392941d0ad291bf2a928c6ea712893b58427d10db127797a7d2734d150
  | 6, 3 => 0x4fca98444f81fb2f4e9e92c34e46c7344dedb2484dcf89534d5160534d464b3f4d1ee8554d0995b44d05059d4c036eb84bf38fa54bc1f5c24ad1656b4a69ae3e4a1aae0f4a14c1d14a06c6de49882485493ae585491c3e4a48f469bb482ecbe04812a18848087a174800e4de47c773d7479efc3b47720eb2473aa58746e0787a469382504637663b45da0d9e459719f4453b0fc144f333f6447e3a33443cc9814417351e43a2b92f4397a41b4392852d432a89d34217f9ad420c6f9e41eddffe41e73542411c077940bb071a40abd33840987d92403fac2b3fe952873fe4b40c3f50044a3f45c2973e7d57a73dfd25d83dbd03233d886c4f3c98b0a03c55bcea
  | 6, 4 => 0x62549c4d62444d1161e26ff86173f46a6156add1613d1af061058fa360af921060647e556018233d5fddb3505faceee55f64b1935f5df76e5f2cbd165ee243bd5ea6ea0c5e2d44775daea61d5dad12a85d4f9b265cd3b11a5c6136295c4f6f475c4a824d5c0bc2125c00f46b5b8b8db85b6d21055b5799675b0dd5935b0c6bb65af23ac95ad3e7825a05e89b594f543359424de458e9837c58cf22645880238a58382bd558125f2957e45c9257de37ca56e5a87d565bca4a560b8e79557bc0815533cd995514b1a65500820054c63e505460ff58539f24e3539a77fc5308add752cae56e52766c8951bfed29514393a5513f96bd512e26c75061c3b94fd2c694
  | 6, 5 => 0x78b2122d782ae721780c3fe677b11b86779bb78b77771e0c77672d35774cc4d276fea16076cd943976cd47f776b7757376844dbe75eb359475cd888d755d25c37541e8b074cf8ecb74ca0f3a7495d5a274736667736e3bcf734a64cc730736ba72ef1a7c72c39e1572992dc8728286c9726afc83715c19557120178b707425ea700c7a7c6fe29ae06fca165b6f7b988c6e91b9cd6e6c74886e35c4336e0274626dd827b16dd5ebe16cad04bf6c786deb6bc51b696b48f8ac6b392fd86a9818316a3a5be76a2d104069d9fec969a3a8ab6918f4266876c95a680c43ab675fbaff675ef472660fdd4d65391d6564d9f70664c21c6b6442a1d7643d037462da76a3
  | 6, 6 => 0x8ad257e08ab2d7c78aacc9ac8a9a66158a5d22a18a1913968a0eedd589fae07c89e23c65893b570b890747628894cc718890cf898886e08f8815d2e68800158a87a0b74d8770252687448e41874001fe873c609986dbab4a86d45e2e86ce3966867aaaeb85ddbac385ca753b85af3ff6854bcbe685103f6e846bc21d84626f3183b557a882dfdebd82b7d13e827b88098229e9cb81d8a7a181bae70a81666e2580af84da809495a0803395417fed3a597f51c5557f208ab27db9c4417da2cbc17ce8a08a7c4161ef7c0ee9f17b8a33297af370547a7bc29f7a5075e47a2e27067a2c35367a25a74f7a0732a779b551797989ff8d7973c5e67965f5df78f6c87a
  | 6, 7 => 0x9cc5ed7d9c0285239bab59dd9b8253549b8181669b5815469b1657099ab200559a38fa489a2baf6f9a09822999ea576f99df158b998819cd992a5d8398b94fda989b1e7e988a893f9854f92697f8b1b197ed9c9d97d3f9c396fcb1a296dc197396db4111969b028a96894b549682da46966df22f9624d69c95f3b27f95bb0cd99510ff9c94ffdee994f33dd793db5f9693c9f8a29394be8d937708e29364dcb192a314359243739591ca783f91449de991344ead91190dbe9100ca9190a8715d900223528ff5913f8eff01728edbe21b8e4df90a8e32faa88e1cd6398de7ccf78d931f4f8d5483558d3925eb8c9d14448c3a44458b7a2e9f8b3a83e98af0f607
  | 6, 8 => 0xb295cbd0b27f981bb27685b9b2530105b1cfe059b1c7fe7eb167538fb143d5b6b11fa578b0927c74b083f19eafb1c033afaaa75faf0636a2ae108c4eacee8f2aaca9c5ddac7bc63cabfd0c58abe0a1d1abd26f88abc9fd53ab8c90d0ab4693cdab2a1b6fa91c36d2a915a8eba8f73443a8c7de95a863c782a855f77ba8538d4ea811e870a80f9c93a6a11d22a6671fa8a64c2b2ba5bd95d5a5998c27a57d5590a5744f5aa4bf2dbda385d73ea36c22a3a2e3efc0a2dae86ba278d1e8a25da524a22b74d9a1df1c18a182a0e7a15afe1fa13f71f3a05f71aaa04c1af19f556c6b9eba17f79e3ebea89e3decba9e34b2479dcc26729d4d84959ceef4f29cc8294d
  | 6, 9 => 0xc40e6004c3e33f73c390718ec343b52fc2e73384c2cb6132c2586ce4c23c2dd8c2382f7fc1f41630bff0cc2dbfd35798bfb6f6dcbf9872f9bf7ea6d7bf6f00e4bf68a390bedfffedbed99a1bbea4a5dbbe28b9a0bdfd2969bdef030ebdcbe3b7bda548f0bd815297bd251721bcd7ce93bcc9bab0bc33e2a3bc292787bbbe5038bb3297babb2a45e1badf1830ba9900acb9e42a9db9c6b597b98a67b1b8eae218b8e3fac3b88be319b869d338b8614d35b82b58a7b7891683b7546ddab7490692b72f5dfcb6e05ff4b68b2de1b5d4c36cb54c5eb8b54616b4b4ba76d7b469a8f1b433abd2b3d2ab73b3cecd3db3ca7d13b3835cf1b3782489b34e9b6eb2bfa0e4
  | 6, 10 => 0xdb3158bcdad0a36ddac27124dabd5b6fdaa1552ada7e296ada75633fda369569d9a99b82d94d1d2dd8ebca5fd8b7097fd8af5c84d7cd72bfd79ac257d763f4e3d7438eead6ff9e2fd6ef2285d68e9086d670802cd62a39d2d61a862cd61a6303d6109125d5ff6e55d59772fbd588e825d5485d73d4fa1451d4d1f24ed4898dc3d44332dbd3a2f425d2f9a0fbd2c26945d1bd88abd0ea40cfd06a0f00d046503fd007b445cf9fb8ebcf4f7346ce98a67bcdbd0728cd5ffa9ccbb36a25cb97c7e3cb41bcf5cb3c7da0cafe8851ca7254f0c9f44d01c9c310d1c91bb10bc8ebed92c8da590bc7a95176c5e289c7c58b0426c5792eecc55df3cbc4e3b41bc4ccf8ad
  | 6, 11 => 0xea7bb762ea341a64ea229956ea19cebfe9cf19cce9a439d1e96aa307e8ff5c1be8e95012e8ae7c24e89a9d0fe8598d09e84f6f5ee7eb18aae7e203b9e76c0105e702f8ffe6f90cb7e697f23de68e9fbde68014e7e639082ee6076124e57b2f7de5562d05e4c6498de4c4c508e4c11c28e473f76be43c6054e3fde581e3717f1ae353e9f8e30d2866e2ef9344e2beced9e2ba7eafe26fd762e1afa280e1a40300e1668755e1178fdee1109f64e0f11daae0b8001ae0a651b7e09d3f39e07e8ddfe000b585dff5bd3fdfe6d4c4dea9a9ddde34b256de0bbfdcddba8cdbdccd0db7dcc612bcdcbb4d04dc91748ddc357dcadbe5567bdbde90c6db6bc7d8db464f8a
  | 6, 12 => 0xfa87c97ffa3c4773f9ee89edf99390e4f9081f11f902c6d3f8fd09fdf8f76a99f8b3126df8315453f82898d8f7dbef2ef71cd9e1f6ceca6af6368de1f619f767f600fa70f5f78316f5c4b58df5932c62f55b68d3f54b46c6f53650d5f4fd18b4f4e4ed03f4d28b63f4802ea5f42a2ecdf3a9838af352e0f5f345ad64f331db3ff2a19f82f29f6f4bf280732af27107eff264f123f247c8e2f1ee04caf1c3c351f1aa7812f1315c05f128311bf0bd096ff0748ab8f05409f8f02841b1efc232fcef2ca8b8eec35934ee74f0b1ee6ea873ee48934bed02911cecc60ef7eca6145dec954a8cec49f149ec465315ec30c23eec29f245ec1518bdeb3589f3eb23e43f
  | 6, 13 => 0xffebdbabffd77623ffbd4d82ffb040acff735cb1ff5a109cfe939427fe588e14fd8c7b3bfd434920fd3687a6fd1dd717fc9da548fc79e687fb1f598afaa36bc1
  | 7, 0 => 0xb784ce0db630039ab4ba76d7af3e3c54a91c36d2a15afe1f9d53765d97f8b1b1924373958b3a83e989e23c658894cc71878b2faf874001fe83b557a8809495a080339541790aafab782ae72172f3bb2a7168fba86e4005e66d3e7d0e68342f64680c43ab6699e416638fd5ea623b0b775d95387b5b5799675aaee2d8589b2e135751dfd55460ff584a1aae0f47545a224557b248412af9083f50044a37a9e27a3396378c3161a233312306393076c9fa2fc05f852ea536df2e7b4c902c3e9d1e2c0dd8b32bbee13c2b8da6e42861de392515b7881f7943ac1a4b0dc3186458861667b0ac15e90e5314174b8812a4ebf3123af76c09a0405806b9eab5035ce7b2
  | 7, 1 => 0xfd1dd717fc9da548f35f61fff162ba25f1486e80ed3600e5e1a40300dcc612bcdad0a36dd818e090d798aec1d4898dc3c6e8b34dc2586ce4c1f41630c1337531
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc648e1ca2004f50a22c55c5725496a0bec188c51aa381c496b1c3a78865675b7fa84f74ad8a654f55ba557273ae7d98bda5be531196b066c0c5004fa4657866
  | 4, 1 => 0xc5bba1bf00acc6431c7d1ca60ca75e1198c505bc276667057faf6f877f0599881cb9bf68114f1a665572c273666566a065a7986588c76622
  | 5, 0 => 0x9b0065430b0c584c1c1e11215570091108a214056a4c48655b09a01e56051113082b4fa81322b305650c110b137b652613730000a84c051e4765077f2a309d1a
  | 5, 1 => 0x11076a692c098b650892051a180830000c11568813651c1e18116555a265364ea8180365430c5ac51f87124c1ea6110c4465585e561e18304b0c564ca94327
  | 5, 2 => 0x23448f29051c17876500059f0148a22929186a4f05140b131cbe011e73a2c552a81e6512bf0988b31e114c224b009d5fb6670d0c2e431129811c271fbf0c3029
  | 5, 3 => 0x88244898c5651c65272113130c44be3053a2b8aa111aa2871c1c6c116592623c13081a09890b1f0c91940b00641f5d1c050b13481900a200a2455509c51c654b
  | 5, 4 => 0x7a56111a0818598816a84344291c0157a2a277133c141c1848654a051a65294265652405651e12430b8448260949110c1e297e831f0c18651e1e4a650808a81a
  | 5, 5 => 0xc56565431a24271a241a4a430b054cb81f5b444f76000c2605481a511e410b1e3c1e1e091e3006bf09a27618258a134a0500186511131818a2004c2d641c095e
  | 5, 6 => 0x9481a1a6a1e1cbf55810811a218115500134c2043051c441809006e9e8527298613a856296cbf0d0d7311af116fbe016a566500111135011c1ca8be586c5609
  | 5, 7 => 0x224b9a7d4d82291467430ea90c56101a24035029654c054b001800906a0ab51e114c1111650c18181a0065270c274b2c652a651c09c5a2b7133c486a165c6513
  | 5, 8 => 0xd186513658a130c1124161c001c7929009c8da26795a96514481211a771090818651ea211130c6511231c2d22014413a2654c132aa227001105110c881e05
  | 5, 9 => 0xc6b130b651cc50c00140809a21c1e4312430214560ca20b11444a5b0665292965111c114c0b2a1a24111e1c11010c13092a7524051e13a21e1a1e484b0d1314
  | 5, 10 => 0x18054348351129181e00680665a26abe98a91a4f48606500a91c1114809b13130509011c651e2408a8306514139aab56240c1c1c11672a6d7cb2bf9358091e29
  | 5, 11 => 0x87748c65961c29650b2c640f1c65654301181a0523050c8150634c08486513be09430013bf2256b41100096105180b
  | 6, 0 => 0x3014213240d091c090b1e0b061f4a011f28003e0609091309291a00092b140901280d09030065141a5800090105080025094e0931001309a800180300090011
  | 6, 1 => 0x1400013e2843090d08070d24001f00060307a2001aa90d0500a23007040c0d3b00016504094413000b3e13000d2658050809000014a21a090009013b00141312
  | 6, 2 => 0x121c090d0f1d130007140912092824350006090d00050006080565230500a808080809040d0046371e2e6c18000d6523002913140d09001a001c09282331462d
  | 6, 3 => 0x9091f1c1a00292d0c0d335601140d230000561f09584a652300284c1a080005110b1e4e0b0400140d002d090000121300132309011a0b0f0d4a00970d486a05
  | 6, 4 => 0x1e14050843001c07281e1e001e2d4e110012a9131c423b090d56120b1200090d2d0d0009650d13000909a9090900000d1a01070028006558001e0d090708a2
  | 6, 5 => 0x939236a06a23129040d00140903040923091e44052500076c044401096c3d3007260d00000035a8000b073000560943003a0d2305292e1c094201001f000800
  | 6, 6 => 0xf0009030309562f0d1a0d09124b1e09130009080901a917000d0001001b05104c0913001c2300970a070008001e03122905031f00650d0d0d0d1a12a2001f
  | 6, 7 => 0x12002d460d1409091f000b000d1a00a2114e18092b2329090000050900091e6520120c4400041865000d00001e300b460b000b4e1e850909002400a96c00341f
  | 6, 8 => 0x1c312900140b0d00000009000565000b1e420909001f3009003f0d0700a2100b03002aa200070a0d0106240000140d03132d233214a92d650765121f05130b00
  | 6, 9 => 0xa8054465032409850b0903090928000911231f001a060317132d58090d6c00000b2d563b1a00011f092865a207121f4309000000430440001e2d180924004a1e
  | 6, 10 => 0x3150000000600010d1f4c060d001c1a31004c4314180101280b00090c1f2902009718130b0042001a00a9006a00091e2a0500289700001800a26c0001001e0d
  | 6, 11 => 0x36091a011fa900004c65a92da208002400094c26091a0000180d000b091a2944a808181801181e0029290d651409000413092409461c6a38002d0d11001f1205
  | 6, 12 => 0x1e65000000000526004c0918000d1a3c4a56001e0b000d1e0d2d120009a900050900241400090c0d141230061c09001d13010d00006a1309130513092023002d
  | 6, 13 => 0x9586a0429120d23240d0d000d000101
  | 7, 0 => 0x7010700070109000d01070d070901000700010000070d0007010d090012000d0100000101000d090d000100000000000000070900000d090901000900000009
  | 7, 1 => 0xd09090100000001000d0200090007
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 6 s ws hint
  | 1 => checkCutEntry dom_348 roots_348 7 s ws hint
  | 2 => checkCutEntry dom_349 roots_349 8 s ws hint
  | 3 => checkCutEntry dom_351 roots_351 6 s ws hint
  | 4 => checkCutEntry dom_389 roots_389 5 s ws hint
  | 5 => checkCutEntry dom_406 roots_406 5 s ws hint
  | 6 => checkCutEntry dom_410 roots_410 5 s ws hint
  | 7 => checkCutEntry dom_417 roots_417 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_420 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_348 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_349 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_351 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_406 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_410 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_417 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_420 goalM u ys) : RunD dom_420 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_420 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 75 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 75 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 394 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 394 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 (range_split z5_360 z5_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 408 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 420 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192)))) (range_split (range_split (range_split z6_216 z6_240) (range_split z6_264 z6_288)) (range_split (range_split z6_312 z6_336) (range_split z6_360 (range_split z6_384 z6_408)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 62 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 62 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_420.map (· &&& dom_420)).sublists.all
  (rootCheck dom_420 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_420 roots_420 goal_420 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_420

theorem low_420 : Lower dom_420 roots_420 goal_420 9 := S_420.noCircuit

def dom_421 : Nat := 0xffffffffffffffff
def goal_421 : Nat := 0x37ff77ff32fa66aa
def roots_421 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_421 : Lower dom_421 roots_421 goal_421 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_420

def target (x : Fin 6 → Bool) : Bool := (4035075729102890666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_421.testBit r.val = true →
    roots_421.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_421.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_421, Avail mask256 roots_421 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_421 hfan 0 roots_421 roots_421 rfl hsup0
  set out := (execN C.gates roots_421).getD C.output 0
  have hout : out &&& dom_421 = goal_421 &&& dom_421 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_421.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_421 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_421 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_421).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_421)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_421).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_421 &&& mask256 = dom_421 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_421 = goal_421 &&& dom_421 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_421, hd63, hout]
  have hncT : ¬ IsConst dom_421 goal_421 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_421 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_421 roots_421 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_421, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_421 roots_421 0 roots_421 from rfl) hwsD
  have hL := low_421 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126736__k10_aux

theorem PEqualNP.Outside.V_meta_126736__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035075729102890666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035075729102890666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126736__k10_aux.upper, PEqualNP.Outside.V_meta_126736__k10_aux.lower⟩
