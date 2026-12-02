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
namespace PEqualNP.Outside.V_meta_127024__k11_aux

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

def dom_29 : Nat := 0x5000500050005
def goal_29 : Nat := 0x5000100040000
def roots_29 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_29
def pairsG : List (Nat × Nat) := [(0, 32), (2, 18), (34, 50), (16, 48), (16, 18), (34, 32), (0, 18), (2, 50), (0, 48), (16, 50), (34, 18), (2, 32), (34, 48), (16, 32), (0, 50), (2, 48)]
def r1sG : List Nat := [0x0, 0x2, 0x22, 0x10, 0x10, 0x22, 0x0, 0x2, 0x0, 0x10, 0x22, 0x2, 0x22, 0x10, 0x0, 0x2]
def r2sG : List Nat := [0x20, 0x12, 0x32, 0x30, 0x12, 0x20, 0x12, 0x32, 0x30, 0x32, 0x12, 0x20, 0x30, 0x20, 0x32, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020]
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9d91fdab639ee085
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0000000140000001400020002000200021000100010001
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x142422189ca66359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbadd7de46d6b929
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 51 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_29.map (· &&& dom_29)).sublists.all
  (rootCheck dom_29 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_29 roots_29 goal_29 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 4 := S_29.noCircuit

def dom_30 : Nat := 0x505050505050505
def goal_30 : Nat := 0x505050104040400
def roots_30 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 2, 10)] (by decide +kernel) (by decide +kernel) low_29

def dom_39 : Nat := 0x50500000505
def goal_39 : Nat := 0x50100000400
def roots_39 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_39
def pairsG : List (Nat × Nat) := [(2, 10), (8, 40), (0, 32), (34, 42), (8, 10), (34, 32), (0, 10), (2, 42), (8, 42), (0, 40), (2, 32), (34, 10), (8, 32), (34, 40), (0, 42), (2, 40)]
def r1sG : List Nat := [0x2, 0x8, 0x0, 0x22, 0x8, 0x22, 0x0, 0x2, 0x8, 0x0, 0x2, 0x22, 0x8, 0x22, 0x0, 0x2]
def r2sG : List Nat := [0xa, 0x28, 0x20, 0x2a, 0xa, 0x20, 0xa, 0x2a, 0x2a, 0x28, 0x20, 0xa, 0x20, 0x28, 0x2a, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020]
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff0e8adf47202343
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000140000001402020000020210100000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28281112aca95356
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7aeebdb49d9b626
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 43 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_39.map (· &&& dom_39)).sublists.all
  (rootCheck dom_39 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_39 roots_39 goal_39 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 4 := S_39.noCircuit

def dom_98 : Nat := 0x200020002000200
def goal_98 : Nat := 0x200000000000200
def roots_98 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_98
def pairsG : List (Nat × Nat) := [(41, 57), (25, 57), (25, 9), (41, 9)]
def r1sG : List Nat := [0x29, 0x19, 0x19, 0x29]
def r2sG : List Nat := [0x39, 0x39, 0x9, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x191919090909, 0x292929090909]
def goalM : Nat := goal_98 &&& dom_98
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x49d415a825e81b291adc0042
  | 3, 0 => 0x25e81b291adc004203ed0a07
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000020000000200000000008000000080000000002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_98 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_98 == dom_98) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_98 goalM u ys) : RunD dom_98 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_98 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_98.map (· &&& dom_98)).sublists.all
  (rootCheck dom_98 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_98 roots_98 goal_98 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_98

theorem low_98 : Lower dom_98 roots_98 goal_98 4 := S_98.noCircuit

def dom_99 : Nat := 0x202020202020202
def goal_99 : Nat := 0x202000000000200
def roots_99 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_99 : Lower dom_99 roots_99 goal_99 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x200020002000200, 1, 9)] (by decide +kernel) (by decide +kernel) low_98

def dom_152 : Nat := 0xa0a0a0a0a0a0a0a
def goal_152 : Nat := 0xa0a000008080a00
def roots_152 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_152 : Lower dom_152 roots_152 goal_152 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 17, 19)] (by decide +kernel) (by decide +kernel) low_99

def dom_168 : Nat := 0xa0a0a0a
def goal_168 : Nat := 0x8080a00
def roots_168 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_168
def pairsG : List (Nat × Nat) := [(25, 27), (1, 9), (3, 11), (17, 19), (3, 19), (25, 9), (17, 27), (1, 19), (3, 27), (1, 11), (17, 9), (25, 19), (3, 9), (25, 11), (1, 27), (17, 11)]
def r1sG : List Nat := [0x19, 0x1, 0x3, 0x11, 0x3, 0x19, 0x11, 0x1, 0x3, 0x1, 0x11, 0x19, 0x3, 0x19, 0x1, 0x11]
def r2sG : List Nat := [0x1b, 0x9, 0xb, 0x13, 0x13, 0x9, 0x1b, 0x13, 0x1b, 0xb, 0x9, 0x13, 0x9, 0xb, 0x1b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919090909]
def goalM : Nat := goal_168 &&& dom_168
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb18eb4491827004d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000a000a0080808082020202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xac6928211114eeeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49d9f767ebdd1422
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_168 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_168 goalM u ys) : RunD dom_168 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_168 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_168.map (· &&& dom_168)).sublists.all
  (rootCheck dom_168 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_168 roots_168 goal_168 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_168

theorem low_168 : Lower dom_168 roots_168 goal_168 4 := S_168.noCircuit

def dom_221 : Nat := 0x300030003000300
def goal_221 : Nat := 0x300010000000200
def roots_221 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_221 : Lower dom_221 roots_221 goal_221 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x200020002000200, 8, 9)] (by decide +kernel) (by decide +kernel) low_98

def dom_225 : Nat := 0x30000000300
def goal_225 : Nat := 0x10000000200
def roots_225 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_225
def pairsG : List (Nat × Nat) := [(8, 40), (8, 9), (41, 40), (41, 9)]
def r1sG : List Nat := [0x8, 0x8, 0x29, 0x29]
def r2sG : List Nat := [0x28, 0x9, 0x28, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x292929090909, 0x292929282828]
def goalM : Nat := goal_225 &&& dom_225
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa57b69645b89e0d35b00c46d
  | 3, 0 => 0x82f73bdc5b89e0d35b00c46d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000000020000000200400000004000000000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 42 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_225 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_225 == dom_225) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_225 goalM u ys) : RunD dom_225 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_225 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_225.map (· &&& dom_225)).sublists.all
  (rootCheck dom_225 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_225 roots_225 goal_225 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_225

theorem low_225 : Lower dom_225 roots_225 goal_225 4 := S_225.noCircuit

def dom_230 : Nat := 0x300030003000300
def goal_230 : Nat := 0x300010000000200
def roots_230 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_230
def pairsG : List (Nat × Nat) := [(8, 40), (41, 57), (24, 56), (25, 57), (8, 9), (25, 9), (41, 40), (41, 9), (24, 57), (8, 56), (24, 40), (25, 56), (41, 56), (24, 9), (8, 57), (25, 40)]
def r1sG : List Nat := [0x8, 0x29, 0x18, 0x19, 0x8, 0x19, 0x29, 0x29, 0x18, 0x8, 0x18, 0x19, 0x29, 0x18, 0x8, 0x19]
def r2sG : List Nat := [0x28, 0x39, 0x38, 0x39, 0x9, 0x9, 0x28, 0x9, 0x39, 0x38, 0x28, 0x38, 0x38, 0x9, 0x39, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919090909, 0x292929090909, 0x292929282828]
def goalM : Nat := goal_230 &&& dom_230
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd174aa43
  | 4, 0 => 0xc3cd664420ad25aa
  | 5, 0 => 0x5b368140
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1613
  | 4, 0 => 0xd03ad04
  | 5, 0 => 0x15a3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000000000300010003000100c0000000c0000020002000200020000008000000080000000003000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x10c2ef3dad2c98ea10c2ef3d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf4fdf4f5b0e61ba20b020b0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6102c20000080008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 6 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 0 = true)
def wireS (i : Nat) := if i < 6 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 6
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 3 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 3 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 3 => 6
  | 4 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc307ba43b98d603ab2d21cd561be84175b3681403ae4ae44
  | 4, 0 => 0xf9825273f9279f13e2fe54d9980d92a46576874a5ebb43e55b3681405a70d53f50f67b364a3b37d144478b051cfa90eb00c4e3a7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1b70a
  | 4, 0 => 0x2480040010
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_98 roots_98 4 s ws hint
  | 1 => checkCutEntry dom_221 roots_221 5 s ws hint
  | 2 => checkCutEntry dom_225 roots_225 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_230 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_230 goalM u ys) : RunD dom_230 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_230 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_230.map (· &&& dom_230)).sublists.all
  (rootCheck dom_230 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_230 roots_230 goal_230 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_230

theorem low_230 : Lower dom_230 roots_230 goal_230 6 := S_230.noCircuit

def dom_231 : Nat := 0x303030303030303
def goal_231 : Nat := 0x303010100000200
def roots_231 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_231 : Lower dom_231 roots_231 goal_231 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 1, 9)] (by decide +kernel) (by decide +kernel) low_230

def dom_234 : Nat := 0x30300000303
def goal_234 : Nat := 0x10100000200
def roots_234 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_234 : Lower dom_234 roots_234 goal_234 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30000000300, 1, 9)] (by decide +kernel) (by decide +kernel) low_225

def dom_331 : Nat := 0xf000f000f000f
def goal_331 : Nat := 0xf0001000c0000
def roots_331 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_331 : Lower dom_331 roots_331 goal_331 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 32, 33)] (by decide +kernel) (by decide +kernel) low_29

def dom_343 : Nat := 0xf000f000f000f00
def goal_343 : Nat := 0xf0005000c000e00
def roots_343 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_343 : Lower dom_343 roots_343 goal_343 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c00, 8, 10)] (by decide +kernel) (by decide +kernel) low_230

def dom_346 : Nat := 0xf0000000f00
def goal_346 : Nat := 0x50000000e00
def roots_346 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_346 : Lower dom_346 roots_346 goal_346 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c00, 8, 10)] (by decide +kernel) (by decide +kernel) low_225

def dom_356 : Nat := 0xf0f00000f0f
def goal_356 : Nat := 0x50100000e00
def roots_356 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_356 : Lower dom_356 roots_356 goal_356 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 8, 10)] (by decide +kernel) (by decide +kernel) low_234

def dom_361 : Nat := 0xf0f00000000
def goal_361 : Nat := 0x50100000000
def roots_361 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_361
def pairsG : List (Nat × Nat) := [(34, 42), (41, 40), (34, 32), (43, 42), (33, 32), (33, 40), (35, 42), (41, 42), (34, 40), (35, 32), (41, 32), (43, 40), (33, 42), (35, 40), (43, 32)]
def r1sG : List Nat := [0x22, 0x29, 0x22, 0x2b, 0x21, 0x21, 0x23, 0x29, 0x22, 0x23, 0x29, 0x2b, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x2a, 0x28, 0x20, 0x2a, 0x20, 0x28, 0x2a, 0x2a, 0x28, 0x20, 0x20, 0x28, 0x2a, 0x28, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121202020, 0x222222202020, 0x232323202020]
def goalM : Nat := goal_361 &&& dom_361
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2977382d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000c0c00000000a0a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1322b5a6fefa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7ac8648000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_361 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_361 goalM u ys) : RunD dom_361 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_361 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_361.map (· &&& dom_361)).sublists.all
  (rootCheck dom_361 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_361 roots_361 goal_361 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_361

theorem low_361 : Lower dom_361 roots_361 goal_361 4 := S_361.noCircuit

def dom_362 : Nat := 0xf0f00000f0f
def goal_362 : Nat := 0x50100000e00
def roots_362 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_362
def pairsG : List (Nat × Nat) := [(2, 10), (8, 40), (1, 9), (0, 32), (3, 11), (34, 42), (8, 10), (8, 9), (41, 40), (34, 32), (43, 11), (43, 42), (33, 32), (41, 9), (0, 9), (0, 10), (2, 11), (2, 42), (1, 11), (8, 11), (8, 42), (0, 40), (33, 40), (2, 32), (34, 10), (1, 32), (35, 11), (3, 9), (3, 10), (35, 42), (41, 11), (41, 42), (8, 32), (34, 40), (33, 9), (43, 10), (35, 32), (43, 9), (41, 32), (43, 40), (0, 42), (0, 11), (3, 42), (1, 10), (2, 9), (34, 11), (33, 11), (33, 42), (2, 40), (1, 40), (35, 10), (35, 9), (3, 32), (41, 10), (35, 40), (43, 32), (1, 42), (34, 9), (3, 40), (33, 10)]
def r1sG : List Nat := [0x2, 0x8, 0x1, 0x0, 0x3, 0x22, 0x8, 0x8, 0x29, 0x22, 0x2b, 0x2b, 0x21, 0x29, 0x0, 0x0, 0x2, 0x2, 0x1, 0x8, 0x8, 0x0, 0x21, 0x2, 0x22, 0x1, 0x23, 0x3, 0x3, 0x23, 0x29, 0x29, 0x8, 0x22, 0x21, 0x2b, 0x23, 0x2b, 0x29, 0x2b, 0x0, 0x0, 0x3, 0x1, 0x2, 0x22, 0x21, 0x21, 0x2, 0x1, 0x23, 0x23, 0x3, 0x29, 0x23, 0x2b, 0x1, 0x22, 0x3, 0x21]
def r2sG : List Nat := [0xa, 0x28, 0x9, 0x20, 0xb, 0x2a, 0xa, 0x9, 0x28, 0x20, 0xb, 0x2a, 0x20, 0x9, 0x9, 0xa, 0xb, 0x2a, 0xb, 0xb, 0x2a, 0x28, 0x28, 0x20, 0xa, 0x20, 0xb, 0x9, 0xa, 0x2a, 0xb, 0x2a, 0x20, 0x28, 0x9, 0xa, 0x20, 0x9, 0x20, 0x28, 0x2a, 0xb, 0x2a, 0xa, 0x9, 0xb, 0xb, 0x2a, 0x28, 0x28, 0xa, 0x9, 0x20, 0xa, 0x28, 0x20, 0x2a, 0x9, 0x28, 0xa]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x292929090909, 0x2b2b2b090909, 0x2b2b2b0a0a0a]
def goalM : Nat := goal_362 &&& dom_362
def NN : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 189
  | 5 => 349
  | 6 => 69
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe7227d639f24e20e
  | 3, 0 => 0xff94907eed1adc7de01e658dd1653d09c2748a2b9f7367169820ca3881f5123673d642d559157d9a4c6a64a4
  | 4, 0 => 0x61bba25f617bec0e5eb851bc5e71f0305d551ae85ac57fae562107ee557542f0543ad23e522f8d4851222c304dc8c8e44d6f6f7b4be293344995a148496b69f246ae9340458aeede43a4b92e4257f0363f5e83563e45801e3c94905638a14118387be11a35928251349b1f043338e50f331ce9c232b4e95431d2445831a6b9602ec86a462dd5f0672b7f6a2a2a9b2e6029d8eacb2999347a2893a83e274e1582271c141925ea5ba725e1517b23d02aae22a2cbff221f0d9d1aa281861a88a2db1980b51d1665f735165e8caa14dfb58d137e0b2a12b12152123fc531110502930f098f610e68df52077be00a0700992206b889dc0189a84d0015bdde000366a5
  | 4, 1 => 0xb83f9ae0b4d026c7b2beaf8bb1e0b1f5b138b1ccaf23e606ac8819f8a95adc3aa8b9ffb7a6a2f4d5a6139695a5a7b057a4ef2c62a3e09defa36bcfcea3634bf8a13f49719e7a91c19de260a39d4e49039d3878589bf0a8c19908bcb698d20b14986f4f4097ca76df97c0da6696e426ff94fdf14f93b77b52913747ad8d0691968c62fa898ac4637689a5593588e7ca3f87ed7150871459d983f5bc2c82e48b7e81baf9b1814e218680976e12808bf0f27c232f457af0fa6079d4da9e781e037b77eea4ee76e1f40975e8148e753337b7705e98ae6f6d54b26bb4c8ac6b54626b6b31e44f6af22dfe6a5191d8670bdc3064f88bb66341b49363125606624bbe63
  | 4, 2 => 0xfd79567afc93424ff98c906af59ed50ef54d3666f479879ff3db137df3480c4df0c3bdc0f07cdf8af0688bdaf05e7178eed6602bee96a9daee842412eb69b01ce96cb6b2e8d3a3d3e89d0792e7b6f367e7069d9ae632818fe443515ae25ccd98dff4f0e6dfd272cadf9d38b7dcc10cd7dc8804ebdba090a2da7a2744d9fa1143d9ba5af2d9a7d52ad4b58cb4d4239613d1b3c211d16d44c0d0ea6063d0bfd9ecd0965662cf042ab3cd94bcabcb977aa4cb364220ca7dc056ca612533c9a41671c97a0e64c868749ec7f401dbc589aa4fc470cdd0c2f9434cc28a9820c0003d52bcd77329bbe38b04bb7f43bdbb707255b8481eb6
  | 5, 0 => 0x3415b97133cc5f8833a74e3c33638ce331c1188c30ae9ff62ec92c142e3999bb2d65ac522c41e9242bf087cf2bd380a32b7f6a2a2b2caf882a4ecce9294679d828d03000273dee9c272dbba925b97b3425b6605e25848422245f9f8223dbaddc2323405522d4d2f522d1b297218c7e01213f86e81fbed01c1fac2b701f989caa1f63d2e71e86c1e91e19ffc11dd9a33c1ce4c9a41c433944184c2ce5171438e7156440da151693721336f24e127c9d47127691cb12619fb4123b9987101fd8170fa195b00eff5ef40e7470ad0e46f16d0acfdc880a5f43a609aa7301096215ba093db0d90905cf1408cd17f704807a62036fddfd02165b0101ab7438003a448a
  | 5, 1 => 0x615373f3612511fb60e7b1935f6d3e435f5585e45eb851bc5c4df4815c497e435aedc1945ab78a895a445fab59d6c956591c8a6157fc14c656559567562107ee5615df1654dc41ba54d9e16054d4001353fa517f5339cd635324ef7852edca63526825d051737def5150868751441c8c505198834f7ee5294dc8c8e44d7670b94d6b47e14d45e4874c48c3134b5faed74b59f56b4a2723f049c38b7348f2085948a8ae7046dbaee645ff9a95458aeede4364386f4241fb3a4144b906411e380c40cc51f440afcf8b3ee61c443e7ac6063e5d7e7b3ce057a93c7748cb3bd2b0b83a60d30a3821babf36dbee423668cce93549c29334f5b89234d6a13a349b1f04
  | 5, 2 => 0x8ac463768a15c28e89cb77e988f1236f88cfc30f88bf522488b16d1e8787778e877f22588605f72585d2e6078561533885289c1b836659548342666b823cda2f8219cc4180e5f31a802cc8f2800afced7f938d987d127ac27cd1474f7c7790dc7be073a87b78f21a7ac78a887a5f655a79d4da9e79595374791d674f768e99fc75e8148e75c4007b7431d4cc7414d48773e3033c73ba5f4772a2d37071fa5932712a436970d69bb3704c4d336fd92bda6e6617836d608b476d3d7d596d10310d6cd863ae6c09a4326b31e44f6af22dfe6ab73eb0669ca332664fccd766206b7465eb3ba0652de76b64f88bb664b0b0d6642dcc79636221be628e05b3624796c9
  | 5, 3 => 0xbc0e117bbbba077abbaed712bb251dffbae153cdba806a1eba27dbcbb8ddf5c7b801255cb755a61db74bca18b5d35b53b35ec65fb2282b14b1cc9ab0b1718c61afbf1107af726b0eaf4befaeaf345f6cae023d84ac7fd74aab23ee6aab1d2b14aaedab9ba9ea510ea9a1b2f2a883a296a847dcb7a652311ea648cf17a4bb1b42a401a6dfa3457e74a2da28369ea398819be9be3a9ae2460d9a961c269a6fa0c698fa8134988f4e3596e426ff96db6e2a9640dc2c94e74bd59481a82893e95b5893a753ae93758263936b8dcf9255c39d9175e23690bcc29090891646906f8ded901783778fdfebe78fdecc5a8f3bb4428e398fca8df9b6378b5da3988acdffef
  | 5, 4 => 0xecc369d3e9e5ed23e9bc0f6be9647404e7d24855e7171700e6ac684ee68a1b7ee5ad872fe4f7efcfe4ecdbaee34e8b26e1849c0cdea74287de343cceddbf7c72dd3f3984dcf7f813dbf6380fdbb10a08dba090a2da40a003d9cad458d979da33d8ce5af4d7928909d659bb62d5fcab52d5f4026ed5631008d50db820d2f5f96dd27c8c12d1adcc96d0ea6063d0965662d08b25fad01ba0e7cf91467fcf7ca57ccf51902ecf042ab3cec3a9f4ce723c3ecd9a3deccd7db054ccdd7444caafaa3bc9da378bc9caf39fc8e32d8ac83b1547c7ebbf2dc6a8e998c564511bc470cdd0c317b3ecc201fa57c1e67302c1205c6ac117b386c1095843c0003d52bd2d8a33
  | 5, 5 => 0xff5a694cfef0d3dafec23c0bfe985e53fd70518afd5f4a9ffb88b736fb43892ffac546c8fa89d617f9c92a96f911a608f84de09ff6bbb4f0f660eaf4f582f4bef4c5c2c4f3f0c90ff24e54b8f103e870f08d58f0f07cdf8aefa42b7aef23c5a6ef12f2c3eea72340ee5b75c9ee56291bee559582
  | 6, 0 => 0xd74945b8d27c8c12d137c5ded0ea6063cf80739ccec3a9f4cd7e5027c9d1f4ddc88d2ea9c5b2d623c1e67302bda03d2abd0b53afbc0e117bb9e75b0cb93bdbcdb1a546b7b132255eafbf1107ad0a241aa82f04c7a52bb4249d9b0b0c9c55d6769a7583e59806b06c8fdfebe78ba891ef859934fd85289c1b7b039cff73173914704c4d336cd863ae6a865e3d691eedf7642dcc79615373f357fc14c65749805054ecbb204f517d914d45e4874c77250b4b5faed743046dbc40cc51f43e5d7e7b3869959f36dbee4236835fef3549c29333dfd5cc33a74e3c33230c242e31570d2e281ed427492fbf2645d5321ecaff541d9b3dfd10dd2c4c0626fc0d01fa6d3c
  | 6, 1 => 0xf43f4e17f2ea1e20f08d58f0e987fe4bdbb10a08
  | 7, 0 => 0xb1a546b74d45e4873869959f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x486a52120f3
  | 3, 0 => 0x1a672030159a8d3015a8353012e424301a641e3d32138f4ad4120f401a6436301c283330141087301a68333
  | 4, 0 => 0x1a643b4e8034cd4e2d0069acac6a00d356827401a5e27168034d04e2900697cc48a00d35a1b1401b6b3e4a8028484e1d0069a0ac5a00d29ce8b401a6b27288034cd622d006999218a00d3568314
  | 4, 1 => 0xc4d0b0e802b50521d0069ad412200d341a2e401a643e488034d0482d0056a0c83a00d34242b401a5f2722803956a0c10069ad0d3a00d2dd38b401a6b2634802b505e1d0069a0b88a00ad410074
  | 4, 2 => 0x1a682722802b27341d0027342c3a00d35a6a0400c4c0b0e8034d85c35006b4e685a00d39ab27401a6b241a8034d6a08d0069c7593a00d359318401ceb50608034e34e2d0069a0c48a00acf93074
  | 4, 3 => 0x1a643e608034d0602d0069a1217200d3593a2401a6c504e8035dbac9d00564e603a00d36188d4009cc0b0e8034e4acc50056a0b43a00d35970d4015a5310e8034ae1a2d0069acc51200d3424244
  | 4, 4 => 0x1a538d168034d6a07d0069a1218a00d39eb2e401a6b301a802b3e501d006990b86a00acf9383401a643e4e8034d04e2d0069b09c6a00d392b27401a6b311a801f39621d006962345a00ad293874
  | 4, 5 => 0x1a73d6628034d0909d0069ad412a00e14180b401a6b361a802b4d621d0069acc4b200d32188d40159f27128034d090c10056a3412200acfd38740159f27388034d6a0d90069ac9c6a007ce53874
  | 4, 6 => 0x1a73d64e8034d6a0bd003e62843a00d35a524401ceb505a802b4d4e1d0056789c3a00d3593964d35a8271ea0385660350069909c6a00d35a820401a682016802b3e4e1900697ccd8a00ad415874
  | 4, 7 => 0x18eb270e8034d09081003e4e843a00d365398401a6b365c802b50481d006bcb593a00acdd387401c2848608034d6622100697ccd3a00d32e42e401a6b50648034d640350069b5598a00c7598874
  | 4, 8 => 0x1a6b272e802b50969100607c9c3a00e9a6820401a6b36628035be4e2d0069ad415200ad41707401a6c273080282e161d00694e685a00d32e431401a6b311c8034d64e210069ad40f200d36ab274
  | 4, 9 => 0x15a8310e8034d65a3500487cc43a00a0c4587401a6b3120802e564e610069ac98ca00d32e4274015970d0e802b3e4e1d0069ac9c7200d29cc0b400f938b0e8034d6a0990069a0b45a00d3813984
  | 4, 10 => 0x14138b0e8034d64e410069a1216a00d75a827401a6ad05c802b311a1d006995218a00ad4180740159d270e80384b90c5005090b83a00ac9cd03401a6427348034be72c50069949c5a00ad418014
  | 4, 11 => 0xac9c687401a65484e802848621d00567a9c3a00d355f27401a5f394e8034d69e9d0069ad393a00ac9ce1a4015a8270e8034c84e6100564e6c3a0090f93874
  | 5, 0 => 0xd35a6be4ebcab517cc574dcacf93af4d2f98a05d3598ae30ba6b2748616b407cc43a80d35a82b4acf98ae0eb59f270e056b3e4e903ae9ac9cd07501a6b4d629d34be709d74d68ef922e9acc4c075
  | 5, 1 => 0xd9a6b3e4eb5a03e4e1d6b3e5c9c3ae9c35988d5e1a5f3116ba70d6a0c14069ad353a69c759f31501a6b3c4e9a6b27301d74d67c9c2ae9ad41da75e3a6b3e4eba6b3e62997a69ac9cd2e9ad413a05
  | 5, 2 => 0xad418ae0eba6b3e4e997869ad4172e9c35a827501a6b374e9a6b3e623174b14e685af2ad45f275e9a5f2740ba6b507c917a69ac9cc2edd3598985e959f270ea034e3acc534d65c9cc2e9ad25f275
  | 5, 3 => 0xd35a23e62ba71d6a2c57869acf93abe629c5875e1a5f2716a02b31341d34e1a1218aebacf98a75d3598b030ba63be622d74e3acf93ad67cc5807501a6b50489ab4d67c9d74d6a1258aead2f938b5
  | 5, 4 => 0x1a6b505c959f304e1d4069a0b85a00d75939a4e1a6b5062b59f27341d7869a0c45ae9acf93955d359f2718ba6b507cb974d6629cc2edd3593985acf98a70eba58a7302d76d67c9c3a80d38eb274
  | 5, 5 => 0xd341f3116a034d67c9d34be62ac5a80d2f938b4e1a6b311aba6dd64e697869ad4182e9ad11f275d38eb514eba72d6a09d4069c0f93a00ac9cd074e5a6b2734ba6b304e61405662603a698ef938b5
  | 5, 6 => 0x1a68311695a8314e1d74d6a34172e9acf9a275e5a6b2730bc34d6a09d6b3e709c3ae97cd138b5e559f270eba6b527cc574e8ad413ae9ad4df315d3598a034a02e567c9d0069acb86a567c9cc075
  | 5, 7 => 0xd35a8be4eba5f2b4e2d74d66280c2e9a2f938b5acf98a00ea034d090b934d67cc46af0d3424315acf96270eba6b507cc174d64e609ae9acf93805d359f2e48a034d6a0c5006990f98a00ac9cc074
  | 5, 8 => 0x1a6b504e9a6b51a0c5406990f93a00d34138b4e559f3160ba6b467cc574d6a4f93ae9ad4df275d386b3134ba6b2740694069acc46a69ad4170d5d35a83e4ea034d6a0c10069ace93a69a0f938b5
  | 5, 9 => 0x1a6848629a6b2740616b3e4e803ae9ad21f315e15a8be62bcb6d67c9d6b3e62a43a80d359ea74d359f271aba6b53a0c574d67cc522edd359f245d2f98a416b59f32621d74d090f98ae9ad1df205
  | 5, 10 => 0xd34243e4eba6b51a09d6bd67c9c3ae9ad09f315e559f304ebcb4d6769d74deacf93ae9ad4242e5d35a8311aba6b467c9d74e1ac9cd2e9acf98a3501a6b271a9bf4d6a0b974be622c3ad67ced3875
  | 5, 11 => 0x1a68484e9a6b37629d70d67c9c3ae9ad21f275d7a6b3e4ebc2b517c9d74d6a09c5ae9bd5a8315acf94a70eba6b407cc577e9acf93ae9acf93815d359f2748ba6b505c1d74be4e905ad67cc93875
  | 5, 12 => 0xd35a84862bc2b51a0c57869acc4d2e9ad05f275d35aa3e62ba6b504e3577e9ad418ae982f938b5d35a83102ba6b3e4e1d74d6a0c522e9acf93a35d35a83e40ba5f27161d74e1ac9cc280e15a8304
  | 5, 13 => 0xe1a6b3130ba68315c2d75d6629cd2e9ad425ae5d396b2734ba6b407c9d74d6a0c43aedd2f988b5d38eb314eba5f2e4e2d4069ad4102567c9c3855d35a5be62ba6b427c9d70d6a0c43af4d345f275
  | 5, 14 => 0xd2f98a716ba6b504e1d76e97c9c5ae9acf9220501a6b3e4c9a72d64e61406962685a69ad2df275cb59f270eb598a7341d74e2acf93ae9ad424275e1a6b2734ba6b547c9d74be62c05ae9ad413a45
  | 5, 15 => 0x159f310e8034b1302d34d67cc4fae97cc138b5dda6b3e4eb598a7301d403e622c3a70d3593985e5a5f3116ba5f27342d78567c9c3ae9ad425b15d35a3b130ba6b315c356b477cc43af2d396b275
  | 5, 16 => 0x1aeb3e4e8034d694c534d662685ae9ad1d3985d2f939816b5a3be4e1d6b517cc52280ad417074d3424315cbc2b50621d4069ac9cd269ad29f315d35a8b134ba6b27305540694e685a74d35a8275
  | 5, 17 => 0x1a6b27309a6b51626140567c9c3a00d29cc0b4d359f273eb5a8be621d74c87cc53af3d35a82e5d3418a716a01f27161d3969acf93ae9acf98a55d2f9c2716a034d6a0b539697c9c5ae9ad425a75
  | 5, 18 => 0xe15a84b62ba6b27304979e9acf93ae9acf98a05015a8310e95a8be4e9174be62805af2d35a8315d35a82734ba6ebe709d74d67ac53ae9ad29f275d35a8a734ba5f2c4e2d74d67c9c9ad6a0f98875
  | 5, 19 => 0xacf938b0eba6fd67cc574d67cc98ae9ad413985ad41f270eba6b3e608179e9ad418ae9ad453985d35a2be62b5a8be4e1d74d66290d2e9acf93a55d3598981aa034d6949d34d6629c6ae9ac9cd0b5
  | 5, 20 => 0xbb59f270eba6b27303574d66290c2d67c9c3845acf98a40ebc34d67c9174be769c5ae9acf93a05015a8270e9a6b31341d74d090c53ae9ad41c275d2f93a016ba6b4c7c9d7969ad413ae9ac9cc0b5
  | 5, 21 => 0x567c9c3825d2f9c2e4eba6fd67c9d74d67cc93aebd35939a5e9a6b3134bcf4d6a09d74d6a0c502e9ad35f315d35a2be4eba6b27486974d6a1318ae9bb593985
  | 6, 0 => 0x34d67cc50069acc5398500034be622d00567cc53875d359f38629d8070d359f275e5a6b3e629db4d67cc5398601a6b477cc54069cb59f27501a6b314e694070d359f315d359f314e698069c35a831501a70d67c9d7a69acf98a76
  | 6, 1 => 0x1a6b3e62914000d35a8274d386b3e629d8069acf938b501a6b507c9d4069ad45f27500034d6a0c534d67ced8a76d359f314e818069ad41f31500034d67c9d0069ad45f31500034be4e2d0069ad1df27500034d6a0b90070d35a8315
  | 6, 2 => 0x1a6b3e629d406dd359f27501a5f314e2d4000d35989a401a6b3e62c14069ad418ae501d34d67c9d406dd359f31501a6b3e5c9d7869acf98a7601a6b3e4e1d74e5acf98a7601a6b3e62b94069acf93a4501a6b3e621d4069bb59f275
  | 6, 3 => 0x1a6b3e589d4000d359398401a6b50629d4000acf9387401a6b3e709d4072d359f275d359f314e2d8069acf93985d35a83e629db4d6a2f98a7600034d64e690000d359898401a6b3e609d4000acf9887401cb4d67cc54069acf939a5
  | 6, 4 => 0x34d67cc5387601a6b3e769d4069acf93a05d359f314e918069acf98a05
  | 7, 0 => 0x1a6b3e629d4069acf93a00d359f314
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x10100000f0f101000003031010000010100f00000f0f00f0000000f00e0000000e00a00000f0f0030000030300000000f0f00000000f0500000000f0000000000c0c00000000b0b00000000a0a0000000050500000000303
  | 1 => 0x5000000000040e0000040e40c0000040c40400000f0f40400000c0c40400000404404000004003030000030330300000300303000001013030000000030100000301300000003002020000020210f0000010f10300000103
  | 2 => 0xa0000000f0fa0000000a00a00000000008080000080850f0000050f50f0000000050500000f0f50500000d0d50500000505505000005005050000040450500000000504000005045040000040450000000f0050000000500
  | 3 => 0xc0c00000e0ec0c00000c0cc0c00000c00c0c00000404c0c00000000c0400000c04c0000000f00c0000000c00b0b00000b0bb0100000b01b0100000000a0f00000a0fa0f0000000fa0a00000f0fa0a00000a0aa0a00000000
  | 4 => 0xe0e00000e0ae0e00000e00e0e00000c0ce0e00000a0ae0e00000000e0c00000e0ce0a00000e0ae0000000e00d0d00000d0dd0d00000c0cd0d00000000d0c00000d0cd0c00000c0cd0000000d00c0f00000c0fc0c00000f0f
  | 5 => 0xf0a00000a0af0a00000000f0500000f05f0500000000f0400000f04f0400000404f0300000f00f0100000f01f0000000f0ff0000000f00f0000000e00f0000000c00f0000000a00f0000000500f0000000000e0e00000e0e
  | 6 => 0xf0f00000a00f0f00000808f0f00000505f0f00000500f0f00000404f0f0000000ff0f00000000f0e00000f0ef0e00000e0ef0e00000c0cf0c00000f0cf0c00000e0cf0c00000c0cf0c00000000f0a00000f0af0a00000f00
  | 7 => 0xf0f00000f00f0f00000e0ef0f00000c0cf0f00000c00f0f00000a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5131f011abfc0df1020b01023cc0ce00003010038c0caf5fff173fffd2fff5fff163fe7d23df5ffc163fc71235d5fdf153effd0df902cb05027cd0ce5131f011abfc0df001130100bbc0cb0000001001800c24111400188300115120f011a3cc0de5120c001a040014001130100bbc0cb1020b01023cc0ce
  | 1 => 0xf5ffc163fc7123565d34123d8302317133f031bbfc2ff611340219830231201300201830221200200201000220922cb45c27cf1ce820c045c05831c2820c345c078f1ca820c044c04031000200341c038e1ca0200041c01821c2922c844c2443104f5fff173fffd2ff902cb05027cd0ce
  | 2 => 0x5b31fe9dabfeddf0a000e8c0002d000a000e8c0002d004dc04b83c000c10f5fff173fffd2ffa4ce016254012207133f031bbfc2ff611370319bbc2fb201330301bbc2eb2002003011802e22013002018302212002002010002202013003019b02e32013002018302210000001001800c20000001001800c2
  | 3 => 0x7df3cba3f870e356dd34ba3d830e312cc20ba25000e202cd30ba25830e212cc20ba25000e2028130aa01830e2108000a900180cc208000a800000c00dfecffdfe7cfdde0a003e9c038edca0a000e8c0002d00ffffffeffe7ff3dffffffeffe7ff3ddffdffdfefffddfdfeccfcfe443d148ecc0fce4403d00
  | 4 => 0xffeecfeff443f34aece0fee5403f20efdf4fefdc33f31ffeecfeff443f34aece0fee5403f206fd34fafd832f31dfeccfcfe443d140a000e8c0002d006dd37bb3dbbcefb6dd34ba3d830e312cc20ba25000e206dd34bb3d9b0ef36dd34ba3d830e3108000a900180cc2fdfffbe3fe7de3d7df3fbb3fbfceff
  | 5 => 0xdfeccfcfe443d148ecc0fce4403d002a133ebc1bbefeb2a020eac1002f202a130ebc19b2fe32a130eac1832f218a0c0edc0583dc20a003e9c038edca5b31fe9dabfeddf0a000e9c0182dc20a000e8c0002d000a000e8c0002d000a000e8c0002d000a000e9c0182dc20a000e8c0002d00ffffcfeffc73f35
  | 6 => 0xaece0fee5403f20efce4fefd403f30aedf3ffe5fbffebaece0ffe5583fe2aedf0fee5c33f21ffffffeffe7ff3daece0fee5403f20ffffcffffdf3ff7ffffcfeffc73f35efdf4fefdc33f316fd34fbfd9b2ff36fd34fafd832f316fd34fafd832f312ec20fae5002f20dfeccfdfe5c3dd68ecc0fde4583dc2
  | 7 => 0xaece0ffe5583fe2ffffcfeffc73f35efdf4fefdc33f31aece0fee5403f20ffeecfeff443f34
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeff7aff5fedf7df6db10f70ae0738e4d300d302e0130aabc7a7d5f8df6dd090005102801208000000000000000a2c7a2c5d0de4d529810750a80728ca2c7a2c5d0de4d5a2c7a2c5d0de4d5a2c7a2c5d0de4d58246a08550d845120872244c0d649420872244c0d6494824080811008041208102408006084
  | 1 => 0x5438582a07209229248d08b11288619248d08b1128861b2cff2cfd1fecf5924ef08f51f8c719248d08b11288619248d08b11288616db10f70ae0738e6db10f70ae0738e4d300d302e0130a4d300d302e0130a6db10f70ae0738e64b10a6086061862081024080060844d300d302e0130a4d300d302e0130a
  | 2 => 0xa2c7a2c5d0de4d520872244c0d64940000000000000000006200440d0410df78ddbb3f29b6b5d385d3a2f21b2afffffffffffffffdf7efdbf7ff9f7bdf78ddbb3f29b6bdf78ddbb3f29b6bdf78ddbb3f29b6b5d385d3a2f21b2ad678d8ab1728963d678d8ab1728963f6fffaefd7fedf7d678d8ab1728963
  | 3 => 0xb2cff2cfd1fecf5924ef08f51f8c71924ef08f51f8c719248d08b11288611008500a0120820924ef08f51f8c71b2cff2cfd1fecf5924ef08f51f8c716db72f74eed779e6db72f74eed779e4d300d302e0130a29872754e8d769c090005102801208a2c7a2c5d0de4d520872244c0d6494000000000000000
  | 4 => 0xb2cff2cfd1fecf5b2cff2cfd1fecf5924ef08f51f8c71308f724ec1f6cb41008500a0120820b2cff2cfd1fecf5b2cff2cfd1fecf5b2cff2cfd1fecf5df7efdbf7ff9f7bdf7efdbf7ff9f7b5d385d3a2f21b2ad67ef8af57f8d73d67ef8af57f8d73d67ef8af57f8d739b4ef59f79f9e79b2cff2cfd1fecf5
  | 5 => 0x74bf7a6ec7f6db65438582a0720922fffffffffffffff5d385d3a2f21b2af6fffaefd7fedf7d678d8ab1728963fffffffffffffffffffffffffffffff6fffaefd7fedf7f6fffaefd7fedf7f6fffaefd7fedf7d67ef8af57f8d7374bf7a6ec7f6db6d678d8ab17289635438582a0720922b2cff2cfd1fecf5
  | 6 => 0x7dbf7f7eeff7fbe5d3e7d3e6ff1f3adf78ddbb3f29b6bdf78ddbb3f29b6bdf78ddbb3f29b6b5d385d3a2f21b2a5d385d3a2f21b2af6fffaefd7fedf7f6fffaefd7fedf7d67ef8af57f8d73f6fffaefd7fedf7f6fffaefd7fedf7d67ef8af57f8d735438582a0720922f6fffaefd7fedf7f6fffaefd7fedf7
  | 7 => 0xffffffffffffffffffffffffffffffdf7efdbf7ff9f7bdf7efdbf7ff9f7b7dbf7f7eeff7fbe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14204284043081861020c2021440c28810410104206084081080800040000600008000080000
  | 1 => 0x12440870818a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 117 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 117 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 117 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 117 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 117
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 7 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 7 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 4 => 133
  | 5 => 304
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x71fa593270142382700b5de66cd863ae6c8f20cc675e680163a69acc636221be631d561660a7d0035f92a9dc5e8aee2e5dac742c5d1e0a4a5c1bd7cc5baa901a57fc14c6565595675615df1650b5cad44f7ee5294f10df164db1b6cb4d98af794d45e4874b5faed74878cc00471526504704b1c945ff9a954144b90640cc51f43ee61c443e7ac6063dc29bc13dbe90523aa29641398d8fec3869959f36835fef322862e13149092e31234bad30ae9ff62caa0a6a299e771e28f9e39528e64cd927b8416e25b6605e25842ed11fbed01c1dd89a6c1afd7a0d184c2ce5156440da1397887410da11760ef3dbc6096215ba04a46635036fddfd031a416c0087f1f2
  | 4, 1 => 0xf31ea22bf2244a3aec401b2be9c0532ce88e87c6e6a50f98e33725b8dea74287de425343dcf997badc4f4dcedbe76ed8db8c3cf2db822290d8027e26d7a6e0f8d5310097d27c8c12d19d52bcd05f0e28cd7db054cd787868cc383d78caf623e2c9da378bc9caf39fc7e4bdefc654873dc41f73a4c3629738c1f468eec1e67302bda03d2abc0e117bbbba077abaa02910ba4ded87ba27dbcbb75bee90b68fd468b659f338b4fde8a3b4c7c789ae1cf464ae023d84ad181a06ad0a241aac1c07d4ab23ee6aaa31748ba6015668a547a1e9a24ab36299b8f896947e8d5291f893de8eea4b038acdffef84dca9ae8387b5fd8298d1a47d7ea9a4798aa87a73673d16
  | 4, 2 => 0xfea1bc42fdd4d26afb2ace22f9449872f4e98e85
  | 5, 0 => 0x31abe22a31234bad309c53543032bf5e2f44b32f2e87e9872e281ed42cc549202ca378612c64a3ca2bd6e1e52a310c4c2a1f516e299e771e29963470280408c127492fbf2726e2452645d53225d2b3d92562fa0f254474cd23e2532d220f18e1211c30d720cbd98520bb0d631ffdb92e1ffa52521ecaff541d0bc9291ce1b8781ccf93421bc0046c1aad4fb2195f53ee17c7297916fa92fd16f85c0215430286146a2af0126ce0d7124a935d11784a3f10f664f110dd2c4c10da11760f1612600f0604450ef6f69c0e39117a0df563af0d32c9f90cb9a9a50c6338000c0850be0b216a460a8783ff0626fc0d0519432f0440c65d03daa67c01e5c0630087f1f2
  | 5, 1 => 0x691eedf768362bda678aac9b66d99e8865229da7647432c963bed9b5630b47ab6296ece361b24b145f92a9dc5ede105f5e3aea2c5ca55b645c7fed435c54b47c5c44f80059e36e7e57c1508856e812a75691b518566b2f3854b71b2754429f0f53cc1dd552ae5db34f517d914ee28acd4e2ef8c34dba9dfb4c77250b4be9d4334a90ef5b470b275a461172ac456810c344fa7a6e44210217437313b143046dbc42e501a04140f2b2404d8c8a3ff7b12b3f1e02973e7283583e48a0903e117b7b3d8bd6e83c74379f398e2bcc38bce372389a21d13869959f36835fef35f87fbf35d02ed135beb3ea35a8286d35975c4b354ad50831ff5ffe31dd128431be0760
  | 5, 2 => 0x9eababa29d9b0b0c9d22fc659ce40a6e9c953d799c55d6769bb4d55c9a7583e59873770c9767c24396115cb393f2db8f92a9b83b920ca5df91ac57a49121787990ff41f58d6621cc8bc47fb489cf5cba88bebc24885f5a4088168c1988119c0d87a9c331870d6f52859934fd83b2ff4d82a31586828b735b81ff1f427f9b9ac27f0d0c707f0cf6c87dcf446a7dcd69537d3056f77cd008bc7bb5ed707b933f057b039cff79feec8f795081b17820c5ab77c21777768154b0755039b674f57c9274ef290173d51e3673354d257317391472cd7449716e02ec71310364712146e870f6971f708504506dc6c69e6dc177ea6b507a0a6abf4bda6a30a7e0694fc1fd
  | 5, 3 => 0xdba1d6c3db7f2580da36a3dbda1aea53d979469ad89e038fd7e71aebd74945b8d5869575d4933d0fd488251cd2db78a7d2ad075fd137c5ded0c4a485cf9ae2f8cf80739cccef61c3c9d1f4ddc81ba92bc7c183eec719e927c6c587dbc5f7eae7c3f20c0cc3c1b4a7c2b63a21c26cf6d0c24f7fb7c10799f2c086c120bda03d2abd0b53afbbe8559dbaa424b4ba08030cb9e75b0cb93bdbcdb7a4fc37b5c509bdb5725809b4f5a5f5b30f7045b22e5609b1c05956b1a546b7b132255eb091c11cae6ab84ead0a241aac2d095bac2b4b0aa8513b4ba82f04c7a7bbe36ea52bb424a45f8ce5a44c6d99a2c8ad4fa2795735a26f7b30a24270b4a0e8bad5a0960921
  | 5, 4 => 0xffff8ab3fe5aa366fe576409fda04e5ffcf8bf02fc9bfb57fc884d16fa39c378f9ad697af95cc292f89f6e5df7dd5abdf72c01d6f6dbc4dff62862cef429802cf425bc36f2ea1e20f2b30ef4f241aa18f14aad25f05b7468f03cf447ef2d621feefe5794eb233bcbea7e1a64ea1484f2e96f8bf7e89402a2e81c701ae7b7c78fe7abfe2ee7895647e6f0efb6e47731e0e3c31f75e37191b7e1ff75f7e1df6608e1cbb0abe14c13e6dfe973dcde0dcf38ddd6c00cdc9dd2d6dc420395dc279988
  | 6, 0 => 0xfed4e615f14aad25de0dcf38d7769b44c26cf6d0baa424b4b4f5a5f5a763cfeca45f8ce588bebc245e3aea2c54429f0f3ba8a7e8216ab5df1591878e126ce0d7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x298c0284a02982158408521293142639920299c9494c1100700a44e30402594129040530560400c1
  | 4, 1 => 0x32c01025c01000e4384001405014a82a520004a56c56003c25605ec30426580a8295c5000204a0c5
  | 4, 2 => 0xb4a520
  | 5, 0 => 0x80608409280040042e30000324a600440210a2000060800010405024200a4cc115e5010c6300a1
  | 5, 1 => 0x304a0100c003824124a209401014a22842200045109c12152008002095c22240670c40294a00a406
  | 5, 2 => 0x298c0900c0315e6018a9004a1118000044200485118a910402218052b0c17a406018c52100078445
  | 5, 3 => 0x28822601e53082010000284a10102508041315610002009400285660000028421480000940b21401
  | 5, 4 => 0x310c1284c048801080c4494c61184002c8830420118c00302f289c11000b
  | 6, 0 => 0x820084200884200002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 4 s ws hint
  | 1 => checkCutEntry dom_234 roots_234 5 s ws hint
  | 2 => checkCutEntry dom_346 roots_346 5 s ws hint
  | 3 => checkCutEntry dom_356 roots_356 6 s ws hint
  | 4 => checkCutEntry dom_361 roots_361 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_362 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_234 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_346 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_356 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_361 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_362 goalM u ys) : RunD dom_362 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_362 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 189 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 189 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 349 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 349 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split (range_split z5_168 z5_192) (range_split z5_216 z5_240)) (range_split (range_split z5_264 z5_288) (range_split z5_312 z5_336))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 3 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_362.map (· &&& dom_362)).sublists.all
  (rootCheck dom_362 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_362 roots_362 goal_362 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_362

theorem low_362 : Lower dom_362 roots_362 goal_362 8 := S_362.noCircuit

def dom_363 : Nat := 0xf0f0f0f0f0f0f0f
def goal_363 : Nat := 0xf0f05010c0c0e00
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_363 : Lower dom_363 roots_363 goal_363 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_362

def dom_367 : Nat := 0xf0f0f0f
def goal_367 : Nat := 0xc0c0e00
def roots_367 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_367 : Lower dom_367 roots_367 goal_367 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_168

def dom_370 : Nat := 0xf0f0f0f00000000
def goal_370 : Nat := 0xf0f050100000000
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_370 : Lower dom_370 roots_370 goal_370 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_361

def dom_371 : Nat := 0xf0f0f0f0f0f0f0f
def goal_371 : Nat := 0xf0f05010c0c0e00
def roots_371 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_371
def pairsG : List (Nat × Nat) := [(2, 10), (25, 27), (8, 40), (33, 49), (43, 59), (1, 9), (0, 32), (24, 26), (3, 11), (17, 19), (2, 18), (34, 50), (16, 48), (34, 42), (41, 57), (3, 19), (35, 51), (24, 56), (25, 57), (8, 10), (17, 49), (16, 18), (8, 9), (25, 9), (41, 40), (34, 32), (43, 11), (43, 42), (33, 32), (41, 9), (0, 9), (0, 18), (24, 58), (2, 19), (3, 51), (17, 27), (16, 49), (2, 50), (35, 59), (1, 19), (25, 59), (8, 26), (0, 10), (16, 26), (34, 51), (2, 11), (33, 57), (17, 51), (24, 57), (3, 27), (2, 42), (1, 11), (8, 56), (16, 56), (8, 11), (8, 42), (33, 51), (0, 48), (17, 57), (16, 19), (16, 50), (41, 59), (0, 40), (24, 27), (2, 26), (34, 58), (1, 49), (24, 40), (35, 19), (17, 18), (17, 9), (33, 40), (34, 18), (2, 32), (41, 49), (35, 50), (34, 10), (43, 27), (25, 19), (1, 32), (35, 11), (33, 48), (24, 48), (3, 9), (3, 18), (3, 10), (35, 42), (43, 51), (25, 11), (25, 56), (41, 11), (43, 57), (41, 56), (41, 42), (34, 48), (17, 48), (25, 26), (16, 32), (24, 10), (35, 49), (8, 32), (43, 58), (24, 9), (24, 18), (25, 49), (34, 40), (33, 9), (43, 10), (35, 32), (43, 9), (41, 32), (43, 40), (8, 58), (16, 58), (1, 27), (0, 50), (17, 59), (0, 19), (2, 27), (34, 59), (16, 57), (1, 51), (8, 57), (0, 42), (2, 51), (0, 11), (0, 56), (3, 59)]
def r1sG : List Nat := [0x2, 0x19, 0x8, 0x21, 0x2b, 0x1, 0x0, 0x18, 0x3, 0x11, 0x2, 0x22, 0x10, 0x22, 0x29, 0x3, 0x23, 0x18, 0x19, 0x8, 0x11, 0x10, 0x8, 0x19, 0x29, 0x22, 0x2b, 0x2b, 0x21, 0x29, 0x0, 0x0, 0x18, 0x2, 0x3, 0x11, 0x10, 0x2, 0x23, 0x1, 0x19, 0x8, 0x0, 0x10, 0x22, 0x2, 0x21, 0x11, 0x18, 0x3, 0x2, 0x1, 0x8, 0x10, 0x8, 0x8, 0x21, 0x0, 0x11, 0x10, 0x10, 0x29, 0x0, 0x18, 0x2, 0x22, 0x1, 0x18, 0x23, 0x11, 0x11, 0x21, 0x22, 0x2, 0x29, 0x23, 0x22, 0x2b, 0x19, 0x1, 0x23, 0x21, 0x18, 0x3, 0x3, 0x3, 0x23, 0x2b, 0x19, 0x19, 0x29, 0x2b, 0x29, 0x29, 0x22, 0x11, 0x19, 0x10, 0x18, 0x23, 0x8, 0x2b, 0x18, 0x18, 0x19, 0x22, 0x21, 0x2b, 0x23, 0x2b, 0x29, 0x2b, 0x8, 0x10, 0x1, 0x0, 0x11, 0x0, 0x2, 0x22, 0x10, 0x1, 0x8, 0x0, 0x2, 0x0, 0x0, 0x3]
def r2sG : List Nat := [0xa, 0x1b, 0x28, 0x31, 0x3b, 0x9, 0x20, 0x1a, 0xb, 0x13, 0x12, 0x32, 0x30, 0x2a, 0x39, 0x13, 0x33, 0x38, 0x39, 0xa, 0x31, 0x12, 0x9, 0x9, 0x28, 0x20, 0xb, 0x2a, 0x20, 0x9, 0x9, 0x12, 0x3a, 0x13, 0x33, 0x1b, 0x31, 0x32, 0x3b, 0x13, 0x3b, 0x1a, 0xa, 0x1a, 0x33, 0xb, 0x39, 0x33, 0x39, 0x1b, 0x2a, 0xb, 0x38, 0x38, 0xb, 0x2a, 0x33, 0x30, 0x39, 0x13, 0x32, 0x3b, 0x28, 0x1b, 0x1a, 0x3a, 0x31, 0x28, 0x13, 0x12, 0x9, 0x28, 0x12, 0x20, 0x31, 0x32, 0xa, 0x1b, 0x13, 0x20, 0xb, 0x30, 0x30, 0x9, 0x12, 0xa, 0x2a, 0x33, 0xb, 0x38, 0xb, 0x39, 0x38, 0x2a, 0x30, 0x30, 0x1a, 0x20, 0xa, 0x31, 0x20, 0x3a, 0x9, 0x12, 0x31, 0x28, 0x9, 0xa, 0x20, 0x9, 0x20, 0x28, 0x3a, 0x3a, 0x1b, 0x32, 0x3b, 0x13, 0x1b, 0x3b, 0x39, 0x33, 0x39, 0x2a, 0x33, 0xb, 0x38, 0x3b]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x191919090909, 0x292929090909, 0x2b2b2b090909]
def goalM : Nat := goal_371 &&& dom_371
def NN : Nat → Nat
  | 4 => 4
  | 5 => 59
  | 6 => 172
  | 7 => 85
  | 8 => 12
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcded200a9d732fe08e4ed326170a82ec
  | 5, 0 => 0xfe0663f2f43dda9df28535def148da07e9e82f53e7258c66e2f4cc9ada85f842d8f9755ed8ee755dd1f5a39dd146337dcf417e6fc834c6a8c01b6301bf14cfccbcd5808facf9476fa348f6309827dc9d9518a5ef88b7faf8875179817cedf9297bb39ca877253f9f759bf94174e4252e743577ca73d4e5a9728cc56a6d8e395a6b9200cb670b975661d3ec665dcecba05d0c33065b9f7de251fb71d251ed40ca518caea95085e034466c12b641cc19b43e2f6a3136122aae2ef4087517a35e031672a7d414e961761382dfff13224dde0eb94c890dabdf3a0d2da1b0081cbd5c0759dc540356a61d008aa9c4
  | 6, 0 => 0x6842e61764112fd062d3d5e1627516246233790d5c5a95315bd693335b6311f55ad69dac5a93251b58fba7145868ac1b5461b3185361ed29511b8acf50f52e195013ab724d2ff9e64bfb2c1a47e0bf1547a0d808447bfe15437fa8a74264f4cb418fe6e0405da20d3feb420d3d8a7e9e3c2bb8c83aa21ceb3620751b35f9b5be33b2790632197c18315bd5523150d5513040ad572f8224ba2ed66fbd2e007b5b2dd955e62c9e3f502c9b4f8429474ddf25fed93e212691231e3fd39b1d46cca61bea4f1f1abd542f19e381c8192975a31675d0fd14f78c5e14dd986c12ae272a11a94aa711289a910f90abc10dead9580603eb610202e048010aa02300957d07
  | 6, 1 => 0xb6a95a4bb520b6d9b3590055b30fd614b1fb8f5fb1591820afdcf8fbafd2b5e1ad2358f7ac3e3dc0a9ef0e9da8536fd3a7754e8aa6cf0f01a6aee591a5b6789ea54600cca34cb811a0cc2f7e9e3d16699e3a08509c904db296d30ce69618d69c9534600394ff762c91e6ed57917f8c7e9110c95590366c7b8cf80f258c678cd98b1e06998a57d27e89f9e5aa88c625e088906268887766d88466ae91835f45437f2f1f9b7d86d4407bf4df697acfe03c79dc0d6e79c83efe793027d577bf2040754f7ac4746416897326025572fa807772b73f2c717298307073b1556df7ffd56de87f5a6ca636816c49d2776b84add26ac71e9a6a94992968d5cf99689a5c57
  | 6, 2 => 0xfe0b52dafd473b50fc599b3bfafe95a6f996c049f955de34f295616cf1c36120f042964eefddda65ef498f59ef30080ceded11d2ebc2586ceadcf9c9e7be677de643e70ce44969a5e413a0abe2d4445de1c69957e1a27677dfe1b766d6306835d369d6f7d0514e22cdc14d5ecc37459dca730ba7c7d774ecc55a1f92c2e97365c2a03f58c23e63adbf99689bbf6e356ebf5a3f77bd998066bd7a632fbb45bce6b8d27a55b84a9797b846b564b703b05b
  | 7, 0 => 0xcc7c29d1c97e0056c84a408cc2e35fefbb78fa15ba1a343fb960281ab3e83135b2ef4dd7b15e0708abeef6d2a3954a7c9f150c9a9b35481d92e607d592cc13e3907948c58f97c61e8f8041d08e23c4498d956ca98114018c7b02583c6d380ad06b1f38d55f90f1ee5dd032dd59092ccc55576950541ee3ac523241d6518fca974ab1230d4a25c1144588060d44a51890408ebacf3e70bac73bdf022431477bcc30d9886e2f9373cb2f4793972d2ec19c2c984e7c2b11d46e272e7be424bd8a78249d61082397bb57214ab403213b33881f65d2121c2b91e01c2883c71a0fb1cc17fbc88f15862d3b12edf1a30fd568ce0bbb6049090c821006b4a1570447e247
  | 7, 1 => 0xfd1d9b12fc9147a8fb04c917fac9d792f7ceb243f3959187f33df63bf1252440f0dd32ccef6113a7e9732949e7d78a7fe0842ea5e021f484ddc13115d9518d6cd6572792d2502e8fd21de9c2d19287c9ce10085d
  | 8, 0 => 0xcf7e460ebc5f363e9d544d899374a8b29113e54389a9dbc06ecbae436cb2dc485bafac8c4638bc0343cbfcf30d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7ae8683484e169c484c8c04484e168f4
  | 5, 0 => 0x7ce169f1eaf9c2c4e615f3864685abe68b0d05584e192d28ae0f9c340d5cb834341a9a1a1c283570b0d0706ae0f9d340d5f3864404abe70b1315570d591006ae9c1f0e0d5f3838686ab83e687035
  | 5, 1 => 0x7ce1a1a12af880d0e155f3858403abd7040683584e0f9c34af9c273e45613d70b4c2c276e192d584e192a30af9c1f3c4161b84e7cc2be70c88065644068506ae192c200d5c1f203c1ac264b4c055
  | 5, 2 => 0x7ce0f9818af9c1a121d5f385a7ce2c270c9691578e068706ae0f9e200d5c3234241ab83e68603584e1a2d30af9c322a255cb83e401a9f201c28357ce0d0f1aae139f300d5f383e7082be72e080d5
  | 5, 3 => 0xe080d0e0d5f3a70343ac270b4c07570c8d0606af9c283e6161383e687ab864b4c0057cf1c3458ae192c2a0d5f385870d2ba70c86835
  | 6, 0 => 0xf9c273e615f3864c0d0d684e192d340d9c325c68683684fdc323e419f38343438367ce129f201d9f3864c4f9067ce111f341d9f3864a4f9a67ce191a1a219f3864bcf9067ce1ab25c41a13e70c9695684e191f30419c3234341816
  | 6, 1 => 0x7ce192c4c699c324a7cd03670c8f982a0d9f383e70d18600f9c1f343d403e70c949a57ce191f34259f385868c07670c981f340d9f386484f9a67ce192d34019c35647cd0367ce191a22359fbe707cd0767ce19182a359f385a7cc076
  | 6, 2 => 0x7ce19223e41803e70c8d0957ce1ab23419a13e70c9698600e1ab2340d603e70c8d0d600f9c1f34315f3864b4f94670c8f900609a13864b969a682e191a1a0d80383434383584f9c2d341d9f3868b0f9a670c8d181a0d9c1f341c1816
  | 6, 3 => 0x84e1a1f34619c323e54803684e192c34619f386480f9a682f9c1a1a1d9c324e7cd0367ce19303e619f383e6888767ce192c3e559c32547cd03600f9c3458695f38346068767ce129f341d9f38644068367ce192c34259f38645480d6
  | 6, 4 => 0x82e0f9a0e0d9c323e4018167ce191f34199c323e6ca83670c961f340d9c223e6838360109c325a615f386468682682f9c3230359f3864acf95682f9c3564699c1f3460383670c8f9e340d9f3864b4f92670c8d101a0d9f386490f906
  | 6, 5 => 0x7ce0d101a1d9f38649cf9867ce1ab23e419f383e4038367ce192a3e61a138647cc15670c8f9a320d9f38647c808684e0f9a0e0d9f386468a0d600e19101a0d5f386ac8d1767ce192e2035a138647cd08600f9c3258555c3236686836
  | 6, 6 => 0x86f9c273e69a0be707cc0767ce191a1a05803e70406875707cd100e0d803e707cf1a57ce191820359c325c7cd0067ce1ab234419f38587cd0767ce0f9a0e01803e70c8d06500e192c340d6138647cd11670c971f200d9c32427cd036
  | 6, 7 => 0xf9c1f38695c325a7ca83600f9c2c341d5c323e68c00670c989f340d80383e40383570c911f200d9f38648cf906707cd9a0e0d9fbe70c880d670c8f98200d803e70d5910584f9c3254699f38567cd0767ce0f9a321d9f38646890d6
  | 6, 8 => 0x70c911f34099f386468c0967ce139f340d9f3868b4f98684e0f9a301d9c32407cd03684f9c3258699f386cc8f9a67ee191f200da138647c80367ce192d58619f3864a8f90670c8f9a240da03e70c8f90670c8f9a2c0d9f386acd91a6
  | 6, 9 => 0xe139f340d5fbe70c8d0d67ce192d3e45a138647cd1467ce1ab25a699f38647cd0a684e192e3e41a13e70c969967ce191f20099fbe707c807684f9c1f201d9f383e6838167ce192c3e419f38647c800670c8d0d06099f383e608076
  | 6, 10 => 0x7ce1a1a30359c32447cd01600e0f9e340d5c325a7cc03670c8f91200d9f386ed591a670c929f200d803e70c9610570c8d151a0d9c323e68983670b4f9a0e0d9f3864b8d066
  | 7, 0 => 0xf9c323e68cb0084e192e3e69803e70c8f9a04c020be70c8f9860109f383e683b0000f9c3220354038647cd1006cf9c325c7cd10784f9c323e68c38082f9c1f341d803e70c961f34c01f38647cd00600f9c1f34603b007ce191a2035803e70c8f9006c01f38647ca906
  | 7, 1 => 0x84f9c323e6883807ce191f3041803e70d592e34cf9c325a7cd0370109c323e68c3007ce0f9a201d9f3866c971f34e0003e70c961a500f9c323e68a33e70c951f3455c00070c8f9006a01f3864b8f90680f9c323e68ab8070c8f9b340d9f386ac971f34e01f3864acf9a6
  | 7, 2 => 0xf9c3234546b007ce19223e69803e70b4f9a0ec0003e709cf9a57ce192c3e68c38070c8f9a06099f38647cd1506e01c325a7cd0367ce192e5a7cd3807ef9c323e4180427ce191f20c01f38647cd12600f9c325a7cab007ce191f3405803e70c989f34c0003e707c8075
  | 7, 3 => 0xe192e3e681b007ce1ab23e69803e707cd0706c01f38647cd0860001c3234341a8084f9c325a69803e70c971a1ac01c323e68181684f9c323e68cb807ce1a1f3461803e70c961a30c01c323e68a83600fdf38647cd3007ce192d3e61803e70c8d0d06c01f386494f906
  | 7, 4 => 0x7ce191f34401b8082e191f340da0be70c971f34e000383e68383500e19223e681b0070c8f9a300d80007ce1ab234b09f3864c4f9a70105f3864686b0000f9c1a1a1d403e70c8f9a22c01f386468c0d600f9c324a7cd3427ce191f3455c03e70c8f982ac01f3864c0f9a6
  | 7, 5 => 0x2138647cd03600f9c324e7cd3427ce192e3e69c03e70c951f34c0203e70c8f9a6
  | 8, 0 => 0xf9c323e415f38647cd10684f9c323e69a0be70c8f9a600f9c1f341d5f38647cd18600e191f340d5f3864b8f9a600f9c3234355f38647cd0367ce191f34559f3864b4f9a6
  | 9, 0 => 0x3e70c8f9a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x50005000f000f0030f030f000f000f30303030303030310f010f010f010f10301030303030310301030103010310101010303030300f000f0f0f0f0f00f000f000f000f0030003030303030000f0f00000f0f0000e0e00000e0e00000000f0f0f0f00000000f000f0000000000a0a0a0a000000003030303
  | 1 => 0xc0c0c0c0c0c0c0cc000c000f000f00c000c000e000e00a0f0a0f000f000fa0a0a0a0f0f0f0fa0a0a0a0a0a0a0aa0a0a0a08080808a0a0a0a00000000a080a0808080808a000a000f000f00a000a000a000a00a000a000000000080808080a0a0a0a50f050f050f050f50505050f0f0f0f505050505050505
  | 2 => 0xf000f0005000500f000f0000000000e0e0e0e0e0e0e0ee0e0e0e0c0c0c0ce0e0e0e00000000e0c0e0c0e0c0e0ce0c0e0c0c0c0c0ce0a0e0a0e000e00e000e000e000e00e000e000c000c00d0d0d0d0d0d0d0dd0d0d0d00000000d000d000d000d00c0c0c0c0f0f0f0fc0c0c0c0f0c0f0cc0c0c0c0e0e0e0e
  | 3 => 0xf0f0f0f05050505f0f0f0f00000000f0f0f000f0f0f00f0f0a0a0f0f0a0af0f0a0a0f0f0000f0f05050f0f0505f0f000f0f0f000ff0f00000f0f0000f0e0f0e0e0e0e0ef0c0f0c0e0c0e0cf0c0f0c0c0c0c0cf0a0f0a0f000f00f0a0f0a0a0a0a0af000f000f000f00f000f000c000c00f000f000a000a00
  | 4 => 0xf0f0f0f0e000e00f0f0f0f0c0c0c0cf0f0f0f0a0a0a0af0f0f0f0a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x40101d50304400880d1030100ce0086fbfe560af47b9ff77f2efcfef331ff696f3f45d7b706c4ecfff9cf99f1fe52eeffff16dec07f9bffdffffeffd27bbfed6f3f05d78306c0ecdff9cf99d0fe12ee6f3f04d6800680ecdff9ce99d07a12ec6f3f01d78304c06cdef98f99c0fe12e6ffff17dfc37fdbffdfffffffd2ffbfeffbfe160ac07b9bf75f2efcfed231bf696f3f05d78306c0ecdff9cf99d0fe12eefeedfe387cfbbf9763de76e6ff49ed7d92c4fe287cfbbf97210e70e63f01ed39ff7f01d7833cc26ddeffafbfc0fe97e7040101d50304400880d1030100ce0086821401018338c064040a818c009483226f3f01d78304c06cdef98f99c0fe12e6
  | 1 => 0x90c0ba2848f93b13000630660e01ad110401a9f50b84600880d103010cce00960000a9210b806000000001000c840012fbfefe2afcfbbff77f2efcfeff31ff79ff7ffdffbfffeefdffffeffffdffd7ff8214fd29bffbecf4250ac1cc3d95c33a8000fc283cfb2c90210240443d01c1180000fc283cc32c90210040403d0140188000f8283cf92c10200200442d01c1100401e9f53f846408a0d103012dce40960000e9213f806400200001002d8440120000e8203c802400200000002d0040108214b9298bf9e874040a81cc0c958332ffff16dec07f9bffdffffeffd27bbfedffff03d7c33cd36fdeffbfbfc2febfe77deb02d64004130bdaf53e33c26a3cc5
  | 2 => 0x401e8f43c842408a0d102012d4a40940000e8203c802400200000002d00401092d4ff29fffbfff7250ef1ee3f95ef3b90c0fe287cfb3f93210670663f01ed190080fe287cc33d92210050403f01681890c0fb297ff97f13200631662f85ed1390c0fa287cf93f13200630662f01ed110000fd293fc36c90210041403d85401a0000e9213f806400200001002d8440120000e8203c802400200000002d004010fdebbafe48fd3b1bdaf73e77ce6bbdd50080ba2848c13912000010400e0128100401a8f40884200880d102010c4a0094ffffbbffcbfdfb7fdeffbfffceffbff794c1bbfd4bfd7b1b80d733670ecfad9792d4bb29cbf9fb77040eb1ee0e95af33
  | 3 => 0x7debfefe7cc73f9bfbf57e73ff6b7cdd0080fe287cc33d92210050403f0168180513e9f7bf846468bcf18b192dfe52968316fdefbfffecfcbd2bc9dd3db7d3ba0112fdefbfc76cf8bd21c9593db7529a7dfb03d7c304536bdef5bf3bc2fe3ec7fbfe17cfc37fdbffdf2ffdffd2b7bfeb011201c7830440689c21891900b6128292d4ff29fffbfff7250ef1ee3f95ef3b90c0fb297ff97f13200631662f85ed1390c0fa287cf93f13200630662f01ed110401fdfd3fc76c98a1d143413dcf409e8214fd29bffbecf4250ac1cc3d95c33a0401e9f53f846408a0d103012dce40960000e8203c802400200000002d0040100000e9213f806400200001002d844012
  | 4 => 0x80ff297fc37d92210051403f85681a90c0fe287cfb3f93210670663f01ed198294ff29fffbfdf6250ad1cc3f95eb3a0080ff297fc37d92210051403f85681a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6847ae65376930cbc0fe2e096dca21a75728d39ada96cfbc5f31d0b69337de4c4500f75ada0e86cc4631401073d6506c5228d39ad296cfbc5b3090b693339e4c4000f75ad20e86cc4230001073d2106c4000d31ad206868c423000101312104c4000f652d20e82c84230000073c21064326c7ddfc5bfff759b4abebef6f99feb1228519ac096cf341b0090b692319e480000755ac00e86440200001072d010682800fe56256992c840cc24007fc8216528002c442569104000cc24006cc8212120642cc505397171884a2e8ae4e887a320442c4505293041804a2e0864c801a32064244005096050884a208a64c0832200002440000800400000000060c00020
  | 1 => 0xbaff08a525f17933b9cebfef8c29af93a8d72c6525693043a0ce2f496cc821b3a8d72c6525693043a0ce2f496cc821b397b8519ac896cf343f01d1f69235de58b7f42dcd0db97575ad4bffdee4fdc7bbb7f425480d896454ad4bf1de64d5c33ab7f401080d816414ad4bf1de0415c31a97900108088004042501d15400154018b7f400000d816010ad4bf1ce0405c312a5d42c450d293041a44b6f4864cc41b3a5d424400d092040a44b614864c4413285900000080000002401414000044010b2f4244005896050a94ab1ce64c183325a2bdbbff2f6dfbf5bb49eb79b3bbecd686ffef7f77ffbfbdafe2eabffeabfe7480bdab7f2769bab52b40e219b2a3cc5
  | 2 => 0xcd938a253a60108b64b54f41090e6095cd9382203a40008a64b5414109066014bfff2ded2df97d77bdcfffffecfdefbbbfff09ad2df17d37bdcfffff8c3def9b9f9b012828c00c063585d17508156818bfff2ce52df97973bdcfffefecedefb3bfff08a52df17933bdcfffef8c2def93bfd72d6d2de93447a5cfff5d6cdd61bbadd72c652d693043a4cf6f496ccc61b3add708252d613003a4cf6f490c0c6193faffdab7f7f7fbbbfbfebfef9f2bbfd7da9bd232f2c68a8a73b491651b033854e8d78a253761308be0fe2f490d0a2197baff2ce525f97973b9cebfefece9afb3baff2ce525f97973b9cebfefece9afb3baff2ce525f97973b9cebfefece9afb3
  | 3 => 0xdf9bdbbffaf69faf77b5df759b3f7cdddf9bd33afac68e8e77b5d1751b17785cffffafedffff7dffffffffffedffffbff7ff25e9df9f6d77bf7bfbffe4f7dfbad7ff01a9da966d37bf33dbff8037de9adfffdbbffaf6ffbfffb7dfff9b3ffedfd7ff51bbda96ef37bf33dbff9237dedad7ff01a9da966d37bf33dbff8037de9affffafed3ff97dfffdffffffedffefbfffffaee53ff979fbfdffffefedefefb7ffff8aa53ff179bbfdffffef8d2fef97ffd7af6d3fe934cfe5ffff5d6ddf61bffff7a7683fc964deedfff1df6dd7e33eedd7ae653f6930cbe4ff6f496dce61b7edd78a253f61308be4ff6f490d0e6197edd7a6603f4920cae4ff61496dc66136
  | 4 => 0xffdfff7fffefbecff7ffff7d7fdf79ffffffdbbffff7ffbfffffffff9f3fffdffffff77affcfeedefffff1ff7fd7fb7effdff77affcfaecef7fff17d7fd7797e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208300000010408000000420c000000210500000010820000000840800000042020000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x6880800000304140000018208000000c102000000508300000028414000001020c0000008105000000308300000018414000000c2080000006102000000308080000014418000000a20a0000005104
  | 2 => 0x2688280000134410000009a202000004c102000002488300000120418000002420c0000011106000000808300000038414000001c208000000e102000000708080000034414000001a208000000d102
  | 3 => 0xc0110200006008808000281840a00014082060000a0410280002230814000102440c000080e2020000406102800020208140001008404000009110600000480830000023041400000a220c0000050106
  | 4 => 0x14069028000a030814000500a40a0002802206000140110280006230814000302440c000180e2050000c0710100006034814000301840a000180a2060000c0510280006020814000300440c0001802205
  | 5 => 0x200710280010014818000711840a000380d2050001c061028000e028814000701040a00038062040001c029028000e010808000700440a00038022040001a061028000c02081400060084040002812206
  | 6 => 0x2a0910300014244818000a0a240c0005049206000280910300014028818000a00c40c000488c205000242690280012134810000909a404000480c205000240410280012010808000881c40a000404d205
  | 7 => 0xa00710100050034808002691840a001340e2050009a071020004d0308140026818408001340a2050009a029028004d008814002680440800058112060002c0810300015240818000a8a040c0005448206
  | 8 => 0x1200690280090014814002a92040c0015412206000aa0810300055020818002a80440c0015012206000a24610280051040818002881c40a001440c205000a20610200051030808002881040a0014402205
  | 9 => 0x1a203101000d1010808006880440a0034008205001a00290280095048818004a80440c0025051206001280910300094044818004a00a40c0025002206001220610280090144818004809a40a002400e205
  | 10 => 0xc1220318305890014c142c2891860a161440c3050022a2410300115028818008a81040c00454062060022a0210300115008818008a09240c004500a206002280310300114014818008a00440c0034408205
  | 11 => 0x2c9200918316490008c18b20802460c590400a3062c82004183154d0020c14aa4601c60a55230023052a818071829540c028c14aa0601060a55030023050d12a0818306855240c18342a82060c1824412306
  | 12 => 0xac8140818356406240c1ab20302060d19150023068a81406182a6115014c19302a82460c98058103064c00a0918326005040c19300280460c941440e3054a02406182a5005038c15280281860a5945008306
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 68 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 68 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 68 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 68
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 7 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 7 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 5 => 140
  | 6 => 1065
  | 7 => 384
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x67092ab666d8bdf76268d3a75d88fa445a23785456fbbedf51d58652518fca974f2889364e9fa99d4d2ff9e64906e70d47c4255447a0d80843dfbd2843c7dfe73e38be093a9a5da438770b2b3833ab79363fbdfb34e3518331477bcc30fdd8f230f250c33040ad572f8224ba2f4793972e670ce12c263b072a64f45c29ee2b1b29e5e5c928a5e3132754a34b26e66bbc261a0abb23285b4722e4b8fb20e03d7c1e1a9ee01d9939691c2b91e01bea4f1f19780a0819778c6816e7a7f5139111071309ddac129b1a830f0260ba0d4a8a300cfb888209107ef407a9100906390eb8057a861b04f35ce303fb8dfb03cba63e030b64ab02b08545017b0cd80117a0c6
  | 5, 1 => 0xe85b4721e7d78a7fe47a5830e32d255dddc13115d2cf2e2ed251fc9cceba4b14ce2bd11cc9b25c91c92b2936c7bbc281c6a20b80c509f9d5c3e57333c3d24542c2322130be172c46bd5247cdbb78fa15b8c4f49db6a95a4bb4802601b3590055b1cafe85b193a943b10c75e8aeefff00ae68f726a97c6452a8536fd3a39b34b4a0c15c3b9eeb55d49c904db299e399c6984058b4917f8c7e9110c9559054c1e3902cf4799009fae08f4b72438e6d57ae8e23c4498ca1bbac8c61b21e8ab7e32d8a1cfeef895161b68817727f87a8af567e4bd1347de3ec69793027d575e353607288af13724a31157073b1556fc80dd66f7763006ec7da2e68979af16777eddf
  | 5, 2 => 0xfe543407fe41c202fc599b3bfb41ac5ef9ace74ff1e2b080f0dd32ccf0bc92abeffe0a0eef9514e4eded11d2e93d9984
  | 6, 0 => 0x1122174c110a92fe108dac320fae15770f39271f0f0260ba0ecddbe90e6d31dd0df698250d6ebd470cb3d9820caa99c80c83a1b10c3d23900c11a2fc0bf6aff00bb8445b0b1418d30b03c2bb0afdd11109e3a67e09ca308909aeb2330985d7a409596e0a091e0dfe090c821008f71d4708e3ad5f08cb3f4f084f9ed8083992580763d73a073fdd2d06ed98ed06d1e9cf06b4a157066d4ecf063ff75905d6a2a005d4d86f056cd5c0053ff4f804ed5cea04c21b9504618c3e03ecae35038420d2034264f0032722fd03258615030dad3702d0804902b80fdd029e52ba01e046c101d0d06801bbb1ff01241de4011f9680010a35cf0105b8b400fb0dd200cb7710
  | 6, 1 => 0x1f9077f21f892b981f5925471f30f4751f0de5c81efd7a611e82c0e11e81444f1dfddf8e1d70b7a61d3888941d25b3161cc804401ca126b81c75b1181c2883c71b80676e1b5570791b3547091af43be31acaa00b1a56abac1a38da981a2fa15819851220196db55718a804a7188e5ab0187f4ee6182f5a9a182d5b7c17f5d2b717e29a0417d3198917d25406177a29a717796c9016da5d0816c7856a168f115516871c30162b4c2815db33ec15cf9d9f1573a2c6149ac90014705903146cc5bf14691c2813ad36e31352e3d8133132ee1324be1a12edf1a312c377e112c069c8129b6e9912960c41128acd4e121d5716120399f3116d5df4114ebebd11275491
  | 6, 2 => 0x2fb3d8592f018e2d2e4e5a132e4b20502de6a1c22db8c6b32db3f0242d7948002cdb97702c2bdd7e2b4fcab12b3318932b11d46e2b076b9b2adbd2682ab476292a17450d29e43b732923d4d828eead6f28e86c7328aa4f6628891898287fc125282aa337281d0f6f27df61cd27a1c11427882bf827716e6f268cc29c26249d3d25df799825a6cf052567c375253958cd251f9baa2518b7492501501324bd8a78249d610823e460e723c6a79d23b7490b23af95f12397bb5723899f802367cd8023181aae22acad782228958c21c683b421a9ba6f21590d7c214ab403213a3975209f5dc82080b46f207e6375201e22751fe2b0d11fc69b7f1fc06cba1fc0070e
  | 6, 3 => 0x3e2f8cac3df7d41f3d8976753d034b433ce606333cb40ec83c9d40cb3c60aba33c51a1573c433d163c37b4fc3c1fec0e3c0e5f793c046e2a3ba4856d3b85fc253b85705c3b8099cd3b71aca33aea79483aca70dd3a5581a139e1dfc439ad80d4393b97ce391adaf538f7fc1738f3410c37e5595537c3525137759b88375e9317373ca0213735091f3726a0d03693d9ed3628cd65359ed1963589534f35728263351221f134c5507733d215bc33c8943e3396f5bd32e8583632d2336432a52d4f328ca1923270d03531eef5e031c8abd831c5d572319ed7e7318d202e31477bcc3124f8e9310e8f9530cdbd9630b568dd308cb95d3079ba29305dc6c33054c72a
  | 6, 4 => 0x4e9fa99d4e8dae5a4e8861714e067aff4dff576b4d9877ed4d6ef4044d5a0b6e4d54c63b4cdcf3df4c2eb4744c2c72734c2c264e4c1a46d24c0bcfb04bef4f514be8cbfe4b8f84df4b0f121f4b0851844aca14a64ab6c9ad4aa0297f4a9186e64a0f375949d491ba49cae6e4499d1863497e799e493e937a493dea184917f17f48ef5ed048ca27d7489276a147bdad0447affa75478385df477723644702a58a46e27c1a4641a0064638bc0345c412054588060d456653f044f4e478446db11d43cbfcf343804e9a4370c8e143306c3142de846b42c99c064238cc3741ee819d41aebc0b416347be40bda715408ebacf405c713c3f35d7db3ed24c4e3e70bac7
  | 6, 5 => 0x5d2b39105cb5658b5c82b4a05c6442a35c5400c05c39ce4c5bafac8c5b86828b5b6b58315b3b780c5b08dc075ade58fd5adbde9a5acbfc2c5a48a67b5a0b8951597a00ba58f4310a5839124b5812fec257e178c057cd0c6357cc3bf857b176285797ffcc570fab4e570c62ed5643a0655642cbdd5628d7ef55f9eba955bc585755576950551ad0d854ed644f54a8fd2554a61864546818de541ee3ac53e3203a53da7fbd53a40c52531ea38052f8396952d4f05d52c3d8de52b701de52a3ee8c523241d6521a272c520a94db51c653df51594c6e514b8e6350d2d96950a5782c502f1eb150218ce65000fdb34ffc27244fe82fea4fb416ae4fa112cd4f9a598b
  | 6, 6 => 0x6cff5cd56cb2dc486c860d116c6adc266c131de46b7825c16afd7a776ae2f22c6adaada16ad2e0a26a963e496a2bad056a01ab7769eae92669e90f0869cefbe26961dbad68de693668c475446888f399687dd7156872a021682e6a126818ec6166df24a866d8bdf766be2fd96671aa26661f6d8b6611180565c08f9e659ff4b56590277f6588c3636578a331641c25aa63cff0d163aec485638b81de63831814633b63b7630bb279627f05856268d3a761d22e4b61ac45b2619a1df1610c1cf76016b9655f9b3d755f90f1ee5f4b82435f4ab62b5f48742a5f16e8875f0d46445efc45c85ebc8f3e5e6341405e4ca52a5e30e82c5d9b55405d6d0d235d54a185
  | 6, 7 => 0x7ea7ec407ea2cc317e3555f97e1b98d67e1220117e0ef7797dc72d177daeb3647d0d91217d0c1f4c7cef009f7cdb5c1b7c5428c07ba6d3ae7b8ea1d87a9619937a6872bf7a59ca247a230fa479eb3b2179e036cc798dabdd7972c094795903717848f158782bb0cd77abe78d77ab11c277894b7c76cac63c7629774e761d4bd875e69293759f69ea75197609750d6dfb74c84769743613487421e437731b1069726783fa722c5614722947fb720fcd6971d9ec5c716ad64a714aacda712da97e70eb64d570e2e53470a9fb97709478497056f9bb70450729702fb8a06fa5a3d76f9eb6576f80445a6f1fc9a86ecbae436e94fd9d6e82f42b6e2441e56dfa5ab4
  | 6, 8 => 0x8efc54e58ef7f75a8ec5e8278e99398d8e8bedb18e601c4d8e23c4498de421dc8da572488d8372178d45b1778d3c06a18cf17c328c95832e8c9020d68c11c50a8bc46c398b42871b8ab31c1f8a96d33e89e0929689a9dbc089a9368c89935205897dedd68963f9e488ed2261886fb6358850daf387a84ae3875668698726de0a87112ec686c96cd5865966d08656c7a486443d2f862fac1f861a5b4085f7a37c85d09cf085953d19855edd95854857cb8486d801844410a5843c374b83d0b4bb8363d7d4835c61ca834d6730832f85d082b8141b82508b0f823cdece81e758338130fb408114018c810481118031d17d7fe38c407f48cbb07f416f007f3072e5
  | 6, 9 => 0x9c0c8a9f9c0102859bb889b49b9696a99b705a969b47d6159b36452c9b35481d9b091f899a6842819a6273a99a2d307d99cd72c09958213799365cf798dbc1509828166e97ef37ec97aea6de9761ad099758390297107e6996fe56a8967fd98b964ce52c95fb970795acf29b95a9174295393692952c7fa0947842d194717efb9462ba9d944cfcf7940947d79400181f93a9ea459374a8b293621e3d932cc93292e607d592d0ea7292cc13e392487d5f91cd2e1e91715b76915fb9fc9113e54390bc955090b5aa7790a2d5f7907eb66690455ee4904291b4902992d890282103901e14b390148cdc901295a08fb3395d8fa740fd8f97c61e8f68ea0f8f58897b
  | 6, 10 => 0xa8488ff0a81e7703a7d46140a7908ecba78ae92aa7286233a6c5ebfca66e1dcfa647dba6a640bdcda627b236a618ebbba5bb8f45a5a93fe0a59f1bd5a5515396a52a0f5aa5220c85a4be3201a42360aca40f83caa40869bea3ff4a9ca3aef473a3aad30ea3966be7a35c388ca2eec254a2d50531a2be4219a286dcd3a274cad4a2748b32a204b522a1fab677a178a9e5a0ff0d99a0f02340a09dd9d8a08b4f63a0487607a02685489feaabf59fb2bd2a9fa923649f7661b79f150c9a9edf8da89eae30b69eaa6bea9e42a1ed9e3ededf9db502d89db2d4f59d66a6939d544d899d4f31e39d1f6fec9d0ef0249cb705f59caf53bc9c81e5769c682ab69c1f488e
  | 6, 11 => 0xbb7e93f7bb443736bb066b54b9ebd46cb9e556a2b97b45f0b96fde24b8c09a81b8bb1d8cb88f6bf2b8705574b85437f9b8025fd4b71e5a6cb7058257b6c6d4c5b61a55e5b607c6f6b5f0be62b5dc798ab5b9c3c4b591b622b52013edb3e83135b3d0f711b3c99f07b3b9db8fb3b99276b3ac6dc3b3a7511ab358a598b334bc0cb30f8917b2eb0cf7b2d1ccfab2705803b263d99cb210e016b1fe262eb1ed2c06b17c4627b0b21a40b02e1643aff80e1baf49eecdaf404625aec4585bae59fc0aad7e7560ad5c216aacce201fac9c259cac4f88f3abf801fdabf16d8cabeef6d2ab8a8bc5ab4acb4aab441eb1aa801736aa7d7eafa9450e6ca91798bea84d81a0
  | 6, 12 => 0xc999f352c97e0056c95f92b3c95b4852c936579cc8e81490c8944746c888f4cdc84a408cc83c15a4c83ba284c82a6dcac8256e88c7b762a3c7998a96c7766985c7692a73c75c9e4cc73372eac712573bc6d5942dc6850dcec657bacac5597508c5551f13c50878d1c4bd01d4c4a7ee5ec4893985c486a6d8c3e64868c3be0461c3140fd2c2f2c2dac2ed6082c2a32c36c26582e3c2190bfdc175fdc1c1473e8bc073dad0c0262724c015e657bffd4df6bffb0bf5bfc72a69bf6b8aaabf67a6ecbf0d6f43bea236b3be8e03ccbe677f8ebdcfebe0bd365aacbd230321bd0d2cfcbcbe1fdbbc7785f2bc6e3968bc640ccdbc5f363ebc4c0229bc2eb8d0bc1deffc
  | 6, 13 => 0xd8569267d835d974d82f9312d824b08ad8201297d7f4fe56d7e91c2fd77d5e07d7745f4bd768edd9d7529905d6b9da85d6ad6a45d635f13fd615546bd602128fd5ef881ad5afe01cd5a934dad568b773d531df9dd51d509fd4db2502d4790524d478ccdfd443c65fd43dfb1ad3bc9304d3a3221ad39540bfd315fc73d289a909d2619e65d2502e8fd1c2c4b0d1690170d0c238f3d0b2de2ad05dc5d2d032dc25cfe9736dcfc6ac60cf8ad46ccf7e460ecee91731ce81d2c7ce5ccb7cce45b354ce10085dcdc713a4ccef0d93cc5ced7ecbc142decbacd01bcb69cb0acb4886e5caf02a97cade44d0cac333e8caac9109ca2914b8ca1c9840c9d5535ec9ace7e6
  | 6, 14 => 0xe7d78a7fe7b29ca5e74b98cbe6cfb7a2e62d59e1e5f8f9a8e5cdca2fe5b13644e5396fcce519465ce4c41212e3f24c45e3cc65d7e31a4321e2f6bc8be2f1cb92e2cb21e3e2ace56de26f0d71e26b4236e1e56e82e1b3c1aae1945399e14c3756e13be9d2e0f80baee0f48e37e0d77ee2e01e25d0e00f6a0fe00b0f4adfe30ab0df795fb5df41bcc9df0656dbdf04e371dea927dfdea45150de834010de6f7080de435dc6de2e8696ddb46de8dd793924dd104eaddcd3f342dcad02b8dca93faadc5699cfdc4511f0dc3b20a1dc2d8da2dba26987db7950efdb4aca46db1ab155daec4641dad3645adad1101bdaad3b1dda937dfada4043a8d9569798d9518d6c
  | 6, 15 => 0xf73394e9f7327156f71870d7f6c4b4eaf63469b4f5e7239af55e3373f54135cbf54129a3f5155268f4ddc75ff4826a58f481ddcef468390df3f38099f3d7a2dbf3b58113f32b6bc6f3292da9f322e73cf2dcc044f2b8d6b8f223f341f2225892f220e528f1d15b33f16eff62f161bd93f1556dc2f0dc2aa3f0dab8ceefd6a278ef6113a7ef56d08def161545eec25bfeeebf13e8ee669844edf436efed386197ed0cbb6aece51013ecc45cd5ecb655a5ec596e5febf51ee6ebe7f6a5ebd43fd7ebb17d13eb8db9c2eb7e8e9ceacb4e2aea5bce57e9d5dc3ce9c96bfce9b52c15e94ea3f6e91cb045e8febef5e8e65304e8dfa328e8ccd817e81a287ce7e293ef
  | 6, 16 => 0xffe05e8cffa46811ff77b843fef176aafede5a23fe8d4fd5fdfed752fdd207b7fdc187effd9b46f2fd77d00efd4c8758fd1b9b5afcd1e059fc9147a8fc8f05a7fc80537efc6ce51cfc4496c0fb96a87efb051340faf585eefadfc848fac9d792fab5ebd9fa95c269fa8fda09f9901cb8f97b2db3f94d9947f946b311f9447333f8ed67e4f8daae39f895967ff868503df8128da9f7ceb243f77d031df776faaff7431564
  | 7, 0 => 0x277fe52827797ab8264dff9e264bdd13257f0a42246fdba9240f300f240767322329e70522e7d85c21c6958121649f9e2093db7d207b194c1fcb8a671f67255c1ede9eb71c311d641c2d5a561bc5544f1afd6b9b1addd6a11a901e091a7060ed1a14885b19c45e5418e499a018db69e8170178b316d186f815ba0beb1550288014fef9e014ecd21f1468f87a1464c7e813a139f0129e3671125ffa7211fc396a10e857621036f8d60fb6f6d10f0260ba0eb3e30d0e72666b0e6d31dd0e5af45c0e310d2b0e1c23b80cc750e90c3ceed10bbf8ee70b342cee0a625f7c093102920874fc73074316e9071830970564f2f40406a348027ee22e0259b6e901dfea10
  | 7, 1 => 0x49860ae14961f8a1494e4b35480b13b7477de1c946fc9e73467770444638bc03451122b944c40fa4444636414442ab3143e5a6ea4370c8e142ab7d4b42ab3da9423859804117d9d840d654c540d17e3640bef3c1407f287e3fa6660a3f6479383e7591563de9876c3d5622633d4ba73d3d45a29b3cfbeaba3ce606333cd0a2043c55fb053bc27ef03ae318bf3a9ef4f83a63e2f43a63065a396d0f6e385ec8e537b9a1d8378eeb79370b87d33706b14436b7c3eb36b68c0236af15f8364a4db335db991834996d143483af6e344b04db33dd8ea331a80ded31591f8f309839683060454f305ed37a2dd9fd012c4877812b7939922aca779c29dfe903293946c1
  | 7, 2 => 0x7a28e3a87a0369e279bb6d70788f6c31775d86a7766ca3b6757f62b274b1f441748c7dac734caeea727426a7721fbe9c71f4eae17023c50b7010d4096df8020e6ded187e6b848a006b26dd0e69e39a5d69c0e2516993399b696d0a136890f3966872c81b670c46a46658f81965a324a765639444640d73a7634d93e6634ac249629c355a61f7de6b61acb03861a4e52960ad6899606fa20a5fa23d215f4ab62b5f4421ba5edd3ff35d31e4305cf4d2525cc46df85a42a6b55a1c091958f1d00358810f4c57da183756fd873c56c48a8d56132c0153f9087253f08e0653de0391528250555247928d4db527d74c71e21e4c2eb4744bc13e3c4b7aca9c4ab5f99c
  | 7, 3 => 0xabdca25eab810374ab3e2563ab064e80aa1a58f5a8d16653a7d41196a60b8ae6a5a38837a576a76fa5240f61a477e773a3e93791a30732c0a17c7881a1738f4da15648f7a0379c47a01711039e99734f9e6661649e27559d9dae82859d1f6fec9bc0aa169b069df19ac1dd2799c27078990e529798551e17961dd61194b9ce78949eeb84942a331093ec338a93621e3d92590b099257979f91e1053f8ef90e758e8a03fc8dd355718dd2c9058d65df398cf801338c9020d68b553ef58aef01868a8f72b58a0c8eb38a001e738902944a8816384d83f3b09a83863a6281729c498041c1c17fad04137eb9f2877e17e76e7cdff2217bd9fea57bb003667b0a16d1
  | 7, 4 => 0xd8ba77a3d7fa04c8d7d38b32d7735298d6dc53aed6a1a5a8d4c381b3d48aa8d2d3d117a3d2dbdfc6d2982310d23793b9d1b845a8d0c36bd4ce1d5439cdef792acdeaa29bcba80f32cb4886e5caab03fbca1aedeac83e44ebc7c30d31c72c658fc6ce2167c6162c0fc5dd817cc59e75ecc5700b44c5564e21c3c051f7c354cf67c1c86a5bc13bfd6cc0e03709c0b515ecbffd4df6bfbccff6bf8fd7bebf67a6ecbe7377f9bda45c04bc5f363ebb2aee5abad0695abacb92cbb9a07a9fb7fd9d69b5238496b4a3fd61b45d1aefb2f71c3fb2373e51b1857134b1596aedb0278563aeecabddaea3e454ae49616eadbac653adb9122bacde3e26ac70c7eeac2d6267
  | 7, 5 => 0xff8168a2ff7f26a1fe95579cfdedc52ffdd207b7fd804ef7fd637212fd61eb87fba20aa8fb854e1dfb11fd5bfb02aea3fafda435f9616d8df87a1212f8151d1ef5b191d7f4ca8aaaf39a6816f398a520f26a795bf1dd6eadf1daae9ef1ba812bf18240daf12da906f128d277f1098be0f0dc2aa3f055ff71effdba4beec460d1eeaf4520ee3d2d76ed2719abec59dfdfeac8395deaba5a9beab2f7e7ea42dbb7ea1dd9a0ea01995be8c92918e7fdc9d6e75a574ee5da3f9de59d0667e3a77b58e3671ea8e09e1052de32fce4de315142de2e8696de07883cddbd1ad3dd39fdbadd36efa1dceac13fdc3b20a1db9ef9bedb1e1da6daf47542d9ec5d2dd929f383
  | 8, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31bc640ccdbb341e12b5f0be62a967b509908cb1e87d6da2187a230fa478f12a1a771306257407ca1a638b81de3d562263104786800f0260ba059a46bb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xb7cecd01c1542e4cb5c5b17fb4bf3facb95665cb10b68bae87c8c03983c275835aca0ab5baac0a87c4b941c6ae00b066adb706c1381fb3c3ba2513af02cb0383
  | 5, 1 => 0xb48d14584451c4ac1f7bb9b424aec2c3240a234907cf02bcc383ba03231fbe029fb8c9c425b2bdcc6207070095cb83b682b6adb7b8c4bb51c41f1cb5c21451ad
  | 5, 2 => 0xb802c983c4c15000001fc77f
  | 6, 0 => 0x854d038e1c0624888312243f013f1a54075a0803240c03840404419c9d01010a0784029c39670079232455250c0b5414043a253b232590841601232461003514
  | 6, 1 => 0x24405447070a25037f400407052e0e39879b60241501007d0b4b2e03134f01099053772e0b1084767a2c074b130048054b680101038b40555301151542033807
  | 6, 2 => 0x1f6301262524238400143b246f2e09ab5f48904b09808e25911384154b9c25085525482559132ea26d533a012492481475254b83618397009d0148373b54054b
  | 6, 3 => 0x42233f489424232c21070787242377370e01154a8e8e05671f0723240857032e241a7a011c029d5f0e6901763e930755840b7a001d02008b2503011455012c15
  | 6, 4 => 0x125265d0c0803131c874443a501a43b042e7d872e5f0e25095a2402550e78230791480243a00e07000129008d47256819079a570505000a071f3786040a054c
  | 6, 5 => 0x235524158e0b170047140540645a364d1d1f85934501240108159004879d08623c4b4ba83a766b5f801d002c4b251f84981c0e87005924540c2114138721638f
  | 6, 6 => 0x8733000014715b6743100a2501042e0187488010071580234d0203420a003d0b85024d8e57163001012507020a464811001ca643505a2e40148e2d130a38a31f
  | 6, 7 => 0x7c10108e21247f0e15160710810a251f61052a0e215921a00400900204262e81480c249d5c2602145a405502001c1c3d85070004072c0e0524250a2991012555
  | 6, 8 => 0x14072e0b013b95076a054e1c243d9548015a2c405f27480948809000aa76930542930b23238540031c080855070e40381509073a241d8784409707043e52267c
  | 6, 9 => 0x707030b0b8f845e0038165900845568580a0814554f5a2584169d042c02844b2455872c1528a10a490a89143d48671b02000747024b252658007705008c8e4a
  | 6, 10 => 0x8007264b521d25829b57603e322e4307047d250b268f6e2515102525909384265d0e00781c780909563721845a87a62c03015a4702550a3184495a0123141c48
  | 6, 11 => 0x4b872e8e246885135a2c8703856e002546872b7c1f9d436b762e23435f230a0a3b1d841a9c4836030377004a640b0843262405614558438b585a0b5f0a402614
  | 6, 12 => 0xb8d9d0e5c80674d505a055225452e0a83a705875a0e1a85812e1a8f2c2e02015d520e237b7a5a2e2e04874c4b025b445a15074387241401480e600f0d24083e
  | 6, 13 => 0x2e83087808082e0c241025461654041313485f55056664030e2e3d9100007c8e85890107810a250b641a9b0d3805025196a0458e0884026f570b7e01041a0b55
  | 6, 14 => 0x8d0825000485676301001d77034e0200460e8783004e0e432404264a7c095b760a0243401c1f248700720b841c0155387d2474141c55010b0a5b0e0b63360473
  | 6, 15 => 0x530b01788e5c780a000a20849e5a5d007c238e77020a405a5515028100990c878c03015705a0014d044f4002234b040334234f0b405c2655018702842e80251c
  | 6, 16 => 0x5540843e08701c414b0255554e40958e232e6c00210e368a9b60007d8e7a1d0e3d3f871f8ea90e8490
  | 7, 0 => 0xa010c180c0c1e0a0125080c03041d2f2f262404262522022c18322c0526250222262618041a0c180a020406112224040c01100e2f1e0426022f322f11072f22
  | 7, 1 => 0x2f04050526041129182605020425053201112001010e2226140c17321a2601261602320a18210c152f0c1c01250401251e020c040416081d040522161a0c1626
  | 7, 2 => 0x1d2e1d02110b1132242f110e042126322f2f110c0a11220c1a1a1d0026220b322e021a2201261e251a250416041e021a081e040c2f0001010116050115152502
  | 7, 3 => 0x1800261e02181101020c04010701040102210c2f0a080c24022c24200b0e22221a322f011a0c0111032e002e0c01081e0c220526012121021e0102180a110c1e
  | 7, 4 => 0x26112c0226323208260c2f2e320c0402010201081601262f070c041604181624202c07160b0c0b14000c0d020201111c0526020c180a24260e0226182f0b0b0b
  | 7, 5 => 0x1b1a20100a10220114220c1a011c221e1e1c241e2602321e180e01020b2618041e32252604040a01100216200724140411261c1801110b162602011132042402
  | 8, 0 => 0x40404050505020504050505020505050202050605
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_152 roots_152 6 s ws hint
  | 2 => checkCutEntry dom_231 roots_231 7 s ws hint
  | 3 => checkCutEntry dom_331 roots_331 5 s ws hint
  | 4 => checkCutEntry dom_343 roots_343 7 s ws hint
  | 5 => checkCutEntry dom_362 roots_362 8 s ws hint
  | 6 => checkCutEntry dom_363 roots_363 9 s ws hint
  | 7 => checkCutEntry dom_367 roots_367 5 s ws hint
  | 8 => checkCutEntry dom_370 roots_370 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_371 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_152 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_331 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_343 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_362 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_367 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_370 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_371 goalM u ys) : RunD dom_371 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_371 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 59 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 59 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_168 : ∀ i, 168 ≤ i → i < 172 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 168 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 172 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 85 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 85 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_371.map (· &&& dom_371)).sublists.all
  (rootCheck dom_371 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_371 roots_371 goal_371 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_371

theorem low_371 : Lower dom_371 roots_371 goal_371 10 := S_371.noCircuit

def dom_372 : Nat := 0xffffffffffffffff
def goal_372 : Nat := 0xfffff5f1cccccec0
def roots_372 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_372 : Lower dom_372 roots_372 goal_372 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_371

def target (x : Fin 6 → Bool) : Bool := (18446733017604738752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_372.testBit r.val = true →
    roots_372.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_372.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_372, Avail mask256 roots_372 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_372 hfan 0 roots_372 roots_372 rfl hsup0
  set out := (execN C.gates roots_372).getD C.output 0
  have hout : out &&& dom_372 = goal_372 &&& dom_372 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_372.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_372 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_372 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_372).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_372)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_372).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_372 &&& mask256 = dom_372 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_372 = goal_372 &&& dom_372 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_372, hd63, hout]
  have hncT : ¬ IsConst dom_372 goal_372 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_372 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_372 roots_372 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_372, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_372 roots_372 0 roots_372 from rfl) hwsD
  have hL := low_372 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127024__k11_aux

theorem PEqualNP.Outside.V_meta_127024__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446733017604738752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446733017604738752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127024__k11_aux.upper, PEqualNP.Outside.V_meta_127024__k11_aux.lower⟩
