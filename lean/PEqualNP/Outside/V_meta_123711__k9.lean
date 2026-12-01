import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123711__k9_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask25 : Nat := 2 ^ 25 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask25) &&& d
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

theorem mask25_bit (i : Nat) : mask25.testBit i = decide (i < 25) := by
  rw [mask25, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask25 = d) (hsub : d &&& d1 = d) (a : Nat) :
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

theorem negD_const {d : Nat} (hd : d &&& mask25 = d) {a : Nat} (hc : IsConst d a) :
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

theorem contraction {d d1 T : Nat} (hd : d &&& mask25 = d) (hsub : d &&& d1 = d)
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
          · have hzb : isConstB d z1 = isConstB d b := by simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by simp only [isConstB, hz_eq'.trans he]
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

theorem pull_one {d Y k ws} (hd : d &&& mask25 = d) (hnd : ws.Nodup)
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
      have h1 : RunD d Y k (negD d a' :: rest) := by rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) := Run.perm (hp2.cons _) h1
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
      have hna_tail : a' ∉ tail := by intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;> simp_all [ka, kb]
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

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask25 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun; subst hr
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

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask25 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, hprop', hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hprop', hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask25 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask25.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask25.testBit j = true := by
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

def moveOK25 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask25 == mask25)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK25 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask25 = mask25 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK25, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h25⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h25

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK25 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h25⟩ := applyMoves_hom ms hok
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
  | zero => intro bank hr; subst hr; exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h25, hd]⟩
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
    (ms : List (Nat × Nat)) (hok : ms.all moveOK25 = true)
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

theorem kill_by_sub {dm dSub T LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask25 = dSub) (hsub : dSub &&& dm = dSub)
    (hncSub : isConstB dSub (T &&& dm) = false)
    (hprior : Lower dSub rootsSub T LSub)
    (hcov : ∀ w ∈ ws, Avail dSub rootsSub w)
    (a : Nat) (ham : a ∈ ws) (hca : isConstB dSub a = true)
    (hs : s ≤ LSub) (hrun : RunD dm (T &&& dm) s ws) : False := by
  have hnc' : ¬ IsConst dSub (T &&& dm) := fun h => by rw [(isConstB_iff _ _).2 h] at hncSub; contradiction
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun (p := 0) (bank := rootsSub) rfl hcov
  have hT_av : Avail dSub next T := avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm dm dSub, hsub]) ht
  have hL : LSub ≤ q := hprior q next hq hT_av
  have hpos : 1 ≤ ws.countP (isConstB dSub) := Nat.succ_le_iff.2 (List.countP_pos_iff.2 ⟨a, ham, hca⟩)
  omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask25 = d)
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

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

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

theorem projBit_negD {dm : Nat} (hd : dm &&& mask25 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask25.testBit rs[i] = true := by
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
  | cons x xs ih => simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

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

def fldM (T w m i : Nat) : Nat :=
  (T >>> (w * i)) &&& m

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw25 (w : Nat) : Nat :=
  let x := (((w ^^^ 29481753) * 2654435761) >>> 1) &&& 2147483647
  let y := (((x ^^^ (x >>> 15)) * 1597334677) >>> 1) &&& 2147483647
  ((y ^^^ (y >>> 13)) * 1103515245) &&& 4294967295

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw25 w + hz t

def hk (zs : List Nat) : Nat := hz zs &&& 268435455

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

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask25 = dm)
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
  · intro a; simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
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
  unfold coversD; dsimp only [d]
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
  unfold nextD_cov nextD_decor; dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left; refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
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
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right; refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da; set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) := fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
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
    · right; refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da; set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) := fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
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

def bar (dm Y mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        let h := hk zs
        !(foundH S N htAt idxH s h zs))

theorem bar_all {dm T : Nat} {pairs : List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH cap}
    (hd : dm &&& mask25 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) mp SD S N htAt idxH s i = true) :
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
      let F (zs : List Nat) := coversP pairs s zs && !(foundH S N htAt idxH s (hk zs) zs)
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        simp only [F, coversP_ok hd pairs hpairs hz, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(foundH S N htAt idxH s (hk zs') zs'))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
      rw [hFeq, hN] at hb
      contradiction

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask25 (w.getD i 0) acc) mask25
  | .or  => g.inputs.foldr (fun i acc => orD mask25 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask25 | i :: _ => negD mask25 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 25)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask25.testBit r = true := by simp [mask25_bit, hr]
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

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 25)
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
    ∀ (p : Nat) (w bank : List Nat), NatReach mask25 roots p bank →
      (∀ v ∈ w, Avail mask25 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask25 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask25 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask25 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask25 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask25 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask25 a mask25 &&& mask25 = a &&& mask25 := fun a => by simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask25 a 0 &&& mask25 = a &&& mask25 := fun a => by simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask25 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask25 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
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
        · refine ⟨p + 1, binD mask25 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask25.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask25 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def R10 : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def R6 : List Nat := [0x1f, 0xf8000, 0x1f00000, 0x421084, 0x842108, 0x1084210]
def goalT : Nat := 0xb39083
def D_r1 : Nat := 0x1fffc1f
def D_r2 : Nat := 0x1ff83ff
def D_c0 : Nat := 0x1ef7bde
def D_c1 : Nat := 0x1def7bd
def D_c4 : Nat := 0xf7bdef

namespace T1
def dmC : Nat := 0x1fffc1f
def goalC : Nat := 0xb39003
def allowR : List Nat := [0x1f, 0x7c00, 0xf8000, 0x1f00000, 0x108401, 0x210802, 0x421004, 0x842008, 0x1084010]
def pairsG : List (Nat × Nat) := [(2, 0), (2, 1), (2, 12), (2, 17), (3, 0), (3, 1), (3, 23), (4, 0), (4, 1), (10, 0), (10, 12), (10, 15), (10, 20), (11, 1), (11, 12), (11, 16), (11, 21), (13, 12), (13, 23), (14, 12), (18, 15), (18, 16), (18, 17), (18, 23), (19, 15), (19, 16), (19, 17), (22, 12), (22, 17), (22, 20), (22, 21), (22, 23), (24, 20), (24, 21), (24, 23)]
def r1sG : List Nat := [2, 2, 2, 2, 3, 3, 3, 4, 4, 10, 10, 10, 10, 11, 11, 11, 11, 13, 13, 14, 18, 18, 18, 18, 19, 19, 19, 22, 22, 22, 22, 22, 24, 24, 24]
def r2sG : List Nat := [0, 1, 12, 17, 0, 1, 23, 0, 1, 0, 12, 15, 20, 1, 12, 16, 21, 12, 23, 12, 15, 16, 17, 23, 15, 16, 17, 12, 17, 20, 21, 23, 20, 21, 23]
def mpG : Nat := 0x7ffffffff
def NN : Nat → Nat
  | 3 => 5
  | 4 => 85
  | 5 => 300
  | 6 => 203
  | 7 => 26
  | _ => 0
def htT_3 (c : Nat) : Nat := 0xf8f8f76deff2447a63caa662f94c3556f01
def htT_4 (c : Nat) : Nat := (if c < 3 then (if c < 1 then 0x3d6d1be3c0aa49323339230c65eb30427783007ac82fc20d42d009be20839221cc2c2717c1efc14c5ba1133c0b710ded670f7ea8e0cf969c else (if c < 2 then 0x818765a6dbf6c568de9ef6669e63611947b5a8a1cd57a4a69564479054ba9345178d3550350ac475991e44a962142361b340865d6403bfb5 else 0x9fc9c689c586f09b7d7629b04b93997897b98e844c98ae6f79799d0e96131b68fd93e38974a4588fbeb5872f15f84bb2d48402c4581f3a23)) else (if c < 4 then 0xcae9e37c8e499cc62a876c60a7c9c5b4a15c39c382b955eceb873ba8b70cfb7b701aabb6f27dcb6d6304ac44dcea75c511a271cfda227eee else (if c < 5 then 0xeb8aaa2ea0d5dce68efbde3d97f7e2cb878e0eee2edfa6928df22aa7dbe5508da1d4a2d65295ad5fcf25d4ef743cc2b051cb871bfcb26b3a else 0xf523ffcf2e07fff02f6f1ee51800ec61059)))
def htT_5 (c : Nat) : Nat := (if c < 9 then (if c < 4 then (if c < 2 then (if c < 1 then 0xae43330ac5ca90a00d0c0925d7e0904be207e5d3d0656d130632f3d0631bc10622fde04deb4a046b14302bddf3019bae601492b7003ece8 else 0x17e60f717b8784165f85315a2fa712cfc25128926812715a0107c5f7104cbc00fe38790ebc1490e2f83f0c53cdd0c32a710b943470b1d275) else (if c < 3 then 0x2623c2725a6edd25788e0257756425455b8248b3072191bc82066dcf1fedf8f1efa0071eb9a231cedee11c50a031b1bf721a474f4190a412 else 0x3117be630e07092fccba72fc1f9a2e607c22d0a18b2c5b62f2c08ab52b806a12b58b4e2b4015b2b3432e2ae033229db60e28b163627144b8)) else (if c < 6 then (if c < 5 then 0x3ed17e43d0fff23c5189d3aeae483a7e7db3856364384fdb5384905f3771c5a34c7cdf33cac5a330903a32ecaa631b6f433191cde31256c6 else 0x4c705b04b99dea4a7797c49e4c16480efb947f49f747254de4562d3543987f0433b5194304866429c2d140cac604018ba73fded823f14690) else (if c < 7 then 0x5512efe543945353199df53105fd5238d2b516e83250d76815073e94506b0694fd79e44f33e534e8fe5c4d610d74cf8c3f4ce8ce04c94e2b else (if c < 8 then 0x622b48761e1c7460902096052889601c80260106035f876685dc8abf5cfa9765c559955a824f55a307eb59f3055598aec558e8e7c58a4917 else 0x6d1d3906cb13d06c7d2fa6c3e5e26bda7ce69bd31f68d835d68a37f7689370667c7fea67a2efe66d9f5766b3d9a631670562de1936280ebc)))) else (if c < 14 then (if c < 11 then (if c < 10 then 0x80326307fd5bac7f33e257d76bce7d3f5857c402957b0e46b7a85efa79c7e98779bbf27588c0a72ce7b772aebab70878006f5ae826e05236 else 0x8a5e4f28a11e8189c2d5d89092e088c6a2787e919a867f0278547c8683d5cf483955a182ce1f782c5b7781d52e6818947b8185b36815255e) else (if c < 12 then 0x9cfad859bacff09b904419a3d02099cb89d999d53f96e1595915cc7b91462149069f498ff40e88eba6f98d6cd568c91dc88b2bf7c8a8eb89 else (if c < 13 then 0xa3f045ea3c29c1a3c0678a31b697a20b51aa1599a1a14babda11ac89a0cb4d99ff2a2d9fe07d69f737499f2ee169ec28039d680699d0d2c9 else 0xb47412cb21bc2cb213129b111a53afeab12afde2f8ae3edb4ad746bfabd26c3ab890a3aa8187eaa80502a9a3e95a74b4a9a6e2504a681cdb))) else (if c < 16 then (if c < 15 then 0xc8a848ac690e4cc5f9b27c3545bdc344d33c091460bc70cdabb6579abb38d27bad5de4b9fccc1b92ef20b620b84b57583db51ef99b4f1383 else 0xd506fd1d46493cd3dfeded3badcad244710d1df2f5d17ea95d15551ad0b8192cf304b5ceda0f4ce64715cb19613cacea46c9b68f5c986ebe) else (if c < 17 then 0xe299f60e256143e2015cfe1eb934e1ad21bdee014cde7f8b6dc6360edacbec6da7e6cad92828dd916620d8915e4d7e68f9d68700bd57ce32 else (if c < 18 then 0xee1fa97ed33d2ded2a864ec4e9a4ec43338ea51ee4e8fc298e81f6a3e7da55de77435ce59592de5195a1e4ba99fe46e62ce36df0de3208a2 else 0xffa0af3ff74080fee3b51fd832e9fbd65cff8e192ef719eb0f5e1579f1afa18f18a0b3f0e376cf09ded6)))))
def htT_6 (c : Nat) : Nat := (if c < 6 then (if c < 3 then (if c < 1 then 0xef40d90e038480dcc6f80db40980b6b9130b6238709ce69d09a5130088f7060824873056ee4e052a51b04bdf0802c2e34019bae600db7b6 else (if c < 2 then 0x27b07ce246febe232891d22087d720718921d8b1dd1d81dfb1b023dd1ab35671a6f83117a07aa175a4de153784214176fc10b268e0efc759 else 0x3d3ffb53c827103c190743a4a8ec36afde036aea64342eb1d2ff0f232e39a7c2d87f032d491eb2cf9a3b2b72ed628bfe6227d50a927be9a3)) else (if c < 4 then 0x53060fa523e90b522a7714f554084d0524a4b3109047a89204767289470434644a0ebb449fb3f4439696421fbf83fded823e4a18e3de1ffe else (if c < 5 then 0x673a458671cfd266fa42866b3d9a66acc2c65567ef643d09b5edd0335e72c725c8ce755bc80b35b5ea175abe98155e4e5755b5420532f432 else 0x7680446752a7fa7274dd5722e17671c3e8f70e8f0170c13ae709cb8e6e9adab6e2fb316e19e966c4abed6b8c4876aade1869b2e1c697ddb7))) else (if c < 9 then (if c < 7 then 0x88c375a8804b3185a4e6d820676e7eb37ff7e229d67db86157d11cce7ccc4387c22f517bd2818797d56279334ba787cf06787189a77b3d92 else (if c < 8 then 0x9b90441988223f9878e5d97c28a992e7b5d926149f9260123925154090dba3790996a58fe01dc8ed763b8d778198ba25e28b02da98abd513 else 0xacde047aae7f85aa02eb6a87ef65a74a4d4a675a56a352b77a0c66dea00b37b9fead559fbc5059f466a49eff9319e8a7809c11ddb9bbe168)) else (if c < 11 then (if c < 10 then 0xc043264bfee75abf306f8bbef0ebbad5de4b837017b773400b769f37b342a1ab252189b219c30b1a6e42b1a5ac6af25b7fadc8e00adad5e0 else 0xd8c338dd55c948d4403dfd422f59d3b305fd365451d0963e6cfc6d52cd3596dcc0d2e4c9e01c6c93e554c73db46c29851ac159583c133af5) else (if c < 12 then 0xee58a90ec4ad64ebb5bcaea88cfae928ed8e8af499e883ef7e6834e9e256143e0d1051e09ef26e0679b5dfc791fdf340fddabe3bed9fe3bf else 0xfb893e4fa33798f9a6ca5f808d30f77dd73f5068bff4d1d59f153b8bf089baaef0c6f5eec212c))))
def htT_7 (c : Nat) : Nat := (if c < 1 then 0xab107249afadf394bdc688d09d188b731c87d820ed470434646fd6843cb44a8390c5a927be9a326077861d6eb050800d7a06c1de305abac4 else 0xf87914fe8bb3d7e4aef04d9fe3bfd9337accfae521cc0d2e4c1bd446b9017ffb40360b)
def htAt : Nat → Nat → Nat
  | 3, i => fldM (htT_3 (i / 16)) 28 268435455 (i % 16)
  | 4, i => fldM (htT_4 (i / 16)) 28 268435455 (i % 16)
  | 5, i => fldM (htT_5 (i / 16)) 28 268435455 (i % 16)
  | 6, i => fldM (htT_6 (i / 16)) 28 268435455 (i % 16)
  | 7, i => fldM (htT_7 (i / 16)) 28 268435455 (i % 16)
  | _, _ => 0
def idxH : Nat → Nat → Nat
  | 3, h => bsr (htAt 3) h 4 0 5
  | 4, h => bsr (htAt 4) h 8 0 85
  | 5, h => bsr (htAt 5) h 10 0 300
  | 6, h => bsr (htAt 6) h 9 0 203
  | 7, h => bsr (htAt 7) h 6 0 26
  | _, _ => 0
def dictB (c : Nat) : Nat := (if c < 6 then (if c < 3 then (if c < 1 then 0x13e00008000000f83e007c08003e00000007c000010000004 else (if c < 2 then 0x7fe0f83ff0001f003e0f800807c000011f020084010040008 else 0x17c401085f00842103e2108020fc200843f00421083e108401)) else (if c < 4 then 0x213e02108407c8420184210042008020fe300c63f806318c03 else (if c < 5 then 0x431004211f07d08f81084201f42100621080210000004f9004 else 0x6318063084011631806a10802484200a3ff0211f4010867c08))) else (if c < 9 then (if c < 7 then 0x84200fc2100621080290840107bde07bde003d9f6018c67c0c else (if c < 8 then 0x863e0c43180621880310a7c10852008421f07e10f831087c10 else 0xc420085ef705ef7002f4fd014a53e0a52940521ff8210fc010)) else (if c < 10 then 0xf8000ffc00013e00001bfec1bdef60dec1b06f18f8318c6018 else (if c < 11 then 0xfa3e047d08023e42009f18c03f884017c21007e0f83ff07c00 else 0x7fff003ff003fff8000fdee0bfee005ff0f821f84010))))
def dictP1B (c : Nat) : Nat := (if c < 6 then (if c < 3 then (if c < 1 then 0x1ffc000000000000007ffff8000ffe700001ffc000000007fc0000003800000000f else (if c < 2 then 0xffffffe01ffff80003f800ff807f0007000fe00000003fff9c0007b0038000f00070 else 0xfe3c0000003ff8000000f0ff80001e00000fe03c000003ff80000000fff800001e00)) else (if c < 4 then 0x1f01ffc1e3e00007fc7c00003f8f800000f1f000001e01fc7f8000007ff0000001fe00 else (if c < 5 then 0x1ec00e0003fffffc007fff38000f601ff001ec00fe003d801c0000000000fff0000f else 0x1f1ec00fe3e000003c0000ff0000001e000000003c0001ffff9c003fb0038000fffe70))) else (if c < 9 then (if c < 7 then 0xe0e1003ffc1c2007c3838400c7f070801801f1effcfe3e3c001fc7ffb003f8f8fffe7f else (if c < 8 then 0xe0fffffe1c1ff807c383fc00f87070fff80e0e100301c1c3fffff8387fff87070fff80 else 0xe0e100301ffc27fe3fff8000c7ffff8018fffe1fff1fffc20063f83ffffc0707f80180)) else (if c < 10 then 0xff00003fffe000003ffc000000707fffff0e0fffffe1c003fffc383fffff8707fe01f0 else (if c < 11 then 0xff1fffce1fe3d801c3fc000007ff801fe00ff003c001fe0007803fc07ffffff80ffe00 else 0x1ffffff803fff800ffffff00000ffe13ff1fffc00063fff87ffc07ff080180))))
def dictP2B (c : Nat) : Nat := (if c < 6 then (if c < 3 then (if c < 1 then 0x38948818051000020040533db8080a4404010148808000008ecc00000000000000000 else (if c < 2 then 0x3ef5df7e07deb30300bb855dd81770880802ee1101002029101000000000000000000 else 0x4aee35254928af94992110d1d9a4221a12226ee135324a4697a5490881dd9921101a91)) else (if c < 4 then 0x38948818071299efc0e25220601c4a440c010148808dddc6eeedb59dffdbb6331bbb3 else (if c < 5 then 0x929880091222399fde444722224808423f39010800812021001024042002001f7acc0c else 0x9399c8899273391133f1daddf9ec2a5a162b432835a327ffb31324bfa442449cce444c))) else (if c < 9 then (if c < 7 then 0x476600000000000000000000000000ffffffffffdfd6efee4fff662649cce444c else (if c < 8 then 0x101488080000000000000000001c4a440c028800010020299edc040522020080a4404 else 0x901080080dfdeffefdbbb8dddd81f7acc0c0389488180712910300fbd6606017708808)) else (if c < 10 then 0xfc10a67e7f82144103f04288207f7f5bbfbfc76b77e7f8214cfce44472222480840040 else (if c < 11 then 0xfd11ea889f82144103fe67aa267e3b5bbf3fc54b62c5f86546b47f447bbfbfe88f5444 else 0x1fffff7133fbfaddfdff7f59848ffffffffffdfd6efeff447aa227e0851040))))
def stT_3 (c : Nat) : Nat := 0x12570b39aa4f194aaa4c824aa90c8b400fce0b3
def stT_4 (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x135a31488027344a7100383c605a00b088d0340161ba5388026b8446d004d98e11200b4d0e0b4 else 0x151b9c068024c1380900588494124d4478c8b50135c27388020ba447126a93c50928070705894) else (if c < 3 then 0xaaa4c0304a02c424a2d00385e785a009af111c401361374a801c2e442d2aa4302c1a807288e0b4 else (if c < 4 then 0xf8e0b06955216202d404d9290e2009aed29c4aa94c0b04a02c404a71004d6894da009b31a254 else 0x155498068024ba382d0038382c420068b928b4016121816802a40380d002d382c1a5552588025))) else (if c < 8 then (if c < 6 then 0x1364aa388026c95271004d92dce2007a7058340135c2f488026c84881004942705a00b0dd1204 else (if c < 7 then 0x151c1c048026c982712aa428485a809ae119c400dd11a06802cc1447100554a605a009b218824 else 0x13623744802db8382d00403c601a007088e0c49a94f1816a026b54a7126a93c601a80b1111024)) else (if c < 9 then 0x165d223893521c322d405470705a009ce111c40161218069551191609404d90dd025552509025 else (if c < 10 then 0x1364ba3880242e160d26a93c5882809ad141c401364c038802b3840090034382c5200ab0928b4 else 0x7088e8b4011d29c168026c94c7126a9386412809b222024))))
def stT_5 (c : Nat) : Nat := (if c < 19 then (if c < 9 then (if c < 4 then (if c < 2 then (if c < 1 then 0x1364383809404d7088e175010978b0609405e7088e0b50161117200d404d6894e0b500e111c1615404d82e111c5 else 0x161ba2382d6aa428405836013549c300d404d6e70c0350135aa2380d40536e7080350084e18160d404d70890025) else (if c < 3 then 0x1466b44a714038447068b500d11201e094042447858350135c22384d404d9090e0b50149c1c282d66a23c605836 else 0x1427b44471404d8cd10025013529c302d4034382c4035013612f1609403444706855015e6b43809404d96d12825)) else (if c < 6 then (if c < 5 then 0x135a2538456aa9284018260135c2f442d6aa2284858260135c22383940527088e0b500e111c160540586894e025 else 0xe129c1609404d68bd20350135c22402d404d90e0e0b50135a2538554055848858350135a253819404d90a4e025) else (if c < 7 then 0x135bb44a716aa528405826017a6b44481404d6894e0059a90e14242d80588488582500d12a1382d403838605825 else (if c < 8 then 0x13e6b44a7140486e7058350135a2a4a71404d96d128b50109ba2160d404d6888d0350135a294a71404d80e111c5 else 0x101ba2380d404d74e111c501361253809405c6894e0b50162022380940579ad0e0b501362b4380940597088e025)))) else (if c < 14 then (if c < 11 then (if c < 10 then 0x136437382d40537088e0250136137442d405844601825013da22400966a23c5880b60161a25382d404744705835 else 0xe111c1e094054687018250135a23380d40526894e02501364b8380966a23864582600e111c160966a938509026) else (if c < 12 then 0xdd114260d40485e2c182501361344a0940506888e0e500d129c1615405c9ae111c500d911c160d404d80dd11c5 else (if c < 13 then 0x165c22382d4048842c1825014e01c200d40517088e0250135ba2300d404d689500250135a25385d404d8ce0e025 else 0x16da1c160d4056707058250135a25384d404d8494e0b500d111c180d4058485080b501362b4382d404d8070c035))) else (if c < 16 then (if c < 15 then 0x135c22381540537088e0b501359a538094058446058350136424380d404d90bc5825012201c060940586e88e035 else 0x139a22380d40526894e0b5013612f0609405552508035017a6b84471404d92e0e0b500e179c1609404d91085825) else (if c < 17 then 0x1361a23809404d6888e07500c911c1609404d9100e0250135a224009404d6894e0e500e111c1e2d405468705835 else (if c < 18 then 0x159a20060940554a5080b500d11201c09404d689500b50136338382d404d84d128b500e111e382d40507088e025 else 0x1359a5382d40588488182501728344471404d80d129c50149b9c280d403444705845013dc223809404b70885825))))) else (if c < 28 then (if c < 23 then (if c < 21 then (if c < 20 then 0x135a264a71404d84bc58350155c22382d4038447088b50135a244481405c9ed111c5015a6b44009404d9094e025 else 0x14da25380966a93c50803600e111c2a2d404d7070c0250135c25380966a23c5090b6014dc1c2009403444745835) else (if c < 22 then 0xd129c1e09404d84dd1035012109c160d40386e88e0b5013521c302d40507088e0b50135a31440940417088e025 else 0x13da22381540403c5080359a94f14202d805c9ad129c50136429380d404d90dce03500e111c2e0940506888e055)) else (if c < 25 then (if c < 24 then 0x13549c3009404d98d110350135c2238094037445c80350136425382d402b385058350162122160d403844709825 else 0x14dc1c202d40588088e035013da223835404d6890c0b50161214200d404d68a521c50161a224009404d6888d835) else (if c < 26 then 0xd0f18160d40385e8858250135a25381540536894e0b50135c1c302d40384470702501364b43809404d7094e0b5 else (if c < 27 then 0x135da2380d404d9108182500e1120160940487070582500d129c1e2d404d90bc1825017a6b44a716aa2302c1826 else 0x9a90e18160d804d709111c500d111a060940407088e025015a6b83809404d6ed112050171a223839403738605835)))) else (if c < 33 then (if c < 30 then (if c < 29 then 0x135c2f3809404d7088e0b5014a01c280d4034382c4835013da253809404f9ad1120501364a53809405844509835 else 0x9aa4e180609804d90bc58350155a25382d404d6488e02500d111c1c15404d92d0e0b50135a27380d404d6e70c0b5) else (if c < 31 then 0x136234440940569ae0e0b501364a2380940345c88583500b0e10160d404d9108583501365b8440940519ae111c5 else (if c < 32 then 0x9a94e181609804d9294e0b50136440380d6aa22c4058260161c2238094034447070d50088f18160d404d90d10025 else 0x135c223819404d70bce0b50135c223845403a7088e0b501365344409404d68bd20b5013521c300d404038601825))) else (if c < 35 then (if c < 34 then 0x135922382d404d6894e02500e0f14202d40384484e0b59a90e16202d804d668900250135c22385540345e785835 else 0x155118160d404d688900e50135c2944714049707058250135c374471404d7088e005013601c3009404d68c0e025) else (if c < 36 then 0x1364a2382d404d6890c0350161118160940527070a0250171c22382d404f9ae111c501365b8442d40344a707025 else (if c < 37 then 0x149c223809404d689521c5013529c300966a93858802600dd118160d40587088e0b50119c1c1609403844706825 else 0x135ba2302d404d70bd102501364224009405c6888e0d5))))))
def stT_6 (c : Nat) : Nat := (if c < 13 then (if c < 6 then (if c < 3 then (if c < 1 then 0x135c22385013009b2da221609804d6888c0b04c02c22284018260135a2944701300a135a22380980009ad129c16a01c2238405826 else (if c < 2 then 0x135a1c300c13009ad129c0609805d6888e0b04c029b4384018260171a22382c1300aad111c160d804d70d111c16c01a2238445836 else 0x13601c28401b4d4470c0b0609c04d6e88a1006c01a22385c182600dda22382c1b00a0d111c160d80586888e0b04c01a2238545836)) else (if c < 4 then 0x135a2240401300b088a10160d804d6ed111c16c0284d6888e0b600d111c161413006888e1306098042447058304c026b4445c8036 else (if c < 5 then 0x135a1c302c1b006888e0e0609804d6894e0b06c029b4384058360136122382c13009f35a22382d804d7088e1416c026b444701826 else 0x101a22380c13009a88e18060980569ad0e0304c026b4447ce02600d1120160c130090d0e0b06098042688858304c01a2f442c1826))) else (if c < 9 then (if c < 7 then 0x135a22382c1b009ad11201609804d90d0e0b04c019a2382c18260136134442c130000e111c1609404d689111c06c026b45e885826 else (if c < 8 then 0x13521c28405b006888a130609804d6688e0b04c026b44a70a0260135c1c284013009b01a223809a6a2385880b04e026b45e701826 else 0x161a22380c13009ae111c2009804d4470c0b06c02b4d687058360135a2238385b009b2da22060980519ad111c06c026b444601826)) else (if c < 11 then (if c < 10 then 0x13549c28401300b935a223809804d6888e0606c0004d688900250135a2f382c1b009ad111c220d8048447058304c026b44a88e026 else 0x135a2538505b006878a10160d80344484e0b06c026b8385080b600e111c160c13009ad111c2a0d804d6890a1016c02ecd6888e026) else (if c < 12 then 0x13e6b444701b009b2da22160d804d6888c0b06c026c8447058260135a2944701b009adda22380daaa2284058304e026b444701806 else 0xd111c1a0c13009ad111c0a09804d7088e1016c026b8447058260136122380c1300a4d0e140609805c6888e0b06c01b9c28405836)))) else (if c < 19 then (if c < 16 then (if c < 14 then 0x1766b444705b00a4d111c0609804d6e70a1016c01a22383c58269a90e14202c1b809ad12a2382d80586888e0b06c02334382c1826 else (if c < 15 then 0x9a88e14242c1380bcd111c160d804d84d110304c01c344470582600d111c16141b009ad17a20609804d8cd0e0b04c026b444706826 else 0x26b8447012809ad111c260d804d8488e0b06c02934385058369aa4e14200c13809ad11200609804d90d0e0304c026b44470b836)) else (if c < 17 then 0xd1117200c13009acd11c06098040385080304d3529c284058270135a2240701300bd35a22382d8034447068b06c0111e28405836 else (if c < 18 then 0xe111c282c13009ad17a2160d804d6888e0d16c026b4447070360149a22382c1b006888e0b0605804d6894e1004c026a438508036 else 0xd0e18160c13006894e0b06098055445080b06c026b4448058360136434382c1b009b09a22160d804f6888e0b04c026c038508026))) else (if c < 22 then (if c < 20 then 0x135a25382c13009b2111c0609804d6688e0b06c01ba22840583600026b844705a809b01a22380d804d6890a1006c02c2228405826 else (if c < 21 then 0x135a22284c1b006888e0b0609804d6e88a1016c029b4447018260135c22380c13009ad129c202d804d4a70a1004c026b438605826 else 0x136334380c134d4478a10160dc04d5270a1006c02e4d6888e0360135a22405013009adce14200d8021385080b06c01a22383c1826)) else (if c < 24 then (if c < 23 then 0x26b44a7012804470c0b0609804d4a70a1016c02b34382c182600d111c1c2c13009b2111c160d80516888e0304c026b444705826 else 0x15a6b4382c1300bd35a22380d80345e7058304c026b86888e0260135a2238141b00a335a22380980536888e0b06c026b844705836) else (if c < 25 then 0x136334382c1b006888c0b060980344478e0b06c028344470182600e0e14202c13009ad1222382d8034447078b06c026a238605826 else 0x9ed111c0609804b688858304c026b45e705826)))))
def stT_7 (c : Nat) : Nat := (if c < 2 then (if c < 1 then 0x135a222840583700d111c282c182700026b444701826013511c284058370135a22284018270135a2238405837013511c284018270135a22382c1827 else 0x88e14202c18270135a22384058270135a223850182700d111c202c18270135a1c2840582700d0e14202c182700026b4447058360135a2238505827) else (if c < 3 then 0x9a88e14202c182800026b4447058260135a1c284018270135a22284058270001a22382c182600d1114202c1827013511c284058270135a2238505837 else 0x135a1c284058370135a2238401827))
def wireAt (i : Nat) : Nat := fldM (dictB (i / 8)) 25 33554431 (i % 8)
def p1At (i : Nat) : Nat := fldM (dictP1B (i / 8)) 35 mpG (i % 8)
def p2At (i : Nat) : Nat := fldM (dictP2B (i / 8)) 35 mpG (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 95 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_0 : ∀ i, 0 ≤ i → i < 95 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 95 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 95 → wireDOK i = true := wd_0
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 95 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (ids &&& 127) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (ids &&& 127) :: stateWiresS n (ids >>> 7)
def packedSt : Nat → Nat → Nat
  | 3, j => fldM (stT_3 (j / 8)) 32 0xffffffff (j % 8)
  | 4, j => fldM (stT_4 (j / 8)) 39 0x7fffffffff (j % 8)
  | 5, j => fldM (stT_5 (j / 8)) 46 0x3fffffffffff (j % 8)
  | 6, j => fldM (stT_6 (j / 8)) 53 0x1fffffffffffff (j % 8)
  | 7, j => fldM (stT_7 (j / 8)) 60 0xfffffffffffffff (j % 8)
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := let p := packedSt s j; stateWiresD (p &&& 15) (p >>> 4)
def SS (s j : Nat) : List Nat := let p := packedSt s j; stateWiresS (p &&& 15) (p >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def Z (s : Nat) := bar dmC goalC mpG SD SS NN htAt idxH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 85 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 85 → Z 4 i = true := (range_split z4_0 z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 300 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 44 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 300 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 (range_split z5_192 z5_256)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 203 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 203 → Z 6 i = true := (range_split (range_split z6_0 z6_64) (range_split z6_128 z6_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 26 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := z7_0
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
def rootsOk : Bool := (List.range 8).all fun s => allowR.sublists.all fun zs => !(decide (zs.length ≤ s + 1) && coversP pairsG s zs) || foundH SS NN htAt idxH s (hk zs) zs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOk_true : rootsOk = true := by decide +kernel
theorem noRunSub {s : Nat} (hs : s ≤ 7) {ws : List Nat} (hnd : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ allowR) (hrun : RunD dmC (goalT &&& dmC) s ws) : False := by
  have hperm : ∃ zs, zs.Sublist allowR ∧ ws.Perm zs := by
    refine ⟨allowR.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : allowR.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hzs, hp⟩ := hperm
  have hrun' := Run.perm hp hrun
  have hlen := run_len hrun'
  have hcov : coversP pairsG s zs = true := coversP_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
  have hrok := List.all_eq_true.1 (List.all_eq_true.1 rootsOk_true s (List.mem_range.2 (by omega))) zs (List.mem_sublists.2 hzs)
  simp only [hlen, decide_true, hcov, Bool.and_true, Bool.not_true, Bool.false_or] at hrok
  simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isPerm_iff] at hrok
  have hchk : ∀ u ≤ 7, ∀ i < NN u, bar dmC (goalT &&& dmC) mpG SD SS NN htAt idxH u i = true := by
    rw [show goalT &&& dmC = goalC by decide]; exact checked
  exact bar_all (dm := dmC) (T := goalT) (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) hchk s hs _ hrok.1.1 (Run.perm hrok.2 hrun')
end T1
namespace T2
def dmC : Nat := 0x1ef7bde
def goalC : Nat := 0xa31082
def allowR : List Nat := [0x1e, 0x3c0, 0x7800, 0xf0000, 0x1e00000, 0x210842, 0x421084, 0x842108, 0x1084210]
def pairsG : List (Nat × Nat) := [(2, 1), (2, 7), (2, 12), (2, 17), (3, 1), (3, 23), (4, 1), (6, 1), (6, 7), (6, 16), (6, 21), (8, 7), (8, 23), (9, 7), (11, 1), (11, 12), (11, 16), (11, 21), (13, 12), (13, 23), (14, 12), (18, 16), (18, 17), (18, 23), (19, 16), (19, 17), (22, 7), (22, 12), (22, 17), (22, 21), (22, 23), (24, 21), (24, 23)]
def r1sG : List Nat := [2, 2, 2, 2, 3, 3, 4, 6, 6, 6, 6, 8, 8, 9, 11, 11, 11, 11, 13, 13, 14, 18, 18, 18, 19, 19, 22, 22, 22, 22, 22, 24, 24]
def r2sG : List Nat := [1, 7, 12, 17, 1, 23, 1, 1, 7, 16, 21, 7, 23, 7, 1, 12, 16, 21, 12, 23, 12, 16, 17, 23, 16, 17, 7, 12, 17, 21, 23, 21, 23]
def mpG : Nat := 0x1ffffffff
def NN : Nat → Nat
  | 3 => 8
  | 4 => 103
  | 5 => 328
  | 6 => 216
  | 7 => 26
  | _ => 0
def htT_3 (c : Nat) : Nat := 0xec77db7ec2c3c6d758164cf51d83c568efaadadc33732c4714125949
def htT_4 (c : Nat) : Nat := (if c < 3 then (if c < 1 then 0x2e2c3c925db29624963802368e592104eeb20139621e358a3169eb70165317f14e428f14698e10f9bef40c466390602a2302538d3021c7bd else (if c < 2 then 0x4ad0fc849b7a04422c94f420774240dba1b3e2fab73de40c63d17c9f39170753514997350199334e49e033554f631cdbdc31b547c2ffe793 else 0x7da593b75293fa6f3ea7d6bb66d16b4c70266783a762af8c46004d335d4f8135a0844058d25c256b301953fb40a4ec818d4e7c79c4cfd59e)) else (if c < 5 then (if c < 4 then 0xa299828a1f63f2a05e9b09cb83b79bab6779b88d0399a5d68982be909395d6c92dd64991c5831908205489faf1685ff07685127cf7e2f265 else 0xcdce75dcb01268c1dbe17c0bb949bf6aa15bdc0d8ebba11c4ba09bb0b98eccdb765df7b47eff7b0ffe3aabac59ca94d94da6589a5a375d1f) else (if c < 6 then 0xedb2947ecb4851ec54112e8a9dace86e5dae842994e7bce83e773e61e46befce359ff6e1ef425df57918de5bf73dcb7466da0bd52cf03946 else 0xfbf7560fa56b27f855a2bf7b27b5f623d41f60712bf5f1604)))
def htT_5 (c : Nat) : Nat := (if c < 10 then (if c < 5 then (if c < 2 then (if c < 1 then 0xfc79790bf6a450bc529b0928e8a08bf4c20882d2c07f4367071eb340648154063d6fa04fce3d03c30f802db194027e90301dd6cc006c40c else 0x21051861edf6711e4f9ba1cc00b21c234b41946a881832c6617e3efd17c3cdb15e108515af58d125d074125271a11de9a711a4958103ccbc) else (if c < 3 then 0x2e75b452d4700e2bf60da2aabc3a29b49432984fdc2909502288e1ba288c0fa25df83324c442e243ec7123fd78923fb6c92274aae222e340 else (if c < 4 then 0x35ec33135c7a4e35b5c5f35b062635a7289349008633b5557336f61c31cc0e3319d16e311804630e4dbb3013c733013bcc30127a92fa8eb8 else 0x3d014803ce486a3cced433b9b7fe3b0d2c13a8014139e354339e284c39dfab939b833d39a548b3996e5b399129f38788f7363ffb535ee3f1))) else (if c < 7 then (if c < 6 then 0x4318cf5425182241f8e4e41edbaa41e0d3741dec7741d64da419870f40ac3493f27b533f1129b3ec52153e796673e0c74e3db30203d86f91 else 0x50eeb76508ce224f9b1244f882d54ef89464e3fe7f4d2c0d34a9502e4a2427148e6fff48e67534843bc948342fc479581f4431c1e4400363) else (if c < 8 then 0x5ae14315a1504b58a7f545760dba575132e574d6115708b09567963355592855512db15387add5353f465265dae5192a6651755e6510139b else (if c < 9 then 0x674bafe673ea58670912065b81ec634608d62bb0cd61ee99b610633560a2f8e5fdc4a45e78b3a5d7c2af5d0d1425ce7be25b470205aeb28c else 0x7367bc8711973570d6c2570c06ec7050e296f52d6d6ef250b6cbe00e6cb89d56c3fdd06c2bd036a619b968d70ac67e430067d91d16775282)))) else (if c < 15 then (if c < 12 then (if c < 11 then 0x86b98008599260859294d850d1f683f53de8273589809e67b7e70eab7b9c71379a000778ab31b761f9a3760db5f74abd3573ee67873e379e else 0x91ae7078ecf99f8e903de8e781d08e65ecf8e5b6728e10eb88da7e128d6b5338c218ff8b7906f8a637f18a58f948a1ef4588cd76587b915a) else (if c < 13 then 0x9f1575b9e6dfc89deee969d9d4869c77d769c010109af84ea9934ce1974bd3f96fb0cb96e54bd95a58cc9484af2941361f940011e92a18e9 else (if c < 14 then 0xa9c1581a8564aba83efeba7defd4a75f331a6f0132a68d7f4a3e058ca3cba6ca3a8ec7a2eda11a113004a001b209ff3d579fc938e9f68075 else 0xb8607f9b8535aeb7b62e8b71828fb6f1a57b5b3ec7b57925ab549330b2ac983b2a9431b293e10b20954daf652beabf4466ab9be5eab25949))) else (if c < 18 then (if c < 16 then 0xc0520b6bffe30abff250ebf47379bf41c1abf33ae2bdc1bafbcfc313bc06b39bbec5eabb022a5b98eccdb97b938b960aa8b8b8579b87cb85 else (if c < 17 then 0xcb19a64c9f870cc9b44f5c9a1e28c7526c2c71f437c6ad566c56e27ec50c9a4c506af2c4b01c1c48307ac3427e1c33636bc16bba0c05bf47 else 0xd8c2334d8bbac9d87be02d81b3b3d6d173dd492793d23c875d184847d0f9b92d0a4f20cf7db70ce77e9acc915f1cc28a6dcbf4857cbb431f)) else (if c < 19 then 0xe7d09a7e72e84de7291f2e6edc6ce37d531e3700eae266442e077500df97f1fdf095cfdd07408dd01ca9db43673dad9959dad3e1bda9adfe else (if c < 20 then 0xfa1e7edf7dd579f68c645f67bb58f677f1ef5a2fadf415c07f3c32edf218444f1f3087f0fa237ef771a2eb53bcceb30f2be976f67e87a126 else 0xffacefcffacca3fdc5aa2fd4fa2efcecb7dfccf753fc4c484fbaf164)))))
def htT_6 (c : Nat) : Nat := (if c < 7 then (if c < 3 then (if c < 1 then 0x10468a20e94f830dfcb760d97bab0d5fdf60a319480a1ff200a13aaa09088a408b7fe7087a10906c4ddb069f7a004fce3d0138a63006c40c else (if c < 2 then 0x27d6e3624cc81421c2429205e0611ef8af21e4f9ba1a33b6e169e600165b2af15a0544148b97613061ac1291a5e125d07410f1f9e107f567 else 0x40fbf2c4073944406c8703f824b83c09235345e68f34108e4340e82433b5557324ba0530184182e069312dcb3ab2c15d3a2bc6a0827dd2a3)) else (if c < 5 then (if c < 4 then 0x52ecb9451e83f751ab86a51755e64def9164d1ae394b9215e4aa083749f2c14458c95d452516744bb79f44b194444a31e143c2613428c8a3 else 0x69521ed6796d17659777565812b960d65735fdc4a45edf4da5ea86e45e6d4875e03abf5df9c645d014635a0cbca59b4b9058bc38f537633c) else (if c < 6 then 0x77c24fa77ae42d7649783758d57c744507772d381972ce22872046af71c3d2b70b2ecf702426b6fb18346cc8eb96c920c36b307176af3b8a else 0x890955588f9b5488be47688b3c1987091038556da6854dc29844f3a083feae180bff8b80bd1f88095a7c7f65ec87ec95d97ccbb307c9339e))) else (if c < 10 then (if c < 8 then 0x9e240139cd9e1c9c1138997cc2b59640008951d5be94098129342bb19340af192ade6092051068fc473e8ed589c8e72f5e8b0c04b8a82734 else (if c < 9 then 0xaa61a38a985d1aa947e3ca8cc0daa7e3a74a6b9be3a645998a61c964a459e82a3d54aea23294ea1beb70a06bfc4a0514239ea07a69e2ad50 else 0xbe1d22ebe114b2bda21a2bd1d7cebb018a1b9d815ab88a68ab79de2bb406343b39b74dae81123ae1c197ac9592bac8aed1ac88e11ac4d106)) else (if c < 12 then (if c < 11 then 0xd2438b1d2004f5d1c63d2cf46c3dcb57985cb53ce1ca4af60ca48ea0c9a1e28c821ac7c7c9443c7c1b39c65dd32c595426c4c9a42c3dc9f3 else 0xe1925dde109e59e0bd66ce02d290df302c6de98195de11d62dbfddfddb62231dadd85dd76554ed6f47c7d6e06fad5ad0ded3947e5d32047a) else (if c < 13 then 0xf6fe582f5fae62f54611df50d98bf27959df2391f3f03cae7ef1c72aec5fe91eb48815e88ef5de7f0743e6457b4e5f2e9ae49c001e3554b5 else 0xff76417fdcf196fd562e0fbd1df1fb43656f98a0c2f910069f7ff219))))
def htT_7 (c : Nat) : Nat := (if c < 1 then 0xb041354a6b9be394624fb90d035388f9b54872ba4882e69746fb1834510f0872a9cb77270a9cf1d660c41920ff0107f5670cdcae8094a940 else 0xffa6035fb60f61f3947c8f368610f002620e749703e65dd15e218c41d15fe73c989674)
def htAt : Nat → Nat → Nat
  | 3, i => fldM (htT_3 (i / 16)) 28 268435455 (i % 16)
  | 4, i => fldM (htT_4 (i / 16)) 28 268435455 (i % 16)
  | 5, i => fldM (htT_5 (i / 16)) 28 268435455 (i % 16)
  | 6, i => fldM (htT_6 (i / 16)) 28 268435455 (i % 16)
  | 7, i => fldM (htT_7 (i / 16)) 28 268435455 (i % 16)
  | _, _ => 0
def idxH : Nat → Nat → Nat
  | 3, h => bsr (htAt 3) h 5 0 8
  | 4, h => bsr (htAt 4) h 8 0 103
  | 5, h => bsr (htAt 5) h 10 0 328
  | 6, h => bsr (htAt 6) h 9 0 216
  | 7, h => bsr (htAt 7) h 6 0 26
  | _, _ => 0
def dictB (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x39ce70040078020004010000003de0001e00000078000001e else 0x10bde1085e10842178421084210042103def781e003c0f0000) else (if c < 3 then 0x40000f2000000c6318c4f108421884210842788421082f0842 else (if c < 4 then 0x47800021484790a4210847bc8423c842108f2108423c842108 else 0x70000033cc6318c633cc6318c5294a528421091e423c8f2108))) else (if c < 8 then (if c < 6 then 0x8421e8421087a10842100001e80000039ce739ce7380e039ce else (if c < 7 then 0x87bdef43d087a1e84210f000084a10f425084210f7a1087a10 else 0xb5ad6b5ad6b02c0b5ad4f5294a5294f5294a52842109294a52)) else (if c < 9 then 0xf0000f78000039ee739ce739cd6b5ad681ad6b18c63d8c6318 else (if c < 10 then 0xf4210f7a10843c84211e21084f08421784000bc20001e07bde else 0xf7bde07bd0843de0001e94210))))
def dictP1B (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x77efdf8000001fc0000000000000000000fffc00007f000000007f000000007f else 0xfffc00007f1e000007ff000003c7800001e3c000ffffffc07c000fe03e00000) else (if c < 3 then 0x3f800000000f8078f1e7fe0000f3e0000079f00001fcf800001e03e3c780 else (if c < 4 then 0x1f00000003b061fc01d8306000ffffb0007fec18003b0fec001d830fe00ec1830 else 0x3e0000001ffb060fcf9d830fe7cec183f0077efd80000f1e0007d830fe03ec1830))) else (if c < 8 then (if c < 6 then 0xc1881fe060c4081ff062040818000007fc00000001f3bf7efcf9dfbf007c0fdfbf else (if c < 7 then 0xc1ffffffe0fc081ff07e0408183e00000c188103fe0c408103063fff81831fe040 else 0xff89f3e7ffc4f9e03f827cf9ffff0204fff88103fffc40813ff800001f8313e7c0)) else (if c < 9 then 0xfe00003fff0000003fff870fffffc387fc1fffff86007fffc307f870ff83fc3870 else (if c < 10 then 0xff88103fffc408103f9d83061fc00000ffe01e3c07f0000003f8000001fc1fffff else 0xffffffc07ffc08103ffc00001ff102040))))
def dictP2B (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0xfbaf5ef804850b44024285a201210200060a548302052001008005204000040d1 else 0x569bf7ebaa4df1b554a46dfa6a12346d15001226887dd7af7c26c285b213610208) else (if c < 3 then 0xa0442878d022040817eefdfbe1f75ab0e0fbad58707953a77c3ca9521cb36346d9 else (if c < 4 then 0xa9f48914506a54bc6835224414c9cb926a44e481251220e48a8110a1e340881020 else 0xf0450a1057ff6ecbabdb9f3ff5edcb92ef0d5ab78f86ad5bc6a7d2a5f353e91228))) else (if c < 8 then (if c < 6 then 0x200148100001034400000000000040d1000000007ffffffffffff7e5dec9efdf7 else (if c < 7 then 0xfbaf5ef84d850b6426c20410136102080090a1688048408001829520c08148004 else 0x5fbbf7efafddebc39582ddbae1f75ab0e0f2a74ef87952a4383ca9521ca12346d1)) else (if c < 9 then 0xf0452a78f82285082bffb765d5edcb92ef0d5ab78f822953c68110a1e340881020 else (if c < 10 then 0xf0452a78f82285083c1142841fedebd2ef0d5ab78f86ad5bc7c3562c41ec9efdf7 else 0xffffdf977cfac58a3e7d62c51e1ab1620))))
def stT_3 (c : Nat) : Nat := 0x986478848c8090f4013a2993012971130138c8b30138f0c30140c8c398807804
def stT_4 (c : Nat) : Nat := (if c < 6 then (if c < 3 then (if c < 1 then 0x8c8090e02a028cf303100495a646200323040740138c0b008024ae3031004666446200a32d7114 else (if c < 2 then 0x88888068027353231004a5a44020096c488040139f0c108023333031004e8a60024c32384015 else 0x11a02e2880232e2a51231c2430428096c48884986078800a027203231004f30304a00991d00c4)) else (if c < 4 then 0x119919188023b62231004e30401a008cb888540138c8c06930c8d10096320243412c632447885 else (if c < 5 then 0x119718168025c76a4500468284624636486885011969e18930c8c100d632024301a8098706084 else 0x11a2ad3280294e323100468ab8c2008cb4c8b4988070100a02620180d00473e4462008cb898c4))) else (if c < 9 then (if c < 7 then 0x138c0c0c93100d04016320223c028096d48834987060800a01718200d231a24384280926488c4 else (if c < 8 then 0x146719188027213231004b5c441a00624860840139e18008027192831004f6c4462009d10c884 else 0x138c8c108027b6303100526c4462009c648084986c68800a0271d1801004f7630424c40301805)) else (if c < 11 then (if c < 10 then 0x11d012188023192a5100476a4862009c6080940138c8c1280231e2231004e32302200a0606004 else 0x119e15008023404c0100516c4462008c98a8048c6090f10a023416a31261a1c2002808d00c944) else (if c < 12 then 0x13a4191880233c5c61004e5c60a2008d0500c4011a03c008024ae223100515c608200a53cc0c4 else 0x23416c3100465c7462006a486034011d111108028ad324100465a98ca008c6498c4))))
def stT_5 (c : Nat) : Nat := (if c < 20 then (if c < 10 then (if c < 5 then (if c < 2 then (if c < 1 then 0x138c0c1201404e3244608501196982801404e8c64608501196982219404e30302005011969a2801404e30304005 else 0x11a0241001404680e8400501192151001404686b86085011972318216318243840160119d151001404b5a444035) else (if c < 3 then 0x138c0c122140468060a0050119714223140466a446005011a22e222140463054a00501463982231404674b8c085 else (if c < 4 then 0x145711182140472c4460850119011180140518cb888c50119691181940222220101501190a02231404c8c806005 else 0x14e32d305140515a6088950119898220140495a6088050138c98182140539c60608501196a43221404c8e606085))) else (if c < 7 then (if c < 6 then 0x11cc111825404e304010150138c8c0405631a223840060119a911825404674b8608500c4c11100140465a64c145 else 0xbc90c100940466c4460050119f1118214019223050858c6090d100980464a646085011a22e302140466a447005) else (if c < 8 then 0x14e335223140465c4460450118c952221404e6a60880501190111825404e906060050119711182140465c60a0c5 else (if c < 9 then 0x138c8c1005404680648885011951828016320243010160119711182540475a4860850119898222140466a6488c5 else 0x145698200140465a98c0050118c131801404640447005011a0ae182140518cb8c0c501196981819661918201016)))) else (if c < 15 then (if c < 12 then (if c < 11 then 0x8c6090c100d80515a446095012d811020140515c606085011a22d32214046624460050119223100140495a446005 else 0x119b1118214031223040050119e2d3001404b8cd488050119019223140538c8088c501196992831404e5a60a005) else (if c < 13 then 0x119491182140518cb4c8c50119718202140465a84c8c5011a038100140465c6460850119c151001404650446005 else (if c < 14 then 0x118c91180d404b60444015011969d18014046624460850139a9118014046324468850145699182140463e446005 else 0x5888c100d40372230400501197181811404682b460858c6c90c1005804c403010150119718182140465c447085))) else (if c < 17 then (if c < 16 then 0x119c2d322140475a60a0050130c0c100d405196b488050119718182540465a64808501397182221401818203805 else 0x13632d280140465a6460850119d24100166181c2008060119798280140515a60609501256981801404e40446005) else (if c < 18 then 0x11e32d30516319223840160119698202540465a646095012e32e2221404e8e60608501196991811404632486085 else (if c < 19 then 0x139a981801402d30505005011969b2801404c36304015013cc0c1001404652606085012232e223140476a446005 else 0x11d0111801402e3040101501463ad304540468064608501397111821404e7e30400500b490c100d404632546085))))) else (if c < 30 then (if c < 25 then (if c < 22 then (if c < 21 then 0x12da910405403522305005013901818014046708c4005013e318182140478cd488c50119911180140467eb4a005 else 0x119aae304540488cb8c0c5008088c140166181a2010068c6088f1001804680d48805011e320223140466a548805) else (if c < 23 then 0x9c88c1001404638446005012d71104054046405488050119695280140518eb488c5011d7111821404e30301805 else (if c < 24 then 0x119918180163192234402698806020201804642446005011a0202201404680b4a0050139718182140475a608895 else 0x1196910a0140466a4468050119d38100166181820180601195191821404658446085012232d323140465cb4c145))) else (if c < 27 then (if c < 26 then 0x11a1991821404e4660400500d488c06014046384460850139699182140465a60980500b888c1421404e30304035 else 0x11a02e222140463044606501190111a0140465a80c9150119aae223140464244608501197152221631922304036) else (if c < 28 then 0x119a921801631a24304026011a219222140518eb4c0c5986c608020180475a446095011d718182140466060a005 else (if c < 29 then 0x1463192231404f9c606085011969816014046426488c50119b35223140465c8088c50118c94223140466a446035 else 0xc090c100540465c446885013918c10014046404460350144c9118214046404860050119a95180140465a4c6005)))) else (if c < 35 then (if c < 32 then (if c < 31 then 0x14a71818016320223808060119711180d40009c646084011a035180140463a44600500b8c0c1421404b5e441005 else 0x130d0c100940473048608501193111801402e223040350119b2e2231404e746040050119aae3031404660688805) else (if c < 33 then 0x124c111801404678446005011d698182540468ab4c00501192191821404c8c6460850119015180140467eb86085 else (if c < 34 then 0x1197121821404b5e444025011972030314046324460850119f2d1821402d323050850144c111825404680806005 else 0x11a0991821404b8eb488850118c9118254046606888850118b91182140466ab4c8c50119dae1821404632446045))) else (if c < 38 then (if c < 36 then 0x119718180d404f5c4460850139d0c100140465a80c8c5011971518214046684460050149a91180140467a446005 else (if c < 37 then 0x1191111001404e8860400500b8c0c100d40466cb8c0c500b4c100601404682606085011a02e1821631c22304006 else 0x11a1b518014046465440050119699180d4046324470858c8088d04018035243010150138c14180140465e6c8805)) else (if c < 39 then 0x11a12d300140465e6c8885011a235220140465c8cc085011969c22014046808c40050146718180140465a608035 else (if c < 40 then 0x138c8c1009404e304040050138c8c1001404f5c606085006090c100d404b5a4418058c8088c0601804686806005 else 0x119c8c100140516a44600501223192231661a18201006011a220220140465a7088858c6c88d1001804670646085))))))
def stT_6 (c : Nat) : Nat := (if c < 13 then (if c < 6 then (if c < 3 then (if c < 1 then 0x11e32d303043008cb4d91020180465a6088806c02316223040060118c91182003000119698280140465a8088c00c0004e30304005 else (if c < 2 then 0x119691180c03008cc0c111001802d303050800c0232d223440060118d11182003008c6488c10098046486060800c0264630304006 else 0x118c11182403008cfd68c1001802d223040300c023355a6060060118c11181003000119a9118014046344460804c0231822304006)) else (if c < 4 then 0x118c11182443008ce088c100180465a4460806c0232d2430400601196a0303003000119011180140465a6c88802c0232e5a446086 else (if c < 5 then 0x232e223042805a606080601804680b460800c0232d303018060118c111c2003008cb4a8c1001a318243040202e0233022304006 else 0x138c0c100803002c4460804058046606088100c0232d303040360118c9118080b008cb969818218046326088c10c029c630446086))) else (if c < 9 then (if c < 7 then 0x118c9118200b008cb4c140401804686b4c0800c0232d4660400600c0c11100403009118c111801804c303040202c0233830304006 else (if c < 8 then 0x119a91180803008cc0c11100580465a60a1100c000465c6060858c6888c100803809c6088c100180465a9088800c0274630304006 else 0x11a1ad182003008cb518c10018030223040100c028ad3044400600b490c10080b008cc088c020180518cb4c1100c0232d30504006)) else (if c < 11 then (if c < 10 then 0x1196a4302003008d1169110018047304460800c0233a5a6040060119a9118200300011969918214046404460200c0232d34441006 else 0x119698221003008cb888c100180465a6888804c0232d304440060119011182003008cb4d1110018046604460802c0232d28446006) else (if c < 12 then 0x6088c142003008c6c88c100180515a4460800c0232d304448060119711182013009c60602020180478c6088c10c028c65a446006 else 0x119c2d2220034c30304020201c04e303040100c02340304440060119f91182003008ce968c100180466a6088c00c023182a444006)))) else (if c < 20 then (if c < 16 then (if c < 14 then 0xd488c040403008cb488c10018046406088c00c0232d305060060119698222443008d11698100180465a60a0100c0271818201016 else (if c < 15 then 0x14e32d304443008cd488c020180465c6060804c028c65a6060060119691182403008cb8c0c100180465a4460400d18c9118201017 else 0x119718223043008cb4c8c10018018223040300c02318223018060119a9118080b008c6088d100180515a6060800c0232d32608886)) else (if c < 18 then (if c < 17 then 0x11951822200300911969822018046404460202c023385a6040060119699182013008cb488c12218046404460100c0232d30404006 else 0xb888c10080b008c6c88c02018046304460806c0232d303020060118c12182003008cb4c0c100180465a4470800c0232e22301016) else (if c < 19 then 0x11971118200b008c60a8c10018046466088800d18c111c2008070119698182403008cb4c91182180538cb488c10c0272d30444006 else 0xbcc11100803008cb4c0c12218046544460800c024465a4460060118d9118200b008cbcc110401804b8cb488800c0234030304006))) else (if c < 23 then (if c < 21 then 0x2319223042805c6060804058046464460800c0232f3044400600b4c10040403009cb488c100180475a6088800c0232e30301016 else (if c < 22 then 0x11969918080b008f19698222180465c6060802c0233a30444006013632d222003008cbcc11100980465a64c0c10c029c65a606086 else 0x1195181820030091196981801802f223040200c0169822284006011969b2220034630446880401c0465a6080202c0232f22301006)) else (if c < 25 then (if c < 24 then 0x6090c10080b008cbc88c1001804b5a4410100c0232d323040168c8088c040403808cfd691100180475a4460800c023355a608806 else 0x119211182003008f1969118218046744460800c0232d406088068c6088c100c03808d0cc0c100180465e4460804c0272d30304006) else (if c < 26 then 0x119698220c03008cac88c100180466ab488c00c0232d2a4440060118c142230030096b48880405802d223050800c0234430444006 else 0x118d1118080300a26088c100180465cb4c1110c023ad3030400600b4c11100c0300a318c111801804680b488800d18d9118200807)))))
def stT_7 (c : Nat) : Nat := (if c < 2 then (if c < 1 then 0x118c111820100701196981820101701196981820080700b4c0c10080807011969818080807000231822304006011969118201017011969118200807 else 0x11969822201007000232d303040060118c11182010170118c1118200807000232d22304006006088c100808070118c1118080807000232d30444006) else (if c < 3 then 0x1196982220101701196982230400701196982220080701196981820100700b4c11100808070119698220808078c6088c10080808011969118201007 else 0xb488c10080807011969118080807))
def wireAt (i : Nat) : Nat := fldM (dictB (i / 8)) 25 33554431 (i % 8)
def p1At (i : Nat) : Nat := fldM (dictP1B (i / 8)) 33 mpG (i % 8)
def p2At (i : Nat) : Nat := fldM (dictP2B (i / 8)) 33 mpG (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_0 : ∀ i, 0 ≤ i → i < 84 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 84 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 84 → wireDOK i = true := wd_0
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (ids &&& 127) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (ids &&& 127) :: stateWiresS n (ids >>> 7)
def packedSt : Nat → Nat → Nat
  | 3, j => fldM (stT_3 (j / 8)) 32 0xffffffff (j % 8)
  | 4, j => fldM (stT_4 (j / 8)) 39 0x7fffffffff (j % 8)
  | 5, j => fldM (stT_5 (j / 8)) 46 0x3fffffffffff (j % 8)
  | 6, j => fldM (stT_6 (j / 8)) 53 0x1fffffffffffff (j % 8)
  | 7, j => fldM (stT_7 (j / 8)) 60 0xfffffffffffffff (j % 8)
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := let p := packedSt s j; stateWiresD (p &&& 15) (p >>> 4)
def SS (s j : Nat) : List Nat := let p := packedSt s j; stateWiresS (p &&& 15) (p >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def Z (s : Nat) := bar dmC goalC mpG SD SS NN htAt idxH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 103 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 39 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 103 → Z 4 i = true := (range_split z4_0 z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 328 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_64 z5_128)) (range_split z5_192 (range_split z5_256 z5_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 216 → Z 6 i = true := (range_split (range_split z6_0 z6_64) (range_split z6_128 z6_192))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 26 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := z7_0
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
def rootsOk : Bool := (List.range 8).all fun s => allowR.sublists.all fun zs => !(decide (zs.length ≤ s + 1) && coversP pairsG s zs) || foundH SS NN htAt idxH s (hk zs) zs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOk_true : rootsOk = true := by decide +kernel
theorem noRunSub {s : Nat} (hs : s ≤ 7) {ws : List Nat} (hnd : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ allowR) (hrun : RunD dmC (goalT &&& dmC) s ws) : False := by
  have hperm : ∃ zs, zs.Sublist allowR ∧ ws.Perm zs := by
    refine ⟨allowR.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : allowR.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hzs, hp⟩ := hperm
  have hrun' := Run.perm hp hrun
  have hlen := run_len hrun'
  have hcov : coversP pairsG s zs = true := coversP_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
  have hrok := List.all_eq_true.1 (List.all_eq_true.1 rootsOk_true s (List.mem_range.2 (by omega))) zs (List.mem_sublists.2 hzs)
  simp only [hlen, decide_true, hcov, Bool.and_true, Bool.not_true, Bool.false_or] at hrok
  simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isPerm_iff] at hrok
  have hchk : ∀ u ≤ 7, ∀ i < NN u, bar dmC (goalT &&& dmC) mpG SD SS NN htAt idxH u i = true := by
    rw [show goalT &&& dmC = goalC by decide]; exact checked
  exact bar_all (dm := dmC) (T := goalT) (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) hchk s hs _ hrok.1.1 (Run.perm hrok.2 hrun')
end T2
namespace T3
def dmC : Nat := 0xf7bdef
def goalC : Nat := 0xb39083
def allowR : List Nat := [0xf, 0x78000, 0xf00000, 0x421084, 0x842108]
def pairsG : List (Nat × Nat) := [(2, 0), (2, 1), (2, 7), (2, 12), (2, 17), (3, 0), (3, 1), (3, 23), (5, 0), (5, 7), (5, 15), (5, 20), (6, 1), (6, 7), (6, 16), (6, 21), (8, 7), (8, 23), (10, 0), (10, 12), (10, 15), (10, 20), (11, 1), (11, 12), (11, 16), (11, 21), (13, 12), (13, 23), (18, 15), (18, 16), (18, 17), (18, 23), (22, 7), (22, 12), (22, 17), (22, 20), (22, 21), (22, 23)]
def r1sG : List Nat := [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 8, 8, 10, 10, 10, 10, 11, 11, 11, 11, 13, 13, 18, 18, 18, 18, 22, 22, 22, 22, 22, 22]
def r2sG : List Nat := [0, 1, 7, 12, 17, 0, 1, 23, 0, 7, 15, 20, 1, 7, 16, 21, 7, 23, 0, 12, 15, 20, 1, 12, 16, 21, 12, 23, 15, 16, 17, 23, 7, 12, 17, 20, 21, 23]
def mpG : Nat := 0x3fffffffff
def NN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 167
  | 5 => 259
  | 6 => 41
  | 7 => 1
  | _ => 0
def htT_2 (c : Nat) : Nat := 0x9e0e286
def htT_3 (c : Nat) : Nat := (if c < 1 then 0xf9bdbdbf6028f7f600cdbeee98c1d66f6f4d4146c2af4b65fa7c5221a2e58185e6190348c0136406c808232a2f41a3b3d613c11a810d27b3 else 0xfafc909f9bf511)
def htT_4 (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x16c07281472364138fd931324c2011d54030f8df0008eb31308b01a2044981d031ca37022af6101dda5301bcc6c01b6d9b00cd0120031d96 else 0x2c381092bb47322b810e7267f89c24defc324c828d23e00622205d4b1f9a2151c19aa11b8c7341b4a21c1a3b3d61a30f6818c18a816f08eb) else (if c < 3 then 0x42e86fc42dbd4940643f43fa80213ecae8738143e23493c6e34867dd33c43e931a463131138bc30ad9d8305b3ec2faba9c2ed31ca2d23df2 else (if c < 4 then 0x5ec032d5e133715d4e4cc5c136c85b8b76259fd2d45987cb056fa3955430538518fbba4f9ca1c4844a8f4842e734786af843f7513433b2cf else 0x6e1b5996df40e16d7a5f76d6cb346c7d56e6c3c20f6a0aed06816be966e9e03661df27638793961be4ef61b75a261345da608a7bc5f46337))) else (if c < 8 then (if c < 6 then 0x8cc622488f3a5688bb52387bdec5874dda2867f197862ee97850d08084a9e9284410da7c1726a7b09a737a70585795b29075c8699740592f else (if c < 7 then 0xa7ef3bda7668c7a4d09d0a22371ca0ed4ad9ea90649e269839d93d6f9bc13be98cdcaa9899b7f982ee3694b236890eab1a902b39f8d2829e else 0xc1d4d7bc15f698c07ab56c01f3bfbfe0a94bf3590fbcbf872bac7761b9ba6c9b98144db90bd6ab8cd241b7ee4a9b455cd5b4540b9ad2c535)) else (if c < 9 then 0xe0ef3e9dd7e2bcdc126c0dbf92b7dbf769bda36309d90a668d88e7b4d87b9a0d6f1c52d556900d2d391ecd6ea4bcd2ddc4cd0c08bc313703 else (if c < 10 then 0xf7d6231f63ba2ff5f8489f2da429f2977fef1fca4cf0efd42efb1316ee23cdcedfc824ed9c924ec10339e7b7bc9e420ea9e37d971e15dcab else 0xff98b2bfc9b076fc6668dfa40795f95b236f8c741df868cf9))))
def htT_5 (c : Nat) : Nat := (if c < 8 then (if c < 4 then (if c < 2 then (if c < 1 then 0x1133eb20f3aeab0be24b10b4df020b439c90a9e3b70949ee00895058086043007cb02f06c958005ea39303de08601b6d9b0118fca0031d96 else 0x21b68d11f2af871cec95b1c57bff1b038d41a30f6819f13c3186ac56181416b16104a215b501213a18301281547120e23311d54031195f2c) else (if c < 3 then 0x3427e8332a2e7e30e26ea2d23df22a887cc2a19f0a2990687288297a286957127354d9270e11726a8ddd255b13b253d1e12523dd825221bc else 0x4482275446c5bf43fbd3c432109f42fd27042c02bf42a786542a6eb63f3c3b33f22faa3b811ba3b2756d38c3963374e7fd37273453493c6e)) else (if c < 6 then (if c < 5 then 0x4d7433e4ce07c34ca20504c8292d4bdeecc4b085744ae778d4ae18bc495c8b74788d1d467bc854642a0945e143b458e7fd452ba9d44e87e4 else 0x5e83e305cfc4425c4f7415b25dee59daad8599f0b957db66e56ab9a554507f75342c5e5215e3451dacc3506f8d64fd4cbf4ec88154e657c8) else (if c < 7 then 0x6e1f2676c7d56e6c258576816be96704d5666f78c566df99566bbe0d66a2a0465445c263efabb635ba8961ec3c9608034e60014175f94eda else 0x814269b7fb2a767dbe78f7db12fe7ae52987abdde079d281f7985f0d77fdceb775f148764e91375d080075c869974df25372613166faa3bd))) else (if c < 12 then (if c < 10 then (if c < 9 then 0x90b161990271238d1de308b8cbc28b737b98adb4e38aa6afa8927c4987f59a887d3772878a6c5853aca0847be9c84067b983e67c9815a532 else 0xa360f91a2b27d1a1feba4a079b9f9ea90649dce36d9ad3ae49aba6db9971c2497928ae97320cb965969b95ad0c69439f0c9289c8a910add9) else (if c < 11 then 0xafac298aec7307ae9cc12ad8f011ad2c535ad036f7a94cc51a84dcf0a839781a756058a731716a678feda53e1e9a530d58a4b6283a3bf338 else 0xc2770c6bfe0a94bef31babd6ef94bd30450ba78d71b893b73b7460bab71ec02b6a5118b6469f4b41972ab3a9e4cb340e58b08eaafb0754f9)) else (if c < 14 then (if c < 13 then 0xd237980d21e577d1e6044d0b8acfd09f6c6cfa9cb8cda901ecd6bbfbcccbb26ccb271dcafca02ca0ef9ec7383bbc415cafc29f122c285db1 else 0xdddce89ddac35bdd8c5b7dc5dfd8db9d899db55bdedad8fd3d955ec0d88e7b4d87102fd85797ad72bcf2d6ec02ad38be57d372a4ed27339f) else (if c < 15 then 0xeb57a91ead492dea8bbb5e8d4c84e790b36e7144f0e6be890e58f4ebe4f844ae3bb951e21bfd8e1f87cbe0f1af4dfcdb9bdf9d61ddf31360 else (if c < 16 then 0xfab6a64f9df820f9daf62f7ab52df732b58f657056f5f8489f4d81a5f417a66f373e23f119edef0eb1fceff7a0fee78b5eed0079aec078f3 else 0xff8e6bdfc9b076fb2f439)))))
def htT_6 (c : Nat) : Nat := (if c < 1 then 0x66df995661747c635ba89613ec8c5edfb335cfc44251bfb794ca20504c3d0ea4ae18bc495c8b74459f5a3f3c3b33f22faa31ff7a51a30f68 else (if c < 2 then 0xd648951c40fdb9c3e8901befb321bef31baba78d71b749d88b550378afac298a9aae6f9d7b31895099ed8adb4e37dbe78f764e9136ae13f2 else 0xff8e6bdfc6b979f7ab52df657056f4d81a5f0eb1fcf080b79e0bd3cfda358fa))
def htT_7 (c : Nat) : Nat := 0x635ba89
def htAt : Nat → Nat → Nat
  | 2, i => fldM (htT_2 (i / 16)) 28 268435455 (i % 16)
  | 3, i => fldM (htT_3 (i / 16)) 28 268435455 (i % 16)
  | 4, i => fldM (htT_4 (i / 16)) 28 268435455 (i % 16)
  | 5, i => fldM (htT_5 (i / 16)) 28 268435455 (i % 16)
  | 6, i => fldM (htT_6 (i / 16)) 28 268435455 (i % 16)
  | 7, i => fldM (htT_7 (i / 16)) 28 268435455 (i % 16)
  | _, _ => 0
def idxH : Nat → Nat → Nat
  | 2, h => bsr (htAt 2) h 1 0 1
  | 3, h => bsr (htAt 3) h 6 0 18
  | 4, h => bsr (htAt 4) h 9 0 167
  | 5, h => bsr (htAt 5) h 10 0 259
  | 6, h => bsr (htAt 6) h 7 0 41
  | 7, h => bsr (htAt 7) h 1 0 1
  | _, _ => 0
def dictB (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x1c000008003c040000003def000007800002000000e000004 else 0x2c007816000008421004000f02000401000000739ce038007) else (if c < 3 then 0x18c6318c0318c0f7bde07bde003c00781e00200f0008078000 else (if c < 4 then 0x23084210e421084211e42108c210842100421080001e400000 else 0x4000001ce739ce739c0701ce723c84791e42308f2108478000))) else (if c < 8 then (if c < 6 then 0x43d087a1e84210f0000862108421087a10843108421080000f else (if c < 7 then 0x63c842318c631884210c210845bd6b5ad6b5ad685ad6b02d6b else 0x781ef7bc0f781e0001ef00008780003bc00011e00000c7b18c)) else (if c < 9 then 0x7a10843d00021e80000f39ce779c003bc8f7bde42108f20000 else (if c < 10 then 0x7bd0843de4211ef001ef780007b18c63d0f7bde87bd0f4210f else 0x1ef7bd0f7bde0))))
def dictP1B (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0xff000000000000fffffff00000003fc0000000e0000000007c00000001f else 0x3c00003fc0f000000003f00c03800f00000ff03c00003800f0000000000ff3fc7c00000001f) else (if c < 3 then 0xff3fc00003fcff0003fffffffc0ffffff0003c00003fc0f00000e003c000007c0f0000000 else (if c < 4 then 0xffc000007ff0000001ffc000003fff000000fffc0000007ff0000001ffc000003fff00000000 else 0x3f03fcff1ffc0ff3fc03f03fcff1fffc00003ffff00000ffffc000007fff0000000))) else (if c < 8 then (if c < 6 then 0x3f00c03fc0fc0300e003c00000000fc0300e003f00c03fc0fc0300ff03f00c03800000000ff else (if c < 7 then 0xffc000007fffc0300fffff00c0383f0000001f03ffffff800ffffffe003ffffff8000fffffe0 else 0xfc3ffffffff0fffff00fc000003fff000000e0fc0000007ff0000001ffc00000003ffc0300ff)) else (if c < 9 then 0xfff00c0383ff00000e0ffc0000003f03fcff1ffc0000007ff0ffffffffc0000007ff00000000 else (if c < 10 then 0xfff00c0383ff000001fffc00003ffff0000000fff00c03fffffffffffffffffff83ffc0300ff else 0xffffffff83fffffff00))))
def dictP2B (c : Nat) : Nat := (if c < 5 then (if c < 2 then (if c < 1 then 0x11c44110404404411731100000040304cd336f000110458c000000000000110458c000000000 else 0xc551558c031104400000000000000044116300000000000000000001dd775ddfc471545573) else (if c < 3 then 0x60cdd3758d8026499631dd775ddfc77599661c11c55155cc47110441011c4411040471104410 else (if c < 4 then 0x1d1224887077599661c1d1334cdfc74489221c1d1224887030489220c000110458c000000000 else 0x8220080201f77fdff7f7ddee7b871b06edbb6f1dd775ddfc77599661c1dd6659870471104410))) else (if c < 8 then (if c < 6 then 0x93e55957ce4f912449093e44912424c8020090822118478e08802008082200802020884611e3 else (if c < 7 then 0x9ff66d9a727cc8b229c82200802027cc8b229cf3eddb77cf8bb76dde3e2299a678f88a6699e3 else 0xee3bbeefbfb8eabaa8ce2299a678f88a228880e2299a678f88a228880e2288a22027fd9b669c)) else (if c < 9 then 0xe2288a220388a228880e2288a2203ffffffffff3eddb77cffceefbbffff3aaeaa73cca228890 else (if c < 10 then 0xf3eccb3243fffbbee9cf3eddb77cfcfb32cc90ff3aaeaa73b8eefbbefee3aaeaa3388a6699e3 else 0xfffeefba73fffbbee9c))))
def stT_2 (c : Nat) : Nat := 0x1d9e2
def stT_3 (c : Nat) : Nat := (if c < 1 then 0x8c8419bb361cdcab446f54a23727809b970acdcab2c6f508d3 else (if c < 2 then 0x88f509b85654dcb84a6ed4a13769909c33640dd29466f508b3 else 0x1eb7526e55233))
def stT_4 (c : Nat) : Nat := (if c < 10 then (if c < 5 then (if c < 2 then (if c < 1 then 0x98f54a1472e15a1492e4d83478a5083472a542147299083472c972b472ad4a14 else 0x74a4e90498a4d9448c6c99048ee55a1472c14834991cd9348e84a83472b95a14) else (if c < 3 then 0x7698d9047a9908347aa4d9247298f03400e5c2b372a5083490e54a14986c98b4 else (if c < 4 then 0x7ac14834911dca1472b8d8c47aa508247ee5b2b48ee5803472acd9247cf549b4 else 0x72a4f0347ae5c294726c80847ad14904a2e54a1498d9590472ad08248ee50834))) else (if c < 7 then (if c < 6 then 0x88f4d90472d97ab492e4d90472ad21b472a5099476a4d9047aa5083472845834 else 0x7ac94934a0a5095498f531b45cacd95472b929b48ef5083498f5b1b472a8d934) else (if c < 8 then 0x98f949b47aa4d844a0e532147aa50934729908147a6c80d472a509449cf54a14 else (if c < 9 then 0x72e159b472d972b472a5180472c948f498f5b29472a8e90472e1b2b47aa51a14 else 0x8e9d08348f05083474a50834a0e5829472b959b4526ca13498e5b2b498f549b4)))) else (if c < 15 then (if c < 12 then (if c < 11 then 0x72e15a94991d083482a4c904991de9b470a4a83442546834a0e54a1472a50814 else 0x72acb9047aa50954a11dca1472dd483472b0d93488e5083472e1303490e571b4) else (if c < 13 then 0x7ad8d93498a509347aa4e10472a4b0347ae5321498c94934a0f54a1472e172b4 else (if c < 14 then 0x728448347a98d9347ae5829472cd493472ace10472e1483472c5483472846834 else 0x7ad8e9047ad949347ae148347ab549b472a908346caca90472d929047ae54a14))) else (if c < 18 then (if c < 16 then 0x72d9593472e158349ee559b48ef5ca147aa4d93472a508c472d508349cf549b4 else (if c < 17 then 0x98d8d9349d1d08348c6c98348ef4d93472a4d8f472a510349a6c80b47aa519b4 else 0x5284a0344c84a83472d95a1456a5095472a52a147a6c98b49f21c9b472d95904)) else (if c < 19 then 0x7aa53a1482f54a1460a4a8348c6c803472ad32149898d934726c38147aa509d4 else (if c < 20 then 0x72c15a9498d949345284a834726c4034526c98448aa508347a6c80b472a4d134 else 0x72e1590498a4d93498f59294a0e5c29472c1303474a4d93480a4d934)))))
def stT_5 (c : Nat) : Nat := (if c < 16 then (if c < 8 then (if c < 4 then (if c < 2 then (if c < 1 then 0x72a4d9018b323b9360d663f526c1ab96a6c80358ee571b06a01ca6420d1caa36401a8072ad4a14 else 0x72a4b9006b31ea9360d5caf526c82bd5ca4d835a0fdca936b1dcb2200d63bd726c82b95284c035) else (if c < 3 then 0x72a508506b4262936415ca942541ab95cacd8358ee509006af5929200d403960a41a3970b94835 else 0x72a508300ae59292641683952841acc72a4d9356c6ca9006a01ca9420d1ea942401ab95ca4d935)) else (if c < 6 then (if c < 5 then 0x526ca9306b35eb9526d5ca9424c82a63654803572a4e1006ae5b2b364155a9365482b95294d905 else 0x7298d9306ae55a9364d5cab4c6c82808ee508347aa4e9b20aa4d94200d66cc526c82b96c6c9835) else (if c < 7 then 0x72d8d9006aa4d95200d5cb252381ac5526c80356ca4a9006af54a7364160bd526c82807aa50834 else 0x72d931006ae549f200d5fb964a41acd526c983572d95a920ae5b21360d5fbd72a4daa9426ca835))) else (if c < 12 then (if c < 10 then (if c < 9 then 0x72ad49b20b39ca9360d5cb63a401ab96ca4983582a4c1006ae56a9360d5cac36401acf72a4d835 else 0x98f549b20ae55a9426d5ca9364c1ad072b949b57ee54a106af149b200d5ca9506c82b94c6c8035) else (if c < 11 then 0x7ae54a106b41cb25241639b2a401ab95cacd905a131ca936ae54a3360d663252401ab94c84d835 else 0x72c149b06ae5b29200d63b9566c82d072a509059aa4d9006af5b1b200d67c7726c1acc52848035)) else (if c < 14 then (if c < 13 then 0x526ca9320af531b200d66cc72a4dab9526c803590e549b20ae5b29420d5cb352401ac7726c9835 else 0x72a509d06a01cae566d1ca94c841a8098f549b47aa4d9306ae4d93160d5ca9426c1ab96c6c9905) else (if c < 15 then 0x72acd9004af5b29200d63b936401ab9528450350141ca9429223b936415ca6364c82bd526c8025 else 0x7aa509b06ae5b2b200d5ea936401ab93640583572a53a106b05ca9420d63b9426c1ad172a4d905)))) else (if c < 24 then (if c < 20 then (if c < 18 then (if c < 17 then 0x72a4d9920b31eb9526d5cb852841ab964b9483572d949320ae5c29200d5eb95ca4dacd526c9905 else 0x8ef4d9006ae549b220d5cae52841abf72d8d8357ea4d9506ae549b26415eb964a482cc72c94835) else (if c < 19 then 0x72bd72936b1dca9420d5fb94c6c1acc6c6c80357ee55a936b35ca9360d5eb9528482cc72a50835 else 0x72a4d930aae549b2841662636401acc56a4d90500e5c290691dc9b264168396c6c82d0526ca905)) else (if c < 22 then (if c < 21 then 0xa0e549b26ae55a9420d5ca936381ad07298d9057aa4d9320ae4d93202d5ca636400acc526c9835 else 0x7ee549b06af9ca9360d66bd526c1ab95268803500f5ca9428e549b26015fb96ca41ab9526c9035) else (if c < 23 then 0x8f04d9006ae949b200d602936401acc6ca4803572bd5a936ae54a1060965b936401aa936402035 else 0xa0e54a136a01ea9364d2839526c82b968a4803572a4d9002b3149b200d68396ca482c74e6c8035))) else (if c < 28 then (if c < 26 then (if c < 25 then 0x72d971b06ab949b2a0d5ca93a4002bf7aa4d83572e1b1b06ae54a4360d63bf726c1a9b2a406835 else 0x7ae5b1b20af549b2a416847726c82cc72d8d83598a4d9506b11c9b200d5caf526c1acc8e6c8035) else (if c < 27 then 0xe5b2b208e5726360d6539526c1abf72a4d93572b95a936ae5b32200d59292a401acd72a4d905 else 0x7ae531b20ae592b52416139526c1acc7298d8357298d8706aa5095200d663956a4dad07aa4d905)) else (if c < 30 then (if c < 29 then 0x72e1b2906b39ca9420d5cae36281acc526c990572c949306ae549b20195eb9526c9ab964988035 else 0x72e149b06ae549b080d5cb65ca41ab95284983572a501b06ae5321200d5c9b20341ab956a50905) else (if c < 31 then 0x72a4d8706ae4d97200d5c9b20241ab95ca4d8357ae5b2920b31cb6520d5f39526c82b9528d0835 else (if c < 32 then 0x72c14a106afdca9340d5eb95284dab964a4803572c149006af5ca93641402942541a4c72a4d835 else 0xe54a1200d404c526c9a3964a50835))))))
def stT_6 (c : Nat) : Nat := (if c < 3 then (if c < 1 then 0x72a509b200d80394c6c803500e55a936415cb2526c803600e5b1b200d40293654803572a4d93200d800072a50834 else (if c < 2 then 0xe54a1360d6839526c803600e549b200d5ca93640283672a4d95200d80396ca4803572a4d98200d8039526c9835 else 0xfdca9360d5cb6526c80367ae549b200d9fb9526c803600e549b2641403d526c8035011dc9b200d5ca936401806)) else (if c < 4 then 0x72b949b200d9ca94e6c803682e549b200d9ca9364050360141ca93641404c526c803572a4e9b200d9ca94c6c8036 else (if c < 5 then 0x72a4d900609803964a4803500f5ca93641404c72a4d83500e5729360d5cab526c80368ee549b200da639526c8036 else 0x3952848035)))
def stT_7 (c : Nat) : Nat := 0x39526c8035
def wireAt (i : Nat) : Nat := fldM (dictB (i / 8)) 25 33554431 (i % 8)
def p1At (i : Nat) : Nat := fldM (dictP1B (i / 8)) 38 mpG (i % 8)
def p2At (i : Nat) : Nat := fldM (dictP2B (i / 8)) 38 mpG (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 82 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 82 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wd_0 : ∀ i, 0 ≤ i → i < 82 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 82 0 = true)
private theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 82 → wireDOK i = true := wd_0
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 82 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := wireD_ok_all i (Nat.zero_le i) hi; simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (ids &&& 127) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (ids &&& 127) :: stateWiresS n (ids >>> 7)
def packedSt : Nat → Nat → Nat
  | 2, j => fldM (stT_2 (j / 8)) 18 0x3ffff (j % 8)
  | 3, j => fldM (stT_3 (j / 8)) 25 0x1ffffff (j % 8)
  | 4, j => fldM (stT_4 (j / 8)) 32 0xffffffff (j % 8)
  | 5, j => fldM (stT_5 (j / 8)) 39 0x7fffffffff (j % 8)
  | 6, j => fldM (stT_6 (j / 8)) 46 0x3fffffffffff (j % 8)
  | 7, j => fldM (stT_7 (j / 8)) 39 0x7fffffffff (j % 8)
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := let p := packedSt s j; stateWiresD (p &&& 15) (p >>> 4)
def SS (s j : Nat) : List Nat := let p := packedSt s j; stateWiresS (p &&& 15) (p >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def Z (s : Nat) := bar dmC goalC mpG SD SS NN htAt idxH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 18 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 167 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 39 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 167 → Z 4 i = true := (range_split z4_0 (range_split z4_64 z4_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 259 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 259 → Z 5 i = true := (range_split (range_split z5_0 z5_64) (range_split z5_128 (range_split z5_192 z5_256)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 41 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
def rootsOk : Bool := (List.range 8).all fun s => allowR.sublists.all fun zs => !(decide (zs.length ≤ s + 1) && coversP pairsG s zs) || foundH SS NN htAt idxH s (hk zs) zs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOk_true : rootsOk = true := by decide +kernel
theorem noRunSub {s : Nat} (hs : s ≤ 7) {ws : List Nat} (hnd : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ allowR) (hrun : RunD dmC (goalT &&& dmC) s ws) : False := by
  have hperm : ∃ zs, zs.Sublist allowR ∧ ws.Perm zs := by
    refine ⟨allowR.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : allowR.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hzs, hp⟩ := hperm
  have hrun' := Run.perm hp hrun
  have hlen := run_len hrun'
  have hcov : coversP pairsG s zs = true := coversP_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
  have hrok := List.all_eq_true.1 (List.all_eq_true.1 rootsOk_true s (List.mem_range.2 (by omega))) zs (List.mem_sublists.2 hzs)
  simp only [hlen, decide_true, hcov, Bool.and_true, Bool.not_true, Bool.false_or] at hrok
  simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isPerm_iff] at hrok
  have hchk : ∀ u ≤ 7, ∀ i < NN u, bar dmC (goalT &&& dmC) mpG SD SS NN htAt idxH u i = true := by
    rw [show goalT &&& dmC = goalC by decide]; exact checked
  exact bar_all (dm := dmC) (T := goalT) (pairs := pairsG) (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) hchk s hs _ hrok.1.1 (Run.perm hrok.2 hrun')
end T3

theorem low_T1 : Lower D_r1 R10 goalT 8 := by
  intro p bank hr ha
  by_contra! hlt
  have hnc : ¬ IsConst D_r1 goalT := by unfold IsConst; decide +kernel
  obtain ⟨s, ws, hs, hnd, hprop, hsub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hall : ∀ w ∈ ws, w ∈ T1.allowR := by
    intro w hw; have hm := hsub w hw; have hp := hprop w hw
    simp only [R10, D_r1, T1.allowR, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hp.1 | decide
  exact T1.noRunSub (by omega) hnd hall hrun

theorem low_T1p : Lower D_r2 R10 goalT 8 :=
  lower_iso [(0x3e0, 5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T1

theorem low_T2 : Lower D_c0 R10 goalT 8 := by
  intro p bank hr ha
  by_contra! hlt
  have hnc : ¬ IsConst D_c0 goalT := by unfold IsConst; decide +kernel
  obtain ⟨s, ws, hs, hnd, hprop, hsub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hall : ∀ w ∈ ws, w ∈ T2.allowR := by
    intro w hw; have hm := hsub w hw; have hp := hprop w hw
    simp only [R10, D_c0, T2.allowR, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hp.1 | decide
  exact T2.noRunSub (by omega) hnd hall hrun

theorem low_T2p : Lower D_c1 R10 goalT 8 :=
  lower_iso [(0x108421, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T2

theorem low_T3 : Lower D_c4 R6 goalT 8 := by
  intro p bank hr ha
  by_contra! hlt
  have hnc : ¬ IsConst D_c4 goalT := by unfold IsConst; decide +kernel
  obtain ⟨s, ws, hs, hnd, hprop, hsub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hall : ∀ w ∈ ws, w ∈ T3.allowR := by
    intro w hw; have hm := hsub w hw; have hp := hprop w hw
    simp only [R6, D_c4, T3.allowR, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hp.1 | decide
  exact T3.noRunSub (by omega) hnd hall hrun

theorem low_main : Lower mask25 R10 goalT 9 := by
  intro p bank hr ha
  by_contra! hlt
  have hnc : ¬ IsConst mask25 goalT := by unfold IsConst; decide +kernel
  obtain ⟨s, ws, hs, hnd, hprop, hsub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  by_cases hr1 : (0x3e0 &&& mask25) ∈ ws
  · have hcov : ∀ w ∈ ws, Avail D_r1 R10 w := by
      intro w hw; obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 (hsub w hw)
      exact Or.inr ⟨r, hrm, by rw [Nat.and_assoc, Nat.and_comm mask25 D_r1, show D_r1 &&& mask25 = D_r1 by decide]⟩
    exact kill_by_sub (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T1 hcov _ hr1 (by decide +kernel) (by omega) hrun
  · by_cases hr2 : (0x7c00 &&& mask25) ∈ ws
    · have hcov : ∀ w ∈ ws, Avail D_r2 R10 w := by
        intro w hw; obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 (hsub w hw)
        exact Or.inr ⟨r, hrm, by rw [Nat.and_assoc, Nat.and_comm mask25 D_r2, show D_r2 &&& mask25 = D_r2 by decide]⟩
      exact kill_by_sub (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T1p hcov _ hr2 (by decide +kernel) (by omega) hrun
    · by_cases hc0 : (0x108421 &&& mask25) ∈ ws
      · have hcov : ∀ w ∈ ws, Avail D_c0 R10 w := by
          intro w hw; obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 (hsub w hw)
          exact Or.inr ⟨r, hrm, by rw [Nat.and_assoc, Nat.and_comm mask25 D_c0, show D_c0 &&& mask25 = D_c0 by decide]⟩
        exact kill_by_sub (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T2 hcov _ hc0 (by decide +kernel) (by omega) hrun
      · by_cases hc1 : (0x210842 &&& mask25) ∈ ws
        · have hcov : ∀ w ∈ ws, Avail D_c1 R10 w := by
            intro w hw; obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 (hsub w hw)
            exact Or.inr ⟨r, hrm, by rw [Nat.and_assoc, Nat.and_comm mask25 D_c1, show D_c1 &&& mask25 = D_c1 by decide]⟩
          exact kill_by_sub (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T2p hcov _ hc1 (by decide +kernel) (by omega) hrun
        · have hc4m : (0x1084210 &&& mask25) ∈ ws := by
            by_contra hnot
            have heq := runD_bits (by decide +kernel) hrun 0 4 (by decide) (by decide) (fun w hw => by
              have hm := hsub w hw
              simp only [R10, mask25, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · decide
              · exact absurd hw hr1
              · exact absurd hw hr2
              · decide
              · decide
              · exact absurd hw hc0
              · exact absurd hw hc1
              · decide
              · decide
              · exact absurd hw hnot)
            have hdiff : (goalT &&& mask25).testBit 0 ≠ (goalT &&& mask25).testBit 4 := by decide
            exact hdiff heq
          have hcov : ∀ w ∈ ws, Avail D_c4 R6 w := by
            intro w hw; have hm := hsub w hw
            simp only [R10, mask25, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (availB_iff _ _ _).1 (by decide)
            · exact absurd hw hr1
            · exact absurd hw hr2
            · exact (availB_iff _ _ _).1 (by decide)
            · exact (availB_iff _ _ _).1 (by decide)
            · exact absurd hw hc0
            · exact absurd hw hc1
            · exact (availB_iff _ _ _).1 (by decide)
            · exact (availB_iff _ _ _).1 (by decide)
            · exact (availB_iff _ _ _).1 (by decide)
          exact kill_by_sub (by decide +kernel) (by decide +kernel) (by decide +kernel) low_T3 hcov _ hc4m (by decide +kernel) (by omega) hrun

def pt25 (r : Nat) : Fin 5 × Fin 5 :=
  (⟨r / 5 % 5, by omega⟩, ⟨r % 5, by omega⟩)

theorem row_data : ∀ r : Fin 25,
    R10.map (·.testBit r.val) = PEqualNP.Represents.oneEach (pt25 r.val).1 (pt25 r.val).2 ∧
    goalT.testBit r.val = Nat.testBit 11767939 (5 * (pt25 r.val).1.val + (pt25 r.val).2.val) := by
  decide +kernel

theorem lower_all :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C →
      9 ≤ C.size := by
  intro C hfan _ hrep
  have hsup0 : ∀ v ∈ R10, Avail mask25 R10 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates R10 hfan 0 R10 R10 rfl hsup0
  have hout : (execN C.gates R10).getD C.output 0 &&& mask25 = goalT &&& mask25 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask25_bit]
    by_cases hlt : r < 25
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates R10 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      obtain ⟨hraw, htruth⟩ := row_data ⟨r, hlt⟩
      rw [hraw] at h2
      have hgd : ((execN C.gates R10).map (·.testBit r)).getD C.output false =
          ((execN C.gates R10).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates R10)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (PEqualNP.Represents.oneEach (pt25 r).1 (pt25 r).2)).getD C.output false =
          Nat.testBit 11767939 (5 * (pt25 r).1.val + (pt25 r).2.val) := hrep (pt25 r).1 (pt25 r).2
      exact h2.trans (h3.trans htruth.symm)
    · simp [hlt]
  have hav_out : Avail mask25 bank ((execN C.gates R10).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates R10).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := low_main p bank hr (avail_of_eq hout hav_out)
  show 9 ≤ C.gates.length
  omega

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩

theorem upper_wit :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide +kernel, ?_⟩
  · intro g hg
    let _ : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    have all : witness.gates.all (fun h => decide (h.op = .and ∨ h.op = .or ∨ h.op = .not) &&
        decide (h.inputs.length ≤ 2)) = true := by decide +kernel
    have fits := List.all_eq_true.mp all g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fits.1, fits.2⟩
  · have all : ∀ k : Fin witness.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt witness k.val).inputs.all
        (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
    intro j hj i hi
    simpa using List.all_eq_true.mp (all ⟨j, hj⟩) i hi
  · decide +kernel

end PEqualNP.Outside.V_meta_123711__k9_aux

theorem PEqualNP.Outside.V_meta_123711__k9 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C) ∧
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C →
      9 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123711__k9_aux.upper_wit, PEqualNP.Outside.V_meta_123711__k9_aux.lower_all⟩

