import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97123__k11_aux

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

def xs256 : List Nat :=
  [(0xaaaaaaaaaaaaaaaa + (0xaaaaaaaaaaaaaaaa <<< 64) + (0xaaaaaaaaaaaaaaaa <<< 128) + (0xaaaaaaaaaaaaaaaa <<< 192)),
   (0xcccccccccccccccc + (0xcccccccccccccccc <<< 64) + (0xcccccccccccccccc <<< 128) + (0xcccccccccccccccc <<< 192)),
   (0xf0f0f0f0f0f0f0f0 + (0xf0f0f0f0f0f0f0f0 <<< 64) + (0xf0f0f0f0f0f0f0f0 <<< 128) + (0xf0f0f0f0f0f0f0f0 <<< 192)),
   (0xff00ff00ff00ff00 + (0xff00ff00ff00ff00 <<< 64) + (0xff00ff00ff00ff00 <<< 128) + (0xff00ff00ff00ff00 <<< 192)),
   (0xffff0000ffff0000 + (0xffff0000ffff0000 <<< 64) + (0xffff0000ffff0000 <<< 128) + (0xffff0000ffff0000 <<< 192)),
   (0xffffffff00000000 + (0xffffffff00000000 <<< 64) + (0xffffffff00000000 <<< 128) + (0xffffffff00000000 <<< 192)),
   ((0xffffffffffffffff <<< 64) + (0xffffffffffffffff <<< 192)),
   ((0xffffffffffffffff <<< 128) + (0xffffffffffffffff <<< 192))]

def word64 (hi lo : Nat) : Nat := (hi <<< 64) + lo
def dom_127 : Nat := 2^128-1
def goal_127 : Nat := (word64 1377916076853000063 1377916076867680255)
def roots_127 : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
def basis : List Nat := [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320)]

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def xsM := roots_127.map (· &&& dom_127)
def goalM := goal_127 &&& dom_127
def pairsG : List (Nat × Nat) := [(39, 7), (118, 114), (87, 23), (29, 28), (29, 25), (118, 116), (29, 21), (93, 89), (103, 102), (29, 13), (93, 92), (103, 99), (62, 46), (119, 115), (39, 35), (27, 25), (86, 84), (62, 60), (27, 19), (45, 13), (86, 82), (54, 52), (37, 33), (86, 70), (54, 50), (122, 106), (45, 44), (30, 22), (90, 82), (107, 105), (31, 23), (90, 74), (59, 51), (107, 99), (59, 57), (117, 113), (55, 23), (117, 116), (30, 28), (39, 38), (90, 88), (45, 41), (111, 110), (107, 106), (30, 14), (93, 77), (87, 83), (43, 35), (37, 5), (43, 41), (43, 42), (61, 57), (118, 102), (61, 60), (75, 74), (122, 114), (85, 69), (91, 89), (15, 7), (109, 108), (101, 69), (85, 21), (94, 92), (125, 121), (125, 124), (47, 46), (75, 67), (109, 105), (75, 73), (101, 97), (58, 42), (79, 78), (126, 110), (79, 77), (53, 52), (126, 124), (53, 21), (11, 10), (11, 9), (91, 83), (53, 49), (11, 3), (109, 77), (26, 18), (86, 22), (122, 120), (58, 56), (71, 7), (37, 36), (54, 38), (55, 51), (71, 67), (26, 24), (58, 50), (71, 69), (71, 70), (15, 13), (94, 78), (54, 22), (26, 10), (123, 115), (85, 84), (123, 121), (101, 100), (85, 81), (15, 14), (91, 121), (93, 13), (91, 88), (93, 21), (91, 115), (94, 14), (94, 28), (95, 78), (95, 77), (95, 23), (94, 124), (94, 110), (94, 88), (94, 84), (94, 82), (94, 76), (94, 74), (94, 70), (93, 25), (94, 22), (90, 24), (93, 124), (93, 121), (93, 88), (93, 84), (93, 81), (93, 76), (93, 73), (93, 69), (93, 28), (85, 83), (86, 102), (86, 92), (86, 83), (86, 80), (86, 78), (86, 68), (86, 66), (86, 23), (86, 20), (86, 18), (86, 6), (85, 116), (85, 113), (85, 92), (85, 89), (86, 114), (85, 80), (85, 77), (85, 68), (85, 65), (85, 23), (85, 20), (85, 17), (85, 5), (79, 110), (79, 76), (79, 74), (79, 73), (79, 70), (79, 69), (79, 67), (90, 66), (91, 81), (91, 74), (91, 73), (91, 67), (91, 25), (91, 19), (90, 120), (90, 114), (90, 106), (90, 92), (90, 89), (90, 83), (90, 80), (90, 78), (90, 72), (91, 82), (103, 97), (90, 18), (90, 10), (87, 115), (87, 84), (87, 82), (87, 81), (87, 70), (87, 69), (87, 67), (87, 22), (87, 21), (87, 19), (87, 7), (86, 116), (122, 74), (119, 99), (119, 102), (119, 113), (119, 114), (119, 116), (122, 42), (122, 50), (122, 56), (119, 83), (122, 82), (122, 88), (122, 98), (122, 104), (122, 110), (122, 112), (122, 115), (122, 121), (118, 98), (117, 124), (118, 22), (118, 38), (118, 50), (118, 52), (118, 70), (118, 82), (118, 84), (122, 124), (118, 100), (118, 110), (118, 112), (118, 115), (118, 124), (119, 23), (119, 51), (126, 106), (125, 113), (125, 116), (125, 120), (126, 46), (126, 60), (126, 78), (126, 92), (126, 102), (125, 108), (126, 108), (126, 114), (126, 116), (126, 120), (127, 110), (127, 115), (127, 121), (127, 124), (123, 114), (123, 51), (123, 57), (123, 83), (123, 89), (123, 99), (123, 105), (123, 106), (123, 113), (117, 121), (123, 120), (125, 57), (125, 60), (125, 77), (125, 89), (125, 92), (125, 105), (103, 115), (103, 38), (103, 67), (103, 69), (103, 70), (71, 99), (103, 98), (103, 100), (103, 110), (103, 35), (107, 35), (107, 41), (107, 42), (107, 67), (107, 73), (107, 74), (107, 97), (107, 98), (101, 96), (95, 89), (95, 92), (101, 5), (101, 33), (101, 36), (101, 65), (101, 68), (101, 77), (107, 104), (101, 99), (101, 102), (101, 105), (101, 108), (101, 113), (101, 116), (103, 7), (117, 52), (111, 78), (111, 99), (111, 102), (111, 105), (111, 106), (111, 108), (117, 21), (117, 49), (111, 77), (117, 69), (117, 81), (117, 84), (117, 97), (117, 100), (117, 112), (117, 115), (109, 76), (107, 110), (107, 115), (107, 121), (109, 13), (109, 41), (109, 44), (109, 69), (109, 73), (95, 83), (109, 97), (109, 100), (109, 104), (109, 110), (109, 121), (109, 124), (111, 46), (37, 97), (37, 32), (37, 35), (37, 38), (37, 41), (37, 44), (37, 49), (37, 52), (37, 69), (37, 21), (37, 100), (39, 3), (39, 5), (39, 6), (39, 23), (39, 33), (39, 34), (31, 21), (30, 46), (30, 60), (30, 78), (30, 92), (31, 7), (31, 13), (31, 14), (31, 19), (39, 36), (31, 22), (31, 25), (31, 28), (37, 1), (37, 4), (37, 7), (37, 13), (45, 77), (45, 9), (45, 12), (45, 33), (45, 36), (45, 40), (79, 14), (45, 57), (45, 60), (45, 5), (45, 105), (45, 108), (47, 7), (47, 13), (47, 14), (47, 35), (47, 38), (43, 34), (39, 46), (39, 51), (39, 99), (39, 102), (43, 3), (43, 9), (43, 10), (43, 33), (30, 24), (43, 40), (43, 46), (43, 51), (43, 57), (43, 99), (43, 105), (43, 106), (26, 14), (15, 10), (15, 12), (15, 23), (15, 46), (15, 77), (15, 78), (26, 2), (26, 8), (15, 9), (26, 16), (26, 19), (26, 22), (26, 25), (26, 28), (26, 42), (26, 50), (11, 41), (11, 2), (11, 7), (11, 8), (11, 13), (11, 14), (11, 19), (11, 25), (11, 35), (26, 56), (11, 42), (11, 67), (11, 73), (11, 74), (15, 3), (15, 5), (15, 6), (29, 89), (29, 12), (29, 17), (29, 20), (29, 23), (29, 24), (29, 57), (29, 60), (29, 77), (29, 9), (29, 92), (30, 6), (30, 10), (30, 12), (30, 18), (30, 20), (30, 23), (45, 46), (29, 5), (27, 89), (27, 83), (27, 57), (27, 51), (27, 24), (27, 23), (27, 18), (27, 17), (27, 10), (27, 9), (27, 3), (26, 88), (26, 82), (26, 74), (61, 49), (62, 124), (62, 110), (62, 56), (62, 52), (62, 50), (62, 44), (62, 42), (62, 38), (62, 28), (62, 22), (62, 14), (61, 124), (61, 121), (61, 56), (61, 52), (63, 23), (47, 41), (61, 41), (61, 28), (61, 25), (61, 21), (61, 13), (59, 121), (59, 115), (59, 56), (59, 50), (59, 49), (59, 42), (59, 41), (59, 35), (59, 25), (71, 102), (79, 13), (79, 7), (75, 106), (75, 105), (75, 99), (75, 89), (75, 83), (75, 78), (75, 77), (75, 72), (75, 66), (75, 65), (75, 10), (75, 9), (75, 3), (61, 44), (11, 1), (71, 83), (71, 78), (71, 77), (71, 68), (71, 66), (71, 65), (71, 23), (71, 6), (71, 5), (71, 3), (63, 60), (63, 57), (63, 51), (63, 46), (54, 60), (54, 18), (54, 20), (54, 23), (54, 34), (54, 36), (54, 46), (54, 48), (54, 51), (54, 6), (54, 102), (54, 114), (54, 116), (55, 7), (55, 19), (55, 21), (55, 22), (58, 120), (53, 116), (53, 113), (53, 60), (53, 57), (53, 51), (53, 48), (53, 36), (53, 33), (53, 23), (53, 20), (53, 17), (53, 5), (47, 110), (47, 44), (47, 42), (58, 46), (55, 49), (55, 50), (55, 115), (58, 10), (58, 18), (58, 24), (58, 34), (58, 40), (55, 52), (58, 48), (58, 51), (58, 57), (58, 60), (58, 106), (58, 114), (59, 19), (55, 35), (55, 38), (86, 124), (11, 77), (54, 115), (71, 115), (71, 110), (29, 124), (29, 121), (37, 23), (86, 110), (11, 23), (37, 77), (85, 115), (54, 110), (85, 121), (26, 23), (85, 124), (54, 124), (86, 115), (37, 124), (86, 77), (26, 124), (26, 121), (26, 115), (11, 110), (11, 115), (11, 121), (26, 110), (37, 121), (37, 110), (37, 115), (71, 124), (71, 121), (29, 115), (29, 110), (85, 110), (54, 121), (26, 77), (86, 121), (11, 124), (54, 77)]
def pairsE : List (Nat × Nat) := [(11, 10), (11, 9), (29, 25), (11, 3), (26, 10), (37, 5), (71, 7)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsE zs = false := by decide +kernel

end PEqualNP.Outside.V_meta_97123__k11_aux

namespace PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7
open PEqualNP.Outside.V_meta_97123__k11_aux
abbrev RawBank := List Nat
abbrev DecorWord := Nat × Nat × Nat
abbrev DecorBank := List DecorWord
def decorate (pairs : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)

def raw (ds : DecorBank) : RawBank := ds.map Prod.fst

def ValidWord (pairs : List (Nat × Nat)) (a : DecorWord) : Prop := a = decorate pairs a.1

def ValidBank (pairs : List (Nat × Nat)) (ds : DecorBank) : Prop :=
  ∀ a ∈ ds, ValidWord pairs a

def rawInsert (w : Nat) : RawBank → RawBank
  | [] => [w]
  | a :: ws => if w ≤ a then w :: a :: ws else a :: rawInsert w ws

def rawCanon : RawBank → RawBank
  | [] => []
  | w :: ws => rawInsert w (rawCanon ws)

def negWord (dm mp : Nat) (a : DecorWord) : DecorWord :=
  (negD dm a.1, a.2.1 ^^^ mp, a.2.2 ^^^ mp)

def binWord (dm : Nat) (conj : Bool) (a b : DecorWord) : DecorWord :=
  if conj then (andD dm a.1 b.1, a.2.1 &&& b.2.1, a.2.2 &&& b.2.2)
  else (orD dm a.1 b.1, a.2.1 ||| b.2.1, a.2.2 ||| b.2.2)

def pickBank (b : Bool) (ds : DecorBank) : List DecorBank := if b then [ds] else []
def emitUnary (ok0 ok1 : Bool) (dw da : DecorWord) (ra : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: ra) ++ pickBank ok1 (dw :: da :: ra)
def emitBinary (ok0 ok1a ok1b ok2 : Bool) (dw da db : DecorWord) (rest : DecorBank) : List DecorBank :=
  pickBank ok0 (dw :: rest) ++ pickBank ok1a (dw :: da :: rest) ++
  pickBank ok1b (dw :: db :: rest) ++ pickBank ok2 (dw :: da :: db :: rest)

def gateOK (dm : Nat) (ds : DecorBank) (w : Nat) : Bool :=
  w != 0 && w != dm && !(ds.any (fun a => a.1 == w))

def rawFastChildren (dm mp : Nat) (t : Nat) (ds : DecorBank) : List DecorBank :=
  let s := t - 1
  let slack := t + 1 - ds.length
  let len := ds.length
  let covF := cov3 mp false ds
  let covT := cov3 mp true ds
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  ds.flatMap fun da =>
    let ra := ds.erase da
    let dw := negWord dm mp da
    let ok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 dw.2) == mp
    let ok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 dw.2) == mp)
    let unary := if slack ≥ 1 && (ok0 || ok1) && gateOK dm ds dw.1 then
      emitUnary ok0 ok1 dw da ra else []
    unary ++ ra.flatMap fun db =>
      if da.1 ≤ db.1 then
        [false, true].flatMap fun conj =>
          let dw := binWord dm conj da db
          let rest := ra.erase db
          let pz := dw.2
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          if (ok0 || ok1a || ok1b || ok2) && gateOK dm ds dw.1 then
            emitBinary ok0 ok1a ok1b ok2 dw da db rest
          else []
      else []

theorem valid_map (pairs : List (Nat × Nat)) (ws : RawBank) :
    ValidBank pairs (ws.map (decorate pairs)) := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  rfl

theorem reconstruct_raw {pairs : List (Nat × Nat)} {ds : DecorBank}
    (hv : ValidBank pairs ds) : (raw ds).map (decorate pairs) = ds := by
  rw [raw, List.map_map]
  calc
    ds.map (decorate pairs ∘ Prod.fst) = ds.map id :=
      List.map_congr_left (fun a ha => (hv a ha).symm)
    _ = ds := List.map_id ds

theorem raw_decorate (pairs : List (Nat × Nat)) (ws : RawBank) : raw (ws.map (decorate pairs)) = ws := by
  simp only [raw, List.map_map, Function.comp_def, decorate, List.map_id_fun', id_eq]

theorem pair_rows1 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem pair_rows2 {dm T : Nat} {pairs : List (Nat × Nat)}
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true) :
    ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
  intro r hmem
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem any_pickBank_eq (b : Bool) (ds : DecorBank) (f : DecorBank → Bool) :
    (pickBank b ds).any f = (b && f ds) := by
  cases b <;> simp [pickBank]

theorem any_emitUnary_eq (b0 b1 : Bool) (dw da : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitUnary b0 b1 dw da ra).any f =
      ((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) := by
  simp only [emitUnary, List.any_append, any_pickBank_eq]

theorem any_emitBinary_eq (b0 b1 b2 b3 : Bool) (dw da db : DecorWord) (ra : DecorBank)
    (f : DecorBank → Bool) :
    (emitBinary b0 b1 b2 b3 dw da db ra).any f =
      ((((b0 && f (dw :: ra)) || (b1 && f (dw :: da :: ra))) ||
        (b2 && f (dw :: db :: ra))) || (b3 && f (dw :: da :: db :: ra))) := by
  simp only [emitBinary, List.any_append, any_pickBank_eq, Bool.or_assoc]

theorem any_bool_ite_eq (b : Bool) (ys : List DecorBank) (f : DecorBank → Bool) :
    (if b then ys else []).any f = (b && ys.any f) := by
  cases b <;> simp

set_option maxHeartbeats 0 in
theorem rawFastChildren_any_eq (dm mp k : Nat) (ds : DecorBank) (f : DecorBank → Bool) :
    (rawFastChildren dm mp (k+1) ds).any f =
      nextD_cov dm mp k (k+2-ds.length) ds f := by
  unfold rawFastChildren nextD_cov
  simp only []
  simp only [Nat.add_sub_cancel, List.any_flatMap, List.any_append]
  apply List.any_congr rfl
  intro da
  apply congrArg₂ (fun x y : Bool => x || y)
  · simp only [any_bool_ite_eq, any_emitUnary_eq, negWord, gateOK, Bool.and_assoc]
  · apply List.any_congr rfl
    intro db
    by_cases hab : da.1 ≤ db.1
    · simp only [hab, if_pos, decide_true, Bool.true_and, List.any_flatMap]
      apply List.any_congr rfl
      intro conj
      cases conj <;>
        simp only [binWord, Bool.false_eq_true, reduceIte,
          any_bool_ite_eq, any_emitBinary_eq, gateOK, Bool.and_assoc]
    · simp [hab]

def cheapGate (mp s : Nat) (ds : DecorBank) : Bool :=
  decide (ds.length ≤ s+1) && coversD mp s ds

theorem cheapGate_true {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (s : Nat) (ds : DecorBank) (hv : ValidBank pairs ds)
    (hr : RunD dm (T &&& dm) s (raw ds)) :
    cheapGate (maskP pairs.length) s ds = true := by
  have hl : ds.length ≤ s+1 := by
    simpa only [raw, List.length_map] using run_len hr
  have he := reconstruct_raw hv
  have hcov : coversD (maskP pairs.length) s ds = true := by
    rw [← he]
    change coversD (maskP pairs.length) s
      ((raw ds).map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) = true
    rw [coversD_eq]
    exact coversP_ok hd pairs hp hr
  unfold cheapGate
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hl, hcov⟩


end PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7

namespace PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7
open PEqualNP.Outside.V_meta_97123__k11_aux PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7

inductive WordDict where
  | empty
  | node (id word : Nat) (left right : WordDict)

def D := WordDict.node
def E := WordDict.empty

def WordDict.findID : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == id then some word else if q < id then left.findID q else right.findID q

def WordDict.findWord : WordDict → Nat → Option Nat
  | .empty, _ => none
  | .node id word left right, q =>
      if q == word then some id else if q < word then left.findWord q else right.findWord q

def decodeCost (code : Nat) : Nat := code % 16

def decodeBank (dict : WordDict) (roots : List Nat) (code : Nat) : Option (List Nat) := do
  let n := (code >>> 10) % 8
  if n ≤ 4 then
    let extras ← (List.range n).mapM (fun j => dict.findID ((code >>> (13+12*j)) % 4096))
    let keptRoots := (roots.zipIdx.filter (fun p => code.testBit (4+p.2))).map Prod.fst
    pure (keptRoots ++ extras)
  else none

def checkedIDs (dict : WordDict) : List Nat → Option (List Nat)
  | [] => some []
  | w :: ws => do
      let id ← dict.findWord w
      if id < 4096 then
        let ids ← checkedIDs dict ws
        pure (id :: ids)
      else none

def codeCandidate (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat := do
  if k < 16 then
    let extras := rawCanon (ws.filter (fun w => !(roots.contains w)))
    if extras.length ≤ 4 then
      let ids ← checkedIDs dict extras
      let rootMask := roots.zipIdx.foldl (fun acc p => if ws.contains p.1 then acc + (1 <<< p.2) else acc) 0
      let packed := ids.foldr (fun id acc => id + (acc <<< 12)) 0
      pure (k + (rootMask <<< 4) + (extras.length <<< 10) + (packed <<< 13))
    else none
  else none

def certifiedCode (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat) : Option Nat :=
  match codeCandidate dict roots k ws with
  | none => none
  | some code =>
      if decodeCost code = k then
        match decodeBank dict roots code with
        | none => none
        | some zs => if ws.isPerm zs then some code else none
      else none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem certifiedCode_spec (dict : WordDict) (roots : List Nat) (k : Nat) (ws : List Nat)
    (code : Nat) (h : certifiedCode dict roots k ws = some code) :
    decodeCost code = k ∧ ∃ zs, decodeBank dict roots code = some zs ∧ ws.Perm zs := by
  cases hc : codeCandidate dict roots k ws with
  | none => simp [certifiedCode, hc] at h
  | some q =>
      by_cases hk : decodeCost q = k
      · cases hd : decodeBank dict roots q with
        | none => simp [certifiedCode, hc, hk, hd] at h
        | some zs =>
            by_cases hp : ws.isPerm zs = true
            · simp only [certifiedCode, hc, hk, ite_true, hd, hp] at h
              cases h
              exact ⟨hk, zs, hd, List.isPerm_iff.mp hp⟩
            · simp [certifiedCode, hc, hk, hd, hp] at h
      · simp [certifiedCode, hc, hk] at h

def CodeSound (dict : WordDict) (roots : List Nat) (dm goal code : Nat) : Prop :=
  ∀ ws, decodeBank dict roots code = some ws → ¬ RunD dm goal (decodeCost code) ws


inductive CodeTree where
  | empty
  | node (code : Nat) (left right : CodeTree)

def CodeTree.contains : CodeTree → Nat → Bool
  | .empty, _ => false
  | .node code left right, q =>
      if q = code then true else if q < code then left.contains q else right.contains q

def CodeTree.all : CodeTree → (Nat → Bool) → Bool
  | .empty, _ => true
  | .node code left right, f => f code && left.all f && right.all f

theorem CodeTree.checked_contains (tree : CodeTree) (f : Nat → Bool)
    (h : tree.all f = true) (q : Nat) (hq : tree.contains q = true) : f q = true := by
  induction tree with
  | empty => simp [contains] at hq
  | node c l r ihl ihr =>
      have hs : (f c = true ∧ l.all f = true) ∧ r.all f = true := by
        simpa only [all, Bool.and_eq_true] using h
      obtain ⟨⟨hc, hl⟩, hr⟩ := hs
      by_cases he : q = c
      · simpa only [he] using hc
      · by_cases hlt : q < c
        · exact ihl hl (by simpa only [contains, he, hlt, ite_false, ite_true] using hq)
        · exact ihr hr (by simpa only [contains, he, hlt, ite_false] using hq)

def staticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (k : Nat) (ws : List Nat) : Bool :=
  match certifiedCode dict roots k ws with
  | none => false
  | some code => tree.contains code

theorem staticClosed_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm goal k : Nat}
    (hc : ∀ code, decodeCost code = k → tree.contains code = true →
      CodeSound dict roots dm goal code)
    {ws : List Nat} (h : staticClosed dict roots tree k ws = true) :
    ¬ RunD dm goal k ws := by
  cases he : certifiedCode dict roots k ws with
  | none => simp [staticClosed, he] at h
  | some code =>
      have hh : tree.contains code = true := by simpa only [staticClosed, he] using h
      obtain ⟨hk, zs, hz, hp⟩ := certifiedCode_spec dict roots k ws code he
      have hn := hc code hk hh zs hz
      rw [hk] at hn
      intro hr
      exact hn (Run.perm hp hr)

def virtualStaticClosed (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (gate : Nat → DecorBank → Bool) (k : Nat) (ds : DecorBank) : Bool :=
  !gate k ds || staticClosed dict roots tree k (raw ds)

def nodeStatic (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (goal : Nat) (gate : Nat → DecorBank → Bool) :
    Nat → DecorBank → List DecorBank → Bool
  | 0, ds, _ => raw ds == [goal]
  | k+1, ds, kids => decide (ds.length ≤ k+2) &&
      kids.any (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStatic_possible {dm T : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (gate : Nat → DecorBank → Bool)
    (hg : ∀ s ds, ValidBank pairs ds → RunD dm (T &&& dm) s (raw ds) → gate s ds = true)
    (dict : WordDict) (roots : List Nat) (tree : CodeTree) (s : Nat) (ds : DecorBank)
    (hc : ∀ k, k < s → ∀ ws, staticClosed dict roots tree k ws = true → ¬ RunD dm (T &&& dm) k ws)
    (hv : ValidBank pairs ds) (hr : RunD dm (T &&& dm) s (raw ds)) :
    nodeStatic dict roots tree (T &&& dm) gate s ds
      (rawFastChildren dm (maskP pairs.length) s ds) = true := by
  cases s with
  | zero =>
      have he := zero_done hr rfl
      simp [nodeStatic, he]
  | succ k =>
      let ws := raw ds
      have heq : ws.map (decorate pairs) = ds := reconstruct_raw hv
      have hrun : RunD dm (T &&& dm) (k+1) ws := hr
      simp only [nodeStatic, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · simpa only [ws, raw, List.length_map] using run_len hrun
      · rw [rawFastChildren_any_eq, ← heq]
        simp only [List.length_map]
        rw [nextD_cov_eq]
        change nextD_decor dm (maskP pairs.length) (k+2-ws.length)
          (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)))
          (fun dzs => coversD (maskP pairs.length) k dzs &&
            !virtualStaticClosed dict roots tree gate k dzs) = true
        rw [nextD_decor_eq hd pairs (pair_rows1 hp) (pair_rows2 hp)]
        apply nextD_complete hrun k rfl ws (List.Perm.refl ws)
        intro zs hz
        rw [coversD_eq, coversP_ok hd pairs hp hz, Bool.true_and]
        have hzrun : RunD dm (T &&& dm) k (raw (zs.map (decorate pairs))) := by
          simpa only [raw, List.map_map, Function.comp_def, decorate,
            PEqualNP.Outside.V_meta_97123__k11_aux.decorate,
            PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7.decorate,
            List.map_id_fun', id_eq] using hz
        have hg' := hg k (zs.map (decorate pairs)) (valid_map pairs zs) hzrun
        have hfalse : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) = false := by
          cases hb : staticClosed dict roots tree k (raw (zs.map (decorate pairs))) with
          | false => rfl
          | true => exact False.elim (hc k (Nat.lt_succ_self k) _ hb hzrun)
        change !virtualStaticClosed dict roots tree gate k (zs.map (decorate pairs)) = true
        simp [virtualStaticClosed, hg', hfalse]

def staticCheckCode (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStatic dict roots tree goal gate k ds
        (rawFastChildren dm (maskP pairs.length) k ds)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTree_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckCode dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  suffices hall : ∀ n code, decodeCost code = n → tree.contains code = true →
      CodeSound dict roots dm (T &&& dm) code by
    intro code hc
    exact hall (decodeCost code) code rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro code hcost hc ws hdecode hr
      have hlocal := tree.checked_contains _ h code hc
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      have hrun : RunD dm (T &&& dm) n (raw ds) := by
        simpa only [ds, raw, List.map_map, Function.comp_def, decorate,
          PEqualNP.Outside.V_meta_97123__k11_aux.decorate,
          PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7.decorate,
          List.map_id_fun', id_eq, hcost] using hr
      have hg : gate n ds = true := cheapGate_true hdm pairs hp n ds (valid_map pairs ws) hrun
      have hclosed : ∀ k, k < n → ∀ zs,
          staticClosed dict roots tree k zs = true → ¬ RunD dm (T &&& dm) k zs := by
        intro k hkn zs hz
        exact staticClosed_sound (fun c hck hcm => ih k hkn c hck hcm) hz
      have hn := nodeStatic_possible hdm pairs hp gate (cheapGate_true hdm pairs hp)
        dict roots tree n ds hclosed (valid_map pairs ws) hrun
      have hf : (false : Bool) = true := by
        simpa only [staticCheckCode, hdecode, hcost, ds, gate, hg, hn,
          Bool.not_true, Bool.false_or] using hlocal
      cases hf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
def certDict : WordDict := (D 498 (word64 18229723550950883328 17361641477096079360) (D 249 (word64 12297829382473034410 12249977906276641280) (D 124 (word64 287953294993589247 287953294993589247) (D 62 (word64 4294967295 1085102596613472255) (D 31 18446744073456906480 (D 15 6148914691236517205 (D 7 71777218572845055 (D 3 281470681808895 (D 1 4042322160 (D 0 16711935 E E) (D 2 4294967295 E E)) (D 5 67555025218437360 (D 4 281474976710655 E E) (D 6 71777214294589695 E E))) (D 11 1152657617789587455 (D 9 1085102592571150095 (D 8 72057589759737855 E E) (D 10 1085102596613472255 E E)) (D 13 3689348818177884159 (D 12 3689348814741910323 E E) (D 14 3746770586177582079 E E)))) (D 23 18229723555195321596 (D 19 14757395258967641292 (D 17 6196766167432910335 (D 16 6148914694099828735 E E) (D 18 12297829382473034410 E E)) (D 21 17361641481138401520 (D 20 17216961135462248174 E E) (D 22 18085043209519168250 E E))) (D 27 18446650250148948650 (D 25 18442521884633399280 (D 24 18374966859414961920 E E) (D 26 18446462603027742720 E E)) (D 29 18446727516610621680 (D 28 18446687779573189836 E E) (D 30 18446744069414584320 E E))))) (D 47 (word64 3435973836 3435973836) (D 39 (word64 252645135 252645135) (D 35 (word64 65535 4294967295) (D 33 (word64 13107 4294967295) (D 32 18446744073709551615 E E) (D 34 (word64 65535 65535) E E)) (D 37 (word64 16711935 16711935) (D 36 (word64 16711935 0) E E) (D 38 (word64 16777215 16777215) E E))) (D 43 (word64 858993459 4294967295) (D 41 (word64 252645135 18446744073709551615) (D 40 (word64 252645135 4294967295) E E) (D 42 (word64 858993459 858993459) E E)) (D 45 (word64 1431655765 1431655765) (D 44 (word64 872363007 872363007) E E) (D 46 (word64 2863311530 2863311530) E E)))) (D 55 (word64 4294901760 4294901760) (D 51 (word64 4210752250 4210752250) (D 49 (word64 4042322160 0) (D 48 (word64 4008636142 4008636142) E E) (D 50 (word64 4042322160 4042322160) E E)) (D 53 (word64 4278255360 4278255360) (D 52 (word64 4244438268 4244438268) E E) (D 54 (word64 4293984240 4293984240) E E))) (D 59 (word64 4294967295 4042322160) (D 57 (word64 4294963440 4294963440) (D 56 (word64 4294945450 4294945450) E E) (D 58 (word64 4294967295 0) E E)) (D 61 (word64 4294967295 4294967295) (D 60 (word64 4294967295 4278255360) E E) E))))) (D 93 (word64 4222189091881215 4222189091881215) (D 78 (word64 264913582878960 264913582878960) (D 70 (word64 93823560602965 93823560602965) (D 66 (word64 16557098929935 18446744073709551615) (D 64 (word64 1095216660735 1095216660735) (D 63 (word64 4294967295 18446744073709551615) E E) (D 65 (word64 16557098929935 16557098929935) E E)) (D 68 (word64 56294136361779 56294136361779) (D 67 (word64 16561393893375 16561393893375) E E) (D 69 (word64 56294136361779 18446744073709551615) E E))) (D 74 (word64 131352984844151 131352984844151) (D 72 (word64 93823560646655 93823560646655) (D 71 (word64 93823560602965 18446744073709551615) E E) (D 73 (word64 93827855548415 93827855548415) E E)) (D 76 (word64 225176545447116 225176545447116) (D 75 (word64 187647121205930 187647121205930) E E) (D 77 (word64 262705969688302 262705969688302) E E)))) (D 86 (word64 281470681808895 18446744073709551615) (D 82 (word64 281470681743360 281470681743360) (D 80 (word64 280375465148160 280375465148160) (D 79 (word64 278159262022908 278159262022908) E E) (D 81 (word64 281406257299440 281406257299440) E E)) (D 84 (word64 281470681808895 0) (D 83 (word64 281470681743360 18446744069414584320) E E) (D 85 (word64 281470681808895 281470681808895) E E))) (D 90 (word64 4222189076152335 4222189091881215) (D 88 (word64 281474976710655 281474976710655) (D 87 (word64 281474976710655 0) E E) (D 89 (word64 4222189076152335 4222189076152335) E E)) (D 92 (word64 4222189076152335 18446744073709551615) (D 91 (word64 4222189076152335 71777214294589695) E E) E)))) (D 109 (word64 71777214294589695 71777214277877760) (D 101 (word64 67555025218437360 0) (D 97 (word64 23925738098196565 23925738098196565) (D 95 (word64 4503595333451775 4503595333451775) (D 94 (word64 4222193370136575 4222193370136575) E E) (D 96 (word64 14355442858917939 14355442858917939) E E)) (D 99 (word64 57421771435671756 57421771435671756) (D 98 (word64 47851476196393130 47851476196393130) E E) (D 100 (word64 66992066674950382 66992066674950382) E E))) (D 105 (word64 71776849222369450 71776849222369450) (D 103 (word64 70932776479359228 70932776479359228) (D 102 (word64 67555025218437360 67555025218437360) E E) (D 104 (word64 71776119077928960 71776119077928960) E E)) (D 107 (word64 71777214277877760 71777214277877760) (D 106 (word64 71776995251257548 71776995251257548) E E) (D 108 (word64 71777214294589695 0) E E)))) (D 117 (word64 72057589759737855 0) (D 113 (word64 71777218572845055 71777218572845055) (D 111 (word64 71777214294589695 18446744073709551615) (D 110 (word64 71777214294589695 71777214294589695) E E) (D 112 (word64 71777218572845055 0) E E)) (D 115 (word64 71870672782972415 71870672782972415) (D 114 (word64 71833289387619327 71833289387619327) E E) (D 116 (word64 72057589742960640 72057589742960640) E E))) (D 121 (word64 217020522758668287 217020522758668287) (D 119 (word64 217020518514230019 217020518514230019) (D 118 (word64 72057589759737855 72057589759737855) E E) (D 120 (word64 217020518514230019 18446744073709551615) E E)) (D 123 (word64 220398269775151887 220398269775151887) (D 122 (word64 217298677776252927 217298677776252927) E E) E)))))) (D 187 (word64 6148914691236517205 6148914691236517205) (D 156 (word64 2459565876494606882 2459565876494606882) (D 140 (word64 1085102592571150095 1085102596613472255) (D 132 (word64 1080880403494997760 18374966859414961920) (D 128 (word64 723401728380766730 723401728380766730) (D 126 (word64 361700864190383365 18446744073709551615) (D 125 (word64 361700864190383365 361700864190383365) E E) (D 127 (word64 361700868401135615 361700868401135615) E E)) (D 130 (word64 1012762419733073422 1012762419733073422) (D 129 (word64 868082074056920076 868082074056920076) E E) (D 131 (word64 1080880403494997760 1080880403494997760) E E))) (D 136 (word64 1085102592318504960 1085102592318504960) (D 134 (word64 1085086035472220160 1085086035472220160) (D 133 (word64 1080880407521591040 1080880407521591040) E E) (D 135 (word64 1085097073538173450 1085097073538173450) E E)) (D 138 (word64 1085102592571150095 1085102592571150095) (D 137 (word64 1085102592571150095 0) E E) (D 139 (word64 1085102592571150095 1085102592586878975) E E)))) (D 148 (word64 1152657617789587455 1152657617789587455) (D 144 (word64 1085102596613472255 1085102596613472255) (D 142 (word64 1085102592571150095 18446744073709551615) (D 141 (word64 1085102592571150095 1152657617789587455) E E) (D 143 (word64 1085102596613472255 0) E E)) (D 146 (word64 1085367506154029055 1085367506154029055) (D 145 (word64 1085190897098776415 1085190897098776415) E E) (D 147 (word64 1152657617789587455 0) E E))) (D 152 (word64 1229857997095785813 1229857997095785813) (D 150 (word64 1229782938247303441 18446744073709551615) (D 149 (word64 1229782938247303441 1229782938247303441) E E) (D 151 (word64 1229782942255939583 1229782942255939583) E E)) (D 154 (word64 1296775004922253823 1296775004922253823) (D 153 (word64 1230045644216991743 1230045644216991743) E E) (D 155 (word64 2242545357980376863 2242545357980376863) E E))))) (D 172 (word64 3689573991287357439 3689573991287357439) (D 164 (word64 3689348813882916864 3689348813882916864) (D 160 (word64 3674993371882992384 3674993371882992384) (D 158 (word64 3472328296227680304 3472328296227680304) (D 157 (word64 2459715994191571626 2459715994191571626) E E) (D 159 (word64 3526372316402430192 3526372316402430192) E E)) (D 162 (word64 3689292520605548544 3689292520605548544) (D 161 (word64 3688504376926679856 3688504376926679856) E E) (D 163 (word64 3689330050029789730 3689330050029789730) E E))) (D 168 (word64 3689348814741910323 18446744073709551615) (D 166 (word64 3689348814741910323 0) (D 165 (word64 3689348813882916864 18446744069414584320) E E) (D 167 (word64 3689348814741910323 3689348814741910323) E E)) (D 170 (word64 3689348818177884159 3689348818177884159) (D 169 (word64 3689348818177884159 0) E E) (D 171 (word64 3689423873590392695 3689423873590392695) E E)))) (D 180 (word64 6076574518398440532 6076574518398440532) (D 176 (word64 3746770586177582079 3746770586177582079) (D 174 (word64 3746770585305219072 3746770585305219072) (D 173 (word64 3692726566002832191 3692726566002832191) E E) (D 175 (word64 3746770586177582079 0) E E)) (D 178 (word64 4919131752989213764 4919131752989213764) (D 177 (word64 4557430888798830399 4557430888798830399) E E) (D 179 (word64 5787213827046133840 5787213827046133840) E E))) (D 184 (word64 6148820870539182080 6148820870539182080) (D 182 (word64 6147507294877799760 6147507294877799760) (D 181 (word64 6124988953138320640 6124988953138320640) E E) (D 183 (word64 6148820867675914240 6148820867675914240) E E)) (D 186 (word64 6148914691236517205 0) (D 185 (word64 6148914689804861440 6148914689804861440) E E) E))))) (D 218 (word64 12249977906276641280 12249977906276641280) (D 203 (word64 9838263505978427528 0) (D 195 (word64 6293595036912670551 6293595036912670551) (D 191 (word64 6149102338357723135 6149102338357723135) (D 189 (word64 6148914694099828735 0) (D 188 (word64 6148914691236517205 18446744073709551615) E E) (D 190 (word64 6148914694099828735 6148914694099828735) E E)) (D 193 (word64 6196766167432910335 0) (D 192 (word64 6151729483953952095 6151729483953952095) E E) (D 194 (word64 6196766167432910335 6196766167432910335) E E))) (D 199 (word64 9259542123273814144 9259542123273814144) (D 197 (word64 8608349214746279936 8608349214746279936) (D 196 (word64 6872316419617283935 6872316419617283935) E E) (D 198 (word64 8608480567731124087 8608480567731124087) E E)) (D 201 (word64 9838113388281462784 9838113388281462784) (D 200 (word64 9799982325021313024 9799982325021313024) E E) (D 202 (word64 9838263503687778304 9838263503687778304) E E)))) (D 211 (word64 11574438692158220970 11574438692158220970) (D 207 (word64 11574251045037015040 11574251045037015040) (D 205 (word64 9838394858963271679 9838394858963271679) (D 204 (word64 9838263505978427528 9838263505978427528) E E) (D 206 (word64 11529390970613309440 11529390970613309440) E E)) (D 209 (word64 11574427654092267680 0) (D 208 (word64 11574427651397386240 11574427651397386240) E E) (D 210 (word64 11574427654092267680 11574427654092267680) E E))) (D 215 (word64 12249790989299875840 12249790989299875840) (D 213 (word64 12150897202622933152 12150897202622933152) (D 212 (word64 11596945995831746800 11596945995831746800) E E) (D 214 (word64 12153149036796881064 12153149036796881064) E E)) (D 217 (word64 12249977906276641280 0) (D 216 (word64 12249977903424471040 12249977903424471040) E E) E)))) (D 234 (word64 12297829379609722880 12297829379609722880) (D 226 (word64 12297641735351828480 0) (D 222 (word64 12295014589755599520 12295014589745113600) (D 220 (word64 12288259087233755784 12288259087233755784) (D 219 (word64 12249977906276641280 18446744073709551615) E E) (D 221 (word64 12295014589755599520 12249977906276641280) E E)) (D 224 (word64 12297266423929547432 12297266423929547432) (D 223 (word64 12295014589755599520 12295014589755599520) E E) (D 225 (word64 12297641732488560640 12297641732488560640) E E))) (D 230 (word64 12297827174859843752 12297827174859843752) (D 228 (word64 12297791853048793224 12297791853048793224) (D 227 (word64 12297641735351828480 12297641735351828480) E E) (D 229 (word64 12297818344407081120 12297818344407081120) E E)) (D 232 (word64 12297829339523361440 12297829339523361440) (D 231 (word64 12297828652328593920 12297828652328593920) E E) (D 233 (word64 12297829379609722880 0) E E)))) (D 242 (word64 12297829382472379040 12297829382472379040) (D 238 (word64 12297829382304604320 12297829382304604320) (D 236 (word64 12297829379609722880 18446744073709551615) (D 235 (word64 12297829379609722880 18446744069414584320) E E) (D 237 (word64 12297829381900372104 12297829381900372104) E E)) (D 240 (word64 12297829382461893120 12297829382461893120) (D 239 (word64 12297829382439348392 12297829382439348392) E E) (D 241 (word64 12297829382472379040 12297829382461893120) E E))) (D 246 (word64 12297829382473034410 9838263505978427528) (D 244 (word64 12297829382473025672 12297829382473025672) (D 243 (word64 12297829382472990720 12297829382472990720) E E) (D 245 (word64 12297829382473034410 0) E E)) (D 248 (word64 12297829382473034410 12153149036796881064) (D 247 (word64 12297829382473034410 11574427654092267680) E E) E))))))) (D 374 (word64 17294086455919964160 18446744073709551615) (D 312 (word64 14757395258967641292 14757170082422194176) (D 281 (word64 14738254668489084040 14738254668489084040) (D 265 (word64 12659530246663417775 12659530246663417775) (D 257 (word64 12297923203170369535 12297923203170369535) (D 253 (word64 12297829382473034410 12297829382461893120) (D 251 (word64 12297829382473034410 12297641735351828480) (D 250 (word64 12297829382473034410 12295014589755599520) E E) (D 252 (word64 12297829382473034410 12297829379609722880) E E)) (D 255 (word64 12297829383904690175 0) (D 254 (word64 12297829382473034410 18446744073709551615) E E) (D 256 (word64 12297829383904690175 12297829383904690175) E E))) (D 261 (word64 12321755120571230975 0) (D 259 (word64 12299236778831751855 12299236778831751855) (D 258 (word64 12297923206033637375 12297923206033637375) E E) (D 260 (word64 12321755117702348800 12321755117702348800) E E)) (D 263 (word64 12370169555311111083 12370169555311111083) (D 262 (word64 12321755120571230975 12321755120571230975) E E) (D 264 (word64 12659524727630441130 12659524727630441130) E E)))) (D 273 (word64 14699749187159851008 14699749187159851008) (D 269 (word64 13889313181676863488 13889313181676863488) (D 267 (word64 13835269164735971328 13835269164735971328) (D 266 (word64 13527612320720337851 13527612320720337851) E E) (D 268 (word64 13889101254044418048 13889101254044418048) E E)) (D 271 (word64 13889313184910721216 13889313184910721216) (D 270 (word64 13889313184910721216 0) E E) (D 272 (word64 14468034567615334600 14468034567615334600) E E))) (D 277 (word64 14699973487531969536 18374966859414961920) (D 275 (word64 14699973487531969536 0) (D 274 (word64 14699973484109365248 14699973484109365248) E E) (D 276 (word64 14699973487531969536 14699973487531969536) E E)) (D 279 (word64 14699973488387620608 14699973488387620608) (D 278 (word64 14699973487531969536 18446744073709551615) E E) (D 280 (word64 14699973488404332543 14699973488404332543) E E))))) (D 297 (word64 14757395255531667456 0) (D 289 (word64 14757170083281174528 14757170083281174528) (D 285 (word64 14756269341880667336 14756269341880667336) (D 283 (word64 14754017507706719424 14754017507694136320) (D 282 (word64 14754017507706719424 14699973487531969536) E E) (D 284 (word64 14754017507706719424 14754017507706719424) E E)) (D 287 (word64 14757170082422194176 0) (D 286 (word64 14757170078986272768 14757170078986272768) E E) (D 288 (word64 14757170082422194176 14757170082422194176) E E))) (D 293 (word64 14757394382794312704 14757394382794312704) (D 291 (word64 14757382013288497344 14757382013288497344) (D 290 (word64 14757320200119158920 14757320200119158920) E E) (D 292 (word64 14757390843741259976 14757390843741259976) E E)) (D 295 (word64 14757395207428033728 14757394382794312704) (D 294 (word64 14757394966909865096 14757394966909865096) E E) (D 296 (word64 14757395207428033728 14757395207428033728) E E)))) (D 305 (word64 14757395258967588864 14757395258967588864) (D 301 (word64 14757395258765525184 14757395258765525184) (D 299 (word64 14757395255531667456 18446744073709551615) (D 298 (word64 14757395255531667456 14757395255531667456) E E) (D 300 (word64 14757395257822316680 14757395257822316680) E E)) (D 303 (word64 14757395258966854848 14757395258954271744) (D 302 (word64 14757395258954271744 14757395258954271744) E E) (D 304 (word64 14757395258966854848 14757395258966854848) E E))) (D 309 (word64 14757395258967641292 13889313184910721216) (D 307 (word64 14757395258967641292 0) (D 306 (word64 14757395258967623816 14757395258967623816) E E) (D 308 (word64 14757395258967641292 9838263505978427528) E E)) (D 311 (word64 14757395258967641292 14754017507706719424) (D 310 (word64 14757395258967641292 14699973487531969536) E E) E))))) (D 343 (word64 17072280789786094828 0) (D 328 (word64 15987028079517979989 15987028079517979989) (D 320 (word64 14757395259826634751 14757395259826634751) (D 316 (word64 14757395258967641292 14757395258954271744) (D 314 (word64 14757395258967641292 14757394382794312704) (D 313 (word64 14757395258967641292 14757320200119158920) E E) (D 315 (word64 14757395258967641292 14757395255531667456) E E)) (D 318 (word64 14757395259826634751 0) (D 317 (word64 14757395258967641292 18446744073709551615) E E) (D 319 (word64 14757395259826634751 4294967295) E E))) (D 324 (word64 14771750701826559231 0) (D 322 (word64 14757451553104003071 14757451553104003071) (D 321 (word64 14757414023679761885 14757414023679761885) E E) (D 323 (word64 14758239696782871759 14758239696782871759) E E)) (D 326 (word64 14920371757307121423 14920371757307121423) (D 325 (word64 14771750701826559231 14771750701826559231) E E) (D 327 (word64 14974415777481871311 14974415777481871311) E E)))) (D 336 (word64 16927600444109941482 0) (D 332 (word64 16204198715729174752 0) (D 330 (word64 16204128072107073696 16204128072107073696) (D 329 (word64 15987178197214944733 15987178197214944733) E E) (D 331 (word64 16204198711956340736 16204198711956340736) E E)) (D 334 (word64 16927529800487840426 16927529800487840426) (D 333 (word64 16204198715729174752 16204198715729174752) E E) (D 335 (word64 16927600440168677376 16927600440168677376) E E))) (D 340 (word64 17072245467975044300 17072245467975044300) (D 338 (word64 17005851681654631424 17005851681654631424) (D 337 (word64 16927600444109941482 16927600444109941482) E E) (D 339 (word64 17072020291429597184 17072020291429597184) E E)) (D 342 (word64 17072280789247118540 17072280789247118540) (D 341 (word64 17072280785811144704 17072280785811144704) E E) E)))) (D 359 (word64 17216923606038006988 17216923606038006988) (D 351 (word64 17213020425657839328 17149969068787297792) (D 347 (word64 17149969068787297792 17149969068787297792) (D 345 (word64 17149894301996591616 17149894301996591616) (D 344 (word64 17072280789786094828 17072280789786094828) E E) (D 346 (word64 17149931685391944704 17149931685391944704) E E)) (D 349 (word64 17197820544983690922 17197820544983690922) (D 348 (word64 17197745778192984746 17197745778192984746) E E) (D 350 (word64 17207390840222969548 17207390840222969548) E E))) (D 355 (word64 17216886076613765802 0) (D 353 (word64 17216886072605147136 17216886072605147136) (D 352 (word64 17216698429492559872 17216698429492559872) E E) (D 354 (word64 17216886075468458666 17216886075468458666) E E)) (D 357 (word64 17216886076613765802 17216886076613765802) (D 356 (word64 17216886076613765802 12297829382473034410) E E) (D 358 (word64 17216923606038006988 0) E E)))) (D 367 (word64 17216961135462248174 17216961131453612032) (D 363 (word64 17216961135462248174 0) (D 361 (word64 17216961134316923562 17216961134316923562) (D 360 (word64 17216961131453612032 17216961131453612032) E E) (D 362 (word64 17216961134889585868 17216961134889585868) E E)) (D 365 (word64 17216961135462248174 14757395258967641292) (D 364 (word64 17216961135462248174 12297829382473034410) E E) (D 366 (word64 17216961135462248174 17149969068787297792) E E))) (D 371 (word64 17294086455919964160 0) (D 369 (word64 17293822573129236480 17293822573129236480) (D 368 (word64 17216961135462248174 17216961135462248174) E E) (D 370 (word64 17294086451893370880 17294086451893370880) E E)) (D 373 (word64 17294086455919964160 17361641481138401520) (D 372 (word64 17294086455919964160 17294086455919964160) E E) E)))))) (D 436 (word64 17365863666187960575 17365863666187960575) (D 405 (word64 17361641481138389184 17361641477096079360) (D 390 (word64 17361641477096079360 17361641477096079360) (D 382 (word64 17361553176610775200 0) (D 378 (word64 17361376563513262080 17361376563513262080) (D 376 (word64 17348130476094714048 17348130476094714048) (D 375 (word64 17339123139398922400 17339123139398922400) E E) (D 377 (word64 17357137812790505696 17357137812790505696) E E)) (D 380 (word64 17361376567555522560 17361376567555522560) (D 379 (word64 17361376567555522560 0) E E) (D 381 (word64 17361553172568473600 17361553172568473600) E E))) (D 386 (word64 17361623820232876256 17361623820232876256) (D 384 (word64 17361588498421825728 0) (D 383 (word64 17361553176610775200 17361553176610775200) E E) (D 385 (word64 17361588498421825728 17361588498421825728) E E)) (D 388 (word64 17361641137541017760 17361641137541017760) (D 387 (word64 17361640450346250240 17361640450346250240) E E) (D 389 (word64 17361641477096079360 0) E E)))) (D 398 (word64 17361641480868913376 17361641480868913376) (D 394 (word64 17361641479790960800 17361641479790960800) (D 392 (word64 17361641477096079360 18446744069414584320) (D 391 (word64 17361641477096079360 17361641481138401520) E E) (D 393 (word64 17361641477096079360 18446744073709551615) E E)) (D 396 (word64 17361641480329937088 17361641477096079360) (D 395 (word64 17361641480317353984 17361641480317353984) E E) (D 397 (word64 17361641480329937088 17361641480329937088) E E))) (D 402 (word64 17361641481138339840 17361641481122611200) (D 400 (word64 17361641481122672640 17361641481122672640) (D 399 (word64 17361641481122611200 17361641481122611200) E E) (D 401 (word64 17361641481138339840 17361641477096079360) E E)) (D 404 (word64 17361641481138380960 17361641481138380960) (D 403 (word64 17361641481138339840 17361641481138339840) E E) E)))) (D 421 (word64 17361641481138401520 17361553176610775200) (D 413 (word64 17361641481138401520 13889313181676863488) (D 409 (word64 17361641481138401520 11529390970613309440) (D 407 (word64 17361641481138389184 17361641481138389184) (D 406 (word64 17361641481138389184 17361641481122660352) E E) (D 408 (word64 17361641481138401520 0) E E)) (D 411 (word64 17361641481138401520 11574427654092267680) (D 410 (word64 17361641481138401520 11574427651397386240) E E) (D 412 (word64 17361641481138401520 13835269164735971328) E E))) (D 417 (word64 17361641481138401520 17294086451893370880) (D 415 (word64 17361641481138401520 16204198715729174752) (D 414 (word64 17361641481138401520 13889313184910721216) E E) (D 416 (word64 17361641481138401520 17293822573129236480) E E)) (D 419 (word64 17361641481138401520 17361376563513262080) (D 418 (word64 17361641481138401520 17294086455919964160) E E) (D 420 (word64 17361641481138401520 17361376567555522560) E E)))) (D 429 (word64 17361641481391046655 0) (D 425 (word64 17361641481138401520 17361641481122611200) (D 423 (word64 17361641481138401520 17361641479780474880) (D 422 (word64 17361641481138401520 17361641477096079360) E E) (D 424 (word64 17361641481138401520 17361641479790960800) E E)) (D 427 (word64 17361641481138401520 17361641481138339840) (D 426 (word64 17361641481138401520 17361641481122672640) E E) (D 428 (word64 17361641481138401520 18446744073709551615) E E))) (D 433 (word64 17361658038237331455 0) (D 431 (word64 17361647000171378165 17361647000171378165) (D 430 (word64 17361641481391046655 17361641481391046655) E E) (D 432 (word64 17361658034195005440 17361658034195005440) E E)) (D 435 (word64 17365863666171248640 17365863666171248640) (D 434 (word64 17361658038237331455 17361658038237331455) E E) E))))) (D 467 (word64 18085043205308416000 18085043205308416000) (D 452 (word64 17940362863843014904 17940362863843014904) (D 444 (word64 17721934948970067440 17721934948970067440) (D 440 (word64 17433981653976478193 17433981653976478193) (D 438 (word64 17365863670214553855 71777214294589695) (D 437 (word64 17365863670214553855 0) E E) (D 439 (word64 17365863670214553855 17365863670214553855) E E)) (D 442 (word64 17578661999652631539 0) (D 441 (word64 17578661995559780352 17578661995559780352) E E) (D 443 (word64 17578661999652631539 17578661999652631539) E E))) (D 448 (word64 17723342345328784885 17723342345328784885) (D 446 (word64 17723342341202247680 17723342341202247680) (D 445 (word64 17723071912712929280 17723071912712929280) E E) (D 447 (word64 17723342345328784885 0) E E)) (D 450 (word64 17940362859665948672 17940362859665948672) (D 449 (word64 17938111029669066992 17938111029669066992) E E) (D 451 (word64 17940362863843014904 0) E E)))) (D 460 (word64 18084954900780810240 18084954900780810240) (D 456 (word64 18082228416801733360 0) (D 454 (word64 18062524867779689130 18062524867779689130) (D 453 (word64 18014673391583296000 18014673391583296000) E E) (D 455 (word64 18082228412591636480 18082228412591636480) E E)) (D 458 (word64 18082228416801733360 18082228416801733360) (D 457 (word64 18082228416801733360 12249977906276641280) E E) (D 459 (word64 18084767257870336000 18084767257870336000) E E))) (D 464 (word64 18085032171453214960 0) (D 462 (word64 18084954904991541930 18084954904991541930) (D 461 (word64 18084954904991541930 0) E E) (D 463 (word64 18085032167242465280 18085032167242465280) E E)) (D 466 (word64 18085043205308416000 17361641477096079360) (D 465 (word64 18085032171453214960 18085032171453214960) E E) E)))) (D 483 (word64 18226345799690747904 18226345799690747904) (D 475 (word64 18085043209519168250 18014673391583296000) (D 471 (word64 18085043209350738160 18085043209350738160) (D 469 (word64 18085043209350738160 0) (D 468 (word64 18085043208171727530 18085043208171727530) E E) (D 470 (word64 18085043209350738160 12297829379609722880) E E)) (D 473 (word64 18085043209519168250 12297829382473034410) (D 472 (word64 18085043209519168250 0) E E) (D 474 (word64 18085043209519168250 17361641481138401520) E E))) (D 479 (word64 18158790778715962368 18158790778715962368) (D 477 (word64 18085043209519168250 18085043209519168250) (D 476 (word64 18085043209519168250 18085043205308416000) E E) (D 478 (word64 18158738002157816832 18158738002157816832) E E)) (D 481 (word64 18226067696211984384 18226067696211984384) (D 480 (word64 18216212550151634124 18216212550151634124) E E) (D 482 (word64 18226332609794863344 18226332609794863344) E E)))) (D 491 (word64 18226345803934399728 18226345803934399728) (D 487 (word64 18226345803934399728 14699973487531969536) (D 485 (word64 18226345803733070064 18226345803733070064) (D 484 (word64 18226345803113352192 18226345803113352192) E E) (D 486 (word64 18226345803934399728 0) E E)) (D 489 (word64 18226345803934399728 18158790778715962368) (D 488 (word64 18226345803934399728 17361641481138401520) E E) (D 490 (word64 18226345803934399728 18226345803918670848) E E))) (D 495 (word64 18229710305271742464 18229710305271742464) (D 493 (word64 18229670572478745804 0) (D 492 (word64 18229445395933298688 18229445395933298688) E E) (D 494 (word64 18229670572478745804 18229670572478745804) E E)) (D 497 (word64 18229710309516177648 18229710309516177648) (D 496 (word64 18229710309516177648 0) E E) E)))))))) (D 748 (word64 18446742978492890880 0) (D 623 (word64 18442521884381737200 18374966855136706560) (D 561 (word64 18379189048491114255 18379189048491114255) (D 530 (word64 18374966855136706560 18374966855136706560) (D 514 (word64 18374403896593350656 18374403896593350656) (D 506 (word64 18229723555195321596 14757395258967641292) (D 502 (word64 18229723554993205488 0) (D 500 (word64 18229723554386857164 17361641477096079360) (D 499 (word64 18229723550950883328 18229723550950883328) E E) (D 501 (word64 18229723554386857164 18229723554386857164) E E)) (D 504 (word64 18229723554993205488 18229723554993205488) (D 503 (word64 18229723554993205488 14757395255531667456) E E) (D 505 (word64 18229723555195321596 0) E E))) (D 510 (word64 18229723555195321596 18229723555195321596) (D 508 (word64 18229723555195321596 18158790778715962368) (D 507 (word64 18229723555195321596 17361641481138401520) E E) (D 509 (word64 18229723555195321596 18229723550950883328) E E)) (D 512 (word64 18370463191067066096 17149969068787297792) (D 511 (word64 18302908165848628736 18302908165848628736) E E) (D 513 (word64 18374123533996261376 18374123533996261376) E E)))) (D 522 (word64 18374836017531226112 18374836017531226112) (D 518 (word64 18374686483949813760 0) (D 516 (word64 18374403900871474942 18374403900871474942) (D 515 (word64 18374403900871474942 0) E E) (D 517 (word64 18374686479671623680 18374686479671623680) E E)) (D 520 (word64 18374686483949813760 18446744073709551615) (D 519 (word64 18374686483949813760 18374686483949813760) E E) (D 521 (word64 18374686483966590975 18374686483966590975) E E))) (D 526 (word64 18374950366740541440 18374950366740541440) (D 524 (word64 18374910784321932288 18374910784321932288) (D 523 (word64 18374873400926579200 18374873400926579200) E E) (D 525 (word64 18374948167717285376 18374948167717285376) E E)) (D 528 (word64 18374963560880077824 18374963560880077824) (D 527 (word64 18374961361856821760 18374961361856821760) E E) (D 529 (word64 18374966855136706560 0) E E))))) (D 546 (word64 18374966859414961920 18374686483949813760) (D 538 (word64 18374966859414940160 18374966859414940160) (D 534 (word64 18374966859129744896 18374966859129744896) (D 532 (word64 18374966857988876800 18374966857988876800) (D 531 (word64 18374966855136706560 18446744073709551615) E E) (D 533 (word64 18374966858559310848 18374966858559310848) E E)) (D 536 (word64 18374966859364629504 18374966859364629504) (D 535 (word64 18374966859163299840 18374966859163299840) E E) (D 537 (word64 18374966859414896640 18374966859414896640) E E))) (D 542 (word64 18374966859414961920 14699973487531969536) (D 540 (word64 18374966859414961920 0) (D 539 (word64 18374966859414948864 18374966859414948864) E E) (D 541 (word64 18374966859414961920 12249977906276641280) E E)) (D 544 (word64 18374966859414961920 17294086455919964160) (D 543 (word64 18374966859414961920 17149969068787297792) E E) (D 545 (word64 18374966859414961920 18158790778715962368) E E)))) (D 554 (word64 18374966859431673855 0) (D 550 (word64 18374966859414961920 18374966859431673855) (D 548 (word64 18374966859414961920 18374910784321932288) (D 547 (word64 18374966859414961920 18374873400926579200) E E) (D 549 (word64 18374966859414961920 18374966855136706560) E E)) (D 552 (word64 18374966859414961920 18446744073709551615) (D 551 (word64 18374966859414961920 18442521884633399280) E E) (D 553 (word64 18374966859430690800 18374966859414961920) E E))) (D 558 (word64 18374967224487182165 18374967224487182165) (D 556 (word64 18374966859431673855 18374966859431673855) (D 555 (word64 18374966859431673855 18374966859414961920) E E) (D 557 (word64 18374967078458294067 18374967078458294067) E E)) (D 560 (word64 18375811297230192387 18375811297230192387) (D 559 (word64 18374967954631622655 18374967954631622655) E E) E))))) (D 592 (word64 18432388630850633676 14757395258967641292) (D 577 (word64 18422818335600213760 18422818335600213760) (D 569 (word64 18420003542883434240 18420003542883434240) (D 565 (word64 18389322302273879859 18374966859414961920) (D 563 (word64 18379752007034601233 18379752007034601233) (D 562 (word64 18379189048491114255 18446744073709551615) E E) (D 564 (word64 18389322302270537472 18389322302270537472) E E)) (D 567 (word64 18398892597513158485 18398892597513158485) (D 566 (word64 18389322302273879859 18389322302273879859) E E) (D 568 (word64 18413248040372076424 18413248040372076424) E E))) (D 573 (word64 18422724877122972330 18422724877122972330) (D 571 (word64 18420003542893920160 18420003542893920160) (D 570 (word64 18420003542893920160 18374966859414961920) E E) (D 572 (word64 18422537230001766400 18422537230001766400) E E)) (D 575 (word64 18422818331321958400 18422818331321958400) (D 574 (word64 18422817605466914560 18422817605466914560) E E) (D 576 (word64 18422818334185269930 18422818334185269930) E E)))) (D 585 (word64 18432107379212156928 18432107379212156928) (D 581 (word64 18422818335611355050 18422818335611355050) (D 579 (word64 18422818335611355050 12297829382473034410) (D 578 (word64 18422818335611355050 0) E E) (D 580 (word64 18422818335611355050 18374966859414961920) E E)) (D 583 (word64 18429010879589711808 18374966859414961920) (D 582 (word64 18429010879577128704 18429010879577128704) E E) (D 584 (word64 18429010879589711808 18429010879589711808) E E))) (D 589 (word64 18432388629994982604 18432388629994982604) (D 587 (word64 18432387754677305088 18432387754677305088) (D 586 (word64 18432332555757604044 18432332555757604044) E E) (D 588 (word64 18432388626559008768 18432388626559008768) E E)) (D 591 (word64 18432388630850633676 0) (D 590 (word64 18432388630837264128 18432388630837264128) E E) E)))) (D 608 (word64 18442505391958978800 0) (D 600 (word64 18441958926089912302 18441958926089912302) (D 596 (word64 18441677528422547456 18441677528422547456) (D 594 (word64 18432388630850633676 18432388630850633676) (D 593 (word64 18432388630850633676 18374966859414961920) E E) (D 595 (word64 18438018216285503456 18374966859414961920) E E)) (D 598 (word64 18441958926089912302 0) (D 597 (word64 18441958921796059136 18441958921796059136) E E) (D 599 (word64 18441958926089912302 18374966859414961920) E E))) (D 604 (word64 18442428082547632800 18374873400926579200) (D 602 (word64 18442240478376099840 18442240478360371200) (D 601 (word64 18442240478376099840 18374686483949813760) E E) (D 603 (word64 18442240478376099840 18442240478376099840) E E)) (D 606 (word64 18442505387664998400 18442505387664998400) (D 605 (word64 18442465603381939392 18374910784321932288) E E) (D 607 (word64 18442505391943188480 18442505391943188480) E E)))) (D 616 (word64 18442520853841248000 18442520853841248000) (D 612 (word64 18442518586082774016 18442518586082774016) (D 610 (word64 18442505391958978800 18442505391958978800) (D 609 (word64 18442505391958978800 18374686483949813760) E E) (D 611 (word64 18442516387075259120 18374873400926579200) E E)) (D 614 (word64 18442520853825519360 18442520853825519360) (D 613 (word64 18442518586098515184 18374910784321932288) E E) (D 615 (word64 18442520853841248000 18374966859414961920) E E))) (D 620 (word64 18442521880339415040 18374966855136706560) (D 618 (word64 18442521678474969024 18374966859414961920) (D 617 (word64 18442521541036015520 18374966859414961920) E E) (D 619 (word64 18442521880339415040 17361641477096079360) E E)) (D 622 (word64 18442521884381737200 0) (D 621 (word64 18442521880339415040 18442521880339415040) E E) E)))))) (D 686 (word64 18446603890271944832 18446603890271944832) (D 655 (word64 18446462602741415936 18446462602741415936) (D 639 (word64 18445336677350834170 0) (D 631 (word64 18442521884633399280 18429010879577128704) (D 627 (word64 18442521884633399280 0) (D 625 (word64 18442521884617670400 18374966859414961920) (D 624 (word64 18442521884381737200 18442521884381737200) E E) (D 626 (word64 18442521884617670400 18442521884617670400) E E)) (D 629 (word64 18442521884633399280 18374966859414961920) (D 628 (word64 18442521884633399280 17361641481138401520) E E) (D 630 (word64 18442521884633399280 18420003542883434240) E E))) (D 635 (word64 18442521884633399280 18442521884633399280) (D 633 (word64 18442521884633399280 18442521880339415040) (D 632 (word64 18442521884633399280 18442520853825519360) E E) (D 634 (word64 18442521884633399280 18442521884617670400) E E)) (D 637 (word64 18445055228143861760 18445055228143861760) (D 636 (word64 18443366322448629747 18374966859414961920) E E) (D 638 (word64 18445336673056194560 18445336673056194560) E E)))) (D 647 (word64 18445899635894321148 18374966859414961920) (D 643 (word64 18445618178097414144 18432107379212156928) (D 641 (word64 18445336677350834170 18422818335611355050) (D 640 (word64 18445336677350834170 18374966859414961920) E E) (D 642 (word64 18445336677350834170 18445336677350834170) E E)) (D 645 (word64 18445899631599550464 18445899631599550464) (D 644 (word64 18445618178097414144 18445618178097414144) E E) (D 646 (word64 18445899635894321148 0) E E))) (D 651 (word64 18446462598732840960 18446462598732840960) (D 649 (word64 18445899635894321148 18445899635894321148) (D 648 (word64 18445899635894321148 18432388630850633676) E E) (D 650 (word64 18446462598732840960 0) E E)) (D 653 (word64 18446462601596108800 18446462601596108800) (D 652 (word64 18446462598732840960 18446744073709551615) E E) (D 654 (word64 18446462602168762368 18446462602168762368) E E))))) (D 671 (word64 18446462603027742720 18446462603011031040) (D 663 (word64 18446462603027742720 14757170082422194176) (D 659 (word64 18446462603026759680 18446462603011031040) (D 657 (word64 18446462602977214464 18446462602977214464) (D 656 (word64 18446462602775101440 18446462602775101440) E E) (D 658 (word64 18446462603011031040 18446462603011031040) E E)) (D 661 (word64 18446462603027742720 0) (D 660 (word64 18446462603026759680 18446462603026759680) E E) (D 662 (word64 18446462603027742720 12297641735351828480) E E))) (D 667 (word64 18446462603027742720 18374686483949813760) (D 665 (word64 18446462603027742720 17361376567555522560) (D 664 (word64 18446462603027742720 17216698429492559872) E E) (D 666 (word64 18446462603027742720 18229445395933298688) E E)) (D 669 (word64 18446462603027742720 18442240478376099840) (D 668 (word64 18446462603027742720 18432107379212156928) E E) (D 670 (word64 18446462603027742720 18446462598732840960) E E)))) (D 679 (word64 18446465914447528707 18446465914447528707) (D 675 (word64 18446462603027808255 18446462603027808255) (D 673 (word64 18446462603027808255 0) (D 672 (word64 18446462603027742720 18446744073709551615) E E) (D 674 (word64 18446462603027808255 4294967295) E E)) (D 677 (word64 18446463698244403455 0) (D 676 (word64 18446462667452252175 18446462667452252175) E E) (D 678 (word64 18446463698244403455 18446463698244403455) E E))) (D 683 (word64 18446518897164091392 18446518897164091392) (D 681 (word64 18446479160126672655 18446479160126672655) (D 680 (word64 18446473641093696010 18446473641093696010) E E) (D 682 (word64 18446481367739863313 18446481367739863313) E E)) (D 685 (word64 18446556426588345685 18446556426588345685) (D 684 (word64 18446518897164104499 18446518897164104499) E E) E))))) (D 717 (word64 18446687779573189836 18374910784321932288) (D 702 (word64 18446650250148939912 18446650250148939912) (D 694 (word64 18446639212082995360 0) (D 690 (word64 18446612720724707464 18446462603027742720) (D 688 (word64 18446612720724672512 18446612720724672512) (D 687 (word64 18446612136609155072 18446612136609155072) E E) (D 689 (word64 18446612720724707464 0) E E)) (D 692 (word64 18446639207788052480 18446639207788052480) (D 691 (word64 18446612720724707464 18446612720724707464) E E) (D 693 (word64 18446639212082954240 18446639212082954240) E E))) (D 698 (word64 18446650245854003200 18446650245854003200) (D 696 (word64 18446649520004464640 18446649520004464640) (D 695 (word64 18446639212082995360 18446639212082995360) E E) (D 697 (word64 18446649520004508160 18446649520004508160) E E)) (D 700 (word64 18446650250148904960 18446462603027742720) (D 699 (word64 18446650248717314730 18446650248717314730) E E) (D 701 (word64 18446650250148904960 18446650250148904960) E E)))) (D 710 (word64 18446674533894045888 18446674533894045888) (D 706 (word64 18446650250148948650 18446462603027742720) (D 704 (word64 18446650250148948650 12297829382473034410) (D 703 (word64 18446650250148948650 0) E E) (D 705 (word64 18446650250148948650 18374873400926579200) E E)) (D 708 (word64 18446650250148948650 18446650250148948650) (D 707 (word64 18446650250148948650 18446650245854003200) E E) (D 709 (word64 18446674533894045888 0) E E))) (D 714 (word64 18446687779573137408 18446687779573137408) (D 712 (word64 18446687775278235648 18446687775278235648) (D 711 (word64 18446686903399861248 18446686903399861248) E E) (D 713 (word64 18446687778714209484 18446687778714209484) E E)) (D 716 (word64 18446687779573189836 14757395258967641292) (D 715 (word64 18446687779573189836 0) E E) E)))) (D 733 (word64 18446727516610621680 17361641481138401520) (D 725 (word64 18446727512315658240 17361641477096079360) (D 721 (word64 18446725304702468096 18446725304702468096) (D 719 (word64 18446687779573189836 18446687775278235648) (D 718 (word64 18446687779573189836 18446462603027742720) E E) (D 720 (word64 18446687779573189836 18446687779573189836) E E)) (D 723 (word64 18446725308997431022 18446725308997431022) (D 722 (word64 18446725308997431022 0) E E) (D 724 (word64 18446726485818470400 18446726485818470400) E E))) (D 729 (word64 18446727516357980400 18446727516357980400) (D 727 (word64 18446727516357980400 0) (D 726 (word64 18446727512315658240 18446727512315658240) E E) (D 728 (word64 18446727516357980400 18446462598732840960) E E)) (D 731 (word64 18446727516610560000 18446727516610560000) (D 730 (word64 18446727516610560000 17361641477096079360) E E) (D 732 (word64 18446727516610621680 0) E E)))) (D 741 (word64 18446740757994799104 18446740757994799104) (D 737 (word64 18446727516610621680 18446727516610621680) (D 735 (word64 18446727516610621680 18446462603027742720) (D 734 (word64 18446727516610621680 18374950366740541440) E E) (D 736 (word64 18446727516610621680 18446727512315658240) E E)) (D 739 (word64 18446738554676574970 0) (D 738 (word64 18446738550381608960 18446738550381608960) E E) (D 740 (word64 18446738554676574970 18446738554676574970) E E))) (D 745 (word64 18446742974197923840 18446742974197923840) (D 743 (word64 18446740762289765628 0) (D 742 (word64 18446740762289753292 17361641477096079360) E E) (D 744 (word64 18446740762289765628 18446740762289765628) E E)) (D 747 (word64 18446742978492825600 18446742978492825600) (D 746 (word64 18446742978476179200 18446742978476179200) E E) E))))))) (D 873 (word64 18446744073709529770 18446744073709529770) (D 811 (word64 18446744072277895850 18446744069414584320) (D 780 (word64 18446744069414588175 18446744069414588175) (D 764 (word64 18446744069414584320 0) (D 756 (word64 18446743854666219468 0) (D 752 (word64 18446743704342364160 18446743704342364160) (D 750 (word64 18446742978492890880 18446462603027742720) (D 749 (word64 18446742978492890880 18374966859414961920) E E) (D 751 (word64 18446742978492890880 18446742978492890880) E E)) (D 754 (word64 18446743708637331370 18374966859414961920) (D 753 (word64 18446743708637331370 0) E E) (D 755 (word64 18446743708637331370 18446743708637331370) E E))) (D 760 (word64 18446744009285042160 0) (D 758 (word64 18446743854666219468 18446743854666219468) (D 757 (word64 18446743854666219468 18374966859414961920) E E) (D 759 (word64 18446744004990074880 18446744004990074880) E E)) (D 762 (word64 18446744009285042160 18446742978492890880) (D 761 (word64 18446744009285042160 18374966859414961920) E E) (D 763 (word64 18446744009285042160 18446744009285042160) E E)))) (D 772 (word64 18446744069414584320 18442521880339415040) (D 768 (word64 18446744069414584320 17361641477096079360) (D 766 (word64 18446744069414584320 14757395255531667456) (D 765 (word64 18446744069414584320 12297829379609722880) E E) (D 767 (word64 18446744069414584320 17216961131453612032) E E)) (D 770 (word64 18446744069414584320 18229723550950883328) (D 769 (word64 18446744069414584320 18085043205308416000) E E) (D 771 (word64 18446744069414584320 18374966855136706560) E E))) (D 776 (word64 18446744069414584320 18446744069431296255) (D 774 (word64 18446744069414584320 18446650245854003200) (D 773 (word64 18446744069414584320 18446462598732840960) E E) (D 775 (word64 18446744069414584320 18446727512315658240) E E)) (D 778 (word64 18446744069414584320 18446744073456906480) (D 777 (word64 18446744069414584320 18446744069667229455) E E) (D 779 (word64 18446744069414584320 18446744073709551615) E E))))) (D 796 (word64 18446744069700915473 18446744069700915473) (D 788 (word64 18446744069498799365 18446744069498799365) (D 784 (word64 18446744069431296255 0) (D 782 (word64 18446744069414649855 18446744069414649855) (D 781 (word64 18446744069414606165 18446744069414606165) E E) (D 783 (word64 18446744069415567375 18446744069415567375) E E)) (D 786 (word64 18446744069431296255 18446744069431296255) (D 785 (word64 18446744069431296255 18446744069414584320) E E) (D 787 (word64 18446744069465113347 18446744069465113347) E E))) (D 792 (word64 18446744069667225600 18446744069667225600) (D 790 (word64 18446744069616700428 18446744069616700428) (D 789 (word64 18446744069583014410 18446744069583014410) E E) (D 791 (word64 18446744069666246400 18446744069666246400) E E)) (D 794 (word64 18446744069667229455 18446744069667229455) (D 793 (word64 18446744069667229455 18446744069414584320) E E) (D 795 (word64 18446744069667229455 18446744073709551615) E E)))) (D 804 (word64 18446744072109465760 18446744072109465760) (D 800 (word64 18446744070846240085 18446744070846240085) (D 798 (word64 18446744070840669440 18446744070840669440) (D 797 (word64 18446744070273577779 18446744070273577779) E E) (D 799 (word64 18446744070846240085 18446744069414584320) E E)) (D 802 (word64 18446744071705233544 18446744069414584320) (D 801 (word64 18446744071696320512 18446744071696320512) E E) (D 803 (word64 18446744071705233544 18446744071705233544) E E))) (D 808 (word64 18446744072277852160 18446744072277852160) (D 806 (word64 18446744072266754560 18446744072266754560) (D 805 (word64 18446744072266711040 18446744072266711040) E E) (D 807 (word64 18446744072277852160 18446744069414584320) E E)) (D 810 (word64 18446744072277895850 12297829382473034410) (D 809 (word64 18446744072277895850 0) E E) E))))) (D 842 (word64 18446744073625336570 0) (D 827 (word64 18446744073423211724 18446744069414584320) (D 819 (word64 18446744072849771712 18446744072837188608) (D 815 (word64 18446744072648442048 18446744072648442048) (D 813 (word64 18446744072635858944 18446744072635858944) (D 812 (word64 18446744072277895850 18446744072277895850) E E) (D 814 (word64 18446744072648442048 18446744069414584320) E E)) (D 817 (word64 18446744072837188608 18446744069414584320) (D 816 (word64 18446744072837136384 18446744072837136384) E E) (D 818 (word64 18446744072837188608 18446744072837188608) E E))) (D 823 (word64 18446744072850558156 14757395258967641292) (D 821 (word64 18446744072850505728 18446744072850505728) (D 820 (word64 18446744072850505728 18446744069414584320) E E) (D 822 (word64 18446744072850558156 0) E E)) (D 825 (word64 18446744072850558156 18446744072837188608) (D 824 (word64 18446744072850558156 18446744069414584320) E E) (D 826 (word64 18446744072850558156 18446744072850558156) E E)))) (D 835 (word64 18446744073456894144 18446744069414584320) (D 831 (word64 18446744073441116160 18446744073441116160) (D 829 (word64 18446744073423220462 18446744069414584320) (D 828 (word64 18446744073423220462 0) E E) (D 830 (word64 18446744073423220462 18446744073423220462) E E)) (D 833 (word64 18446744073456844800 18446744069414584320) (D 832 (word64 18446744073441177600 18446744073441177600) E E) (D 834 (word64 18446744073456844800 18446744073456844800) E E))) (D 839 (word64 18446744073456906480 18446744069414584320) (D 837 (word64 18446744073456906480 17361641481138401520) (D 836 (word64 18446744073456906480 0) E E) (D 838 (word64 18446744073456906480 18374966859163299840) E E)) (D 841 (word64 18446744073456906480 18446744073456906480) (D 840 (word64 18446744073456906480 18446744073441177600) E E) E)))) (D 858 (word64 18446744073706209228 18446744073706209228) (D 850 (word64 18446744073692774400 18446744073692774400) (D 846 (word64 18446744073659022588 0) (D 844 (word64 18446744073625336570 18446744073625336570) (D 843 (word64 18446744073625336570 18446744069414584320) E E) (D 845 (word64 18446744073659010252 18446744069414584320) E E)) (D 848 (word64 18446744073659022588 18446744073659022588) (D 847 (word64 18446744073659022588 18446744069414584320) E E) (D 849 (word64 18446744073692774400 18446744069414584320) E E))) (D 854 (word64 18446744073692839680 18446744069414584320) (D 852 (word64 18446744073692839680 0) (D 851 (word64 18446744073692826624 18446744073692826624) E E) (D 853 (word64 18446744073692839680 18374966859414961920) E E)) (D 856 (word64 18446744073692839680 18446744073709551615) (D 855 (word64 18446744073692839680 18446744073692839680) E E) (D 857 (word64 18446744073703980970 18446744073703980970) E E)))) (D 866 (word64 18446744073709486080 18446462603027742720) (D 862 (word64 18446744073708568560 18446744069414584320) (D 860 (word64 18446744073708568560 0) (D 859 (word64 18446744073708503040 18446744073692774400) E E) (D 861 (word64 18446744073708568560 18374966859414961920) E E)) (D 864 (word64 18446744073708568560 18446744073708568560) (D 863 (word64 18446744073708568560 18446744073692839680) E E) (D 865 (word64 18446744073709486080 0) E E))) (D 870 (word64 18446744073709521032 18446744069414584320) (D 868 (word64 18446744073709486080 18446744073692774400) (D 867 (word64 18446744073709486080 18446744069414584320) E E) (D 869 (word64 18446744073709486080 18446744073709486080) E E)) (D 872 (word64 18446744073709529770 18446744069414584320) (D 871 (word64 18446744073709529770 0) E E) E)))))) (D 935 (word64 18446744073709551615 14757395258967641292) (D 904 (word64 18446744073709551615 1229782938247303441) (D 889 (word64 18446744073709551615 93823560602965) (D 881 (word64 18446744073709547760 18446744073709547760) (D 877 (word64 18446744073709538508 18446744073692826624) (D 875 (word64 18446744073709538508 0) (D 874 (word64 18446744073709535424 18446744069414584320) E E) (D 876 (word64 18446744073709538508 18446744069414584320) E E)) (D 879 (word64 18446744073709547760 0) (D 878 (word64 18446744073709538508 18446744073709538508) E E) (D 880 (word64 18446744073709547760 18446744069414584320) E E))) (D 885 (word64 18446744073709551615 4278255360) (D 883 (word64 18446744073709551615 0) (D 882 (word64 18446744073709551360 18446744073709551360) E E) (D 884 (word64 18446744073709551615 252645135) E E)) (D 887 (word64 18446744073709551615 16557098929935) (D 886 (word64 18446744073709551615 4294967295) E E) (D 888 (word64 18446744073709551615 56294136361779) E E)))) (D 897 (word64 18446744073709551615 361700864190383365) (D 893 (word64 18446744073709551615 4222189076152335) (D 891 (word64 18446744073709551615 281470681743360) (D 890 (word64 18446744073709551615 280375465148160) E E) (D 892 (word64 18446744073709551615 281470681808895) E E)) (D 895 (word64 18446744073709551615 71777214294589695) (D 894 (word64 18446744073709551615 71777214277877760) E E) (D 896 (word64 18446744073709551615 217020518514230019) E E))) (D 901 (word64 18446744073709551615 1085086035472220160) (D 899 (word64 18446744073709551615 868082074056920076) (D 898 (word64 18446744073709551615 723401728380766730) E E) (D 900 (word64 18446744073709551615 1080880403494997760) E E)) (D 903 (word64 18446744073709551615 1085102592571150095) (D 902 (word64 18446744073709551615 1085102592318504960) E E) E)))) (D 920 (word64 18446744073709551615 12297641732488560640) (D 912 (word64 18446744073709551615 9838263503687778304) (D 908 (word64 18446744073709551615 6124988953138320640) (D 906 (word64 18446744073709551615 3689348813882916864) (D 905 (word64 18446744073709551615 3674993371882992384) E E) (D 907 (word64 18446744073709551615 3689348814741910323) E E)) (D 910 (word64 18446744073709551615 6148914691236517205) (D 909 (word64 18446744073709551615 6148914689804861440) E E) (D 911 (word64 18446744073709551615 9799982325021313024) E E))) (D 916 (word64 18446744073709551615 11574427654092267680) (D 914 (word64 18446744073709551615 11529390970613309440) (D 913 (word64 18446744073709551615 9838263505978427528) E E) (D 915 (word64 18446744073709551615 11574427651397386240) E E)) (D 918 (word64 18446744073709551615 12249977903424471040) (D 917 (word64 18446744073709551615 12249790989299875840) E E) (D 919 (word64 18446744073709551615 12249977906276641280) E E)))) (D 928 (word64 18446744073709551615 14699749187159851008) (D 924 (word64 18446744073709551615 12297829382473034410) (D 922 (word64 18446744073709551615 12297829379609722880) (D 921 (word64 18446744073709551615 12297641735351828480) E E) (D 923 (word64 18446744073709551615 12297829382461893120) E E)) (D 926 (word64 18446744073709551615 13889313181676863488) (D 925 (word64 18446744073709551615 13835269164735971328) E E) (D 927 (word64 18446744073709551615 13889313184910721216) E E))) (D 932 (word64 18446744073709551615 14757170082422194176) (D 930 (word64 18446744073709551615 14699973487531969536) (D 929 (word64 18446744073709551615 14699973484109365248) E E) (D 931 (word64 18446744073709551615 14757170078986272768) E E)) (D 934 (word64 18446744073709551615 14757395258954271744) (D 933 (word64 18446744073709551615 14757395255531667456) E E) E))))) (D 966 (word64 18446744073709551615 18422818335600213760) (D 951 (word64 18446744073709551615 18229723550950883328) (D 943 (word64 18446744073709551615 17361376567555522560) (D 939 (word64 18446744073709551615 17293822573129236480) (D 937 (word64 18446744073709551615 17216961131453612032) (D 936 (word64 18446744073709551615 17149969068787297792) E E) (D 938 (word64 18446744073709551615 17216961135462248174) E E)) (D 941 (word64 18446744073709551615 17294086455919964160) (D 940 (word64 18446744073709551615 17294086451893370880) E E) (D 942 (word64 18446744073709551615 17361376563513262080) E E))) (D 947 (word64 18446744073709551615 18014673391583296000) (D 945 (word64 18446744073709551615 17361641481122672640) (D 944 (word64 18446744073709551615 17361641477096079360) E E) (D 946 (word64 18446744073709551615 17361641481138401520) E E)) (D 949 (word64 18446744073709551615 18085043209519168250) (D 948 (word64 18446744073709551615 18085043205308416000) E E) (D 950 (word64 18446744073709551615 18158790778715962368) E E)))) (D 959 (word64 18446744073709551615 18374966857988876800) (D 955 (word64 18446744073709551615 18374873400926579200) (D 953 (word64 18446744073709551615 18374686479671623680) (D 952 (word64 18446744073709551615 18229723555195321596) E E) (D 954 (word64 18446744073709551615 18374686483949813760) E E)) (D 957 (word64 18446744073709551615 18374950366740541440) (D 956 (word64 18446744073709551615 18374910784321932288) E E) (D 958 (word64 18446744073709551615 18374966855136706560) E E))) (D 963 (word64 18446744073709551615 18374966859414961920) (D 961 (word64 18446744073709551615 18374966859163299840) (D 960 (word64 18446744073709551615 18374966858559310848) E E) (D 962 (word64 18446744073709551615 18374966859414896640) E E)) (D 965 (word64 18446744073709551615 18422818331321958400) (D 964 (word64 18446744073709551615 18379189048491114255) E E) E)))) (D 982 (word64 18446744073709551615 18446727516610621680) (D 974 (word64 18446744073709551615 18446462598732840960) (D 970 (word64 18446744073709551615 18432388630850633676) (D 968 (word64 18446744073709551615 18432388626559008768) (D 967 (word64 18446744073709551615 18422818335611355050) E E) (D 969 (word64 18446744073709551615 18432388630837264128) E E)) (D 972 (word64 18446744073709551615 18442521884617670400) (D 971 (word64 18446744073709551615 18442521880339415040) E E) (D 973 (word64 18446744073709551615 18442521884633399280) E E))) (D 978 (word64 18446744073709551615 18446650250148948650) (D 976 (word64 18446744073709551615 18446462603027742720) (D 975 (word64 18446744073709551615 18446462603011031040) E E) (D 977 (word64 18446744073709551615 18446650245854003200) E E)) (D 980 (word64 18446744073709551615 18446687779573189836) (D 979 (word64 18446744073709551615 18446687775278235648) E E) (D 981 (word64 18446744073709551615 18446727512315658240) E E)))) (D 990 (word64 18446744073709551615 18446744072837188608) (D 986 (word64 18446744073709551615 18446744069414584320) (D 984 (word64 18446744073709551615 18446742978476179200) (D 983 (word64 18446744073709551615 18446742974197923840) E E) (D 985 (word64 18446744073709551615 18446742978492890880) E E)) (D 988 (word64 18446744073709551615 18446744072266754560) (D 987 (word64 18446744073709551615 18446744069667229455) E E) (D 989 (word64 18446744073709551615 18446744072277895850) E E))) (D 994 (word64 18446744073709551615 18446744073692774400) (D 992 (word64 18446744073709551615 18446744073441177600) (D 991 (word64 18446744073709551615 18446744072850558156) E E) (D 993 (word64 18446744073709551615 18446744073456906480) E E)) (D 996 (word64 18446744073709551615 18446744073709486080) (D 995 (word64 18446744073709551615 18446744073692839680) E E) E)))))))))


def nodeStaticStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) : Nat → DecorBank → Bool
  | 0, ds => raw ds == [goal]
  | k+1, ds => decide (ds.length ≤ k+2) &&
      nextD_cov dm mp k (k+2-ds.length) ds
        (fun dzs => !virtualStaticClosed dict roots tree gate k dzs)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nodeStaticStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm mp goal : Nat) (gate : Nat → DecorBank → Bool) (s : Nat) (ds : DecorBank) :
    nodeStaticStream dict roots tree dm mp goal gate s ds =
      nodeStatic dict roots tree goal gate s ds (rawFastChildren dm mp s ds) := by
  cases s with
  | zero => rfl
  | succ k =>
      simp only [nodeStaticStream, nodeStatic, rawFastChildren_any_eq]

def staticCheckStream (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorate pairs)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticCheckStream_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs : List (Nat × Nat)) (code : Nat) :
    staticCheckStream dict roots tree dm goal pairs code =
      staticCheckCode dict roots tree dm goal pairs code := by
  simp only [staticCheckStream, staticCheckCode]
  cases hd : decodeBank dict roots code with
  | none => rfl
  | some ws => simp only [nodeStaticStream_eq]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem staticTreeStream_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree} {dm T : Nat}
    (hdm : dm &&& mask256 = dm) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (h : tree.all (staticCheckStream dict roots tree dm (T &&& dm) pairs) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have heq : staticCheckStream dict roots tree dm (T &&& dm) pairs =
      staticCheckCode dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckStream_eq dict roots tree dm (T &&& dm) pairs code
  rw [heq] at h
  exact staticTree_sound hdm pairs hp h


def projectGrouped (plan : List (Nat × Nat)) (w : Nat) : Nat :=
  plan.foldl (fun acc p => if w.testBit p.1 then acc ||| p.2 else acc) 0

def projectionPlanOK (rs : List Nat) (plan : List (Nat × Nat)) : Bool :=
  plan.all (fun p => decide (p.2 &&& maskP rs.length = p.2) &&
    (List.range rs.length).all (fun i => !p.2.testBit i || decide (rs[i]? = some p.1))) &&
  (List.range rs.length).all (fun i =>
    plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)))

theorem projectGrouped_testBit (plan : List (Nat × Nat)) (w i : Nat) :
    (projectGrouped plan w).testBit i =
      plan.any (fun p => w.testBit p.1 && p.2.testBit i) := by
  have hf : (fun (acc : Nat) (p : Nat × Nat) => if w.testBit p.1 then acc ||| p.2 else acc) =
      (fun acc p => acc ||| (if w.testBit p.1 then p.2 else 0)) := by
    funext acc p
    cases w.testBit p.1 <;> simp
  rw [projectGrouped, hf, foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
  apply List.any_congr rfl
  intro p
  cases w.testBit p.1 <;> simp

set_option maxHeartbeats 0 in
theorem projectGrouped_eq (rs : List Nat) (plan : List (Nat × Nat))
    (h : projectionPlanOK rs plan = true) (w : Nat) :
    projectGrouped plan w = projBit rs w := by
  have hs :
      (∀ p ∈ plan, (p.2 &&& maskP rs.length = p.2) ∧
        ∀ i ∈ List.range rs.length, (!p.2.testBit i || decide (rs[i]? = some p.1)) = true) ∧
      (∀ i ∈ List.range rs.length,
        plan.any (fun p => p.2.testBit i && decide (rs[i]? = some p.1)) = true) := by
    simpa only [projectionPlanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [projectGrouped_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp only [hi, dite_true]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ho
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
      have hw : w.testBit p.1 = true := (Bool.and_eq_true_iff.mp hb).1
      have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
      have hr := (hs.1 p hp).2 i (List.mem_range.mpr hi)
      have hr' : rs[i]? = some p.1 := by simpa only [hm, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] using hr
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hr'
      simpa only [he] using hw
    · intro hw
      obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp (hs.2 i (List.mem_range.mpr hi))
      have hh : p.2.testBit i = true ∧ rs[i]? = some p.1 := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      have he : rs[i] = p.1 := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using hh.2
      exact List.any_eq_true.mpr ⟨p, hp, by simpa only [hh.1, Bool.and_true, he] using hw⟩
  · simp only [hi, dite_false]
    apply Bool.eq_false_iff.mpr
    intro ho
    obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp ho
    have hm : p.2.testBit i = true := (Bool.and_eq_true_iff.mp hb).2
    have he := congrArg (fun x : Nat => x.testBit i) (hs.1 p hp).1
    simp only [Nat.testBit_and, maskP, Nat.testBit_two_pow_sub_one, hi, decide_false,
      Bool.and_false] at he
    rw [hm] at he
    cases he


def decorateGrouped (left right : List (Nat × Nat)) (w : Nat) : DecorWord :=
  (w, projectGrouped left w, projectGrouped right w)

theorem decorateGrouped_eq (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) :
    decorateGrouped left right = decorate pairs := by
  funext w
  simp only [decorateGrouped, decorate, PEqualNP.Outside.V_meta_97123__k11_aux.decorate, PEqualNP.Outside.V_meta_97123__k11_aux.CombinedMemo7.decorate,
    projectGrouped_eq (pairs.map Prod.fst) left hl,
    projectGrouped_eq (pairs.map Prod.snd) right hr]

def staticCheckGrouped (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat)) (code : Nat) : Bool :=
  match decodeBank dict roots code with
  | none => false
  | some ws =>
      let k := decodeCost code
      let ds := ws.map (decorateGrouped left right)
      let gate := cheapGate (maskP pairs.length)
      !gate k ds || !nodeStaticStream dict roots tree dm (maskP pairs.length) goal gate k ds

theorem staticCheckGrouped_eq (dict : WordDict) (roots : List Nat) (tree : CodeTree)
    (dm goal : Nat) (pairs left right : List (Nat × Nat))
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true) (code : Nat) :
    staticCheckGrouped dict roots tree dm goal pairs left right code =
      staticCheckStream dict roots tree dm goal pairs code := by
  simp only [staticCheckGrouped, staticCheckStream, decorateGrouped_eq pairs left right hl hr]

theorem staticTreeGrouped_sound {dict : WordDict} {roots : List Nat} {tree : CodeTree}
    {dm T : Nat} (hdm : dm &&& mask256 = dm) (pairs left right : List (Nat × Nat))
    (hp : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hl : projectionPlanOK (pairs.map Prod.fst) left = true)
    (hr : projectionPlanOK (pairs.map Prod.snd) right = true)
    (h : tree.all (staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right) = true) :
    ∀ code, tree.contains code = true → CodeSound dict roots dm (T &&& dm) code := by
  have he : staticCheckGrouped dict roots tree dm (T &&& dm) pairs left right =
      staticCheckStream dict roots tree dm (T &&& dm) pairs := by
    funext code
    exact staticCheckGrouped_eq dict roots tree dm (T &&& dm) pairs left right hl hr code
  rw [he] at h
  exact staticTreeStream_sound hdm pairs hp h

def leftPlan : List (Nat × Nat) := [(11, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4504561708466176 2048) 0) 17450349044432896) 0) 0) 0) 0) 155648) 0)), (15, (word64 (word64 (word64 (word64 (word64 (word64 126100794918305792 0) 0) 0) 0) 2203318222848) 288230376151711744)), (26, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1127119945990144 0) 58720256) 564044104728576) 0) 0) 0) 0) 34628698112) 0)), (27, (word64 (word64 (word64 (word64 (word64 (word64 (word64 8384512 0) 0) 0) 0) 0) 0) 294912)), (29, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 211106234105856 0) 2063) 18302628885633695744) 0) 0) 0) 0) 0) 600)), (30, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1008 32768) 2061584302080) 0) 0) 0) 0) 17867198169088)), (31, (word64 (word64 (word64 (word64 (word64 525635277553664 0) 0) 0) 0) 1073741824)), (37, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 15397476630528 0) 0) 0) 8444250374537216) 0) 0) 0) 16777216) 281474980904960)), (39, (word64 (word64 (word64 (word64 (word64 (word64 1920 35252017823744) 0) 0) 0) 0) 549755830273)), (43, (word64 (word64 (word64 (word64 (word64 (word64 8353856 0) 0) 0) 0) 0) 1829587348619264)), (45, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 1) 17861276122151387136) 0) 0) 0) 0) 2199090888704)), (47, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 504403158265495552 8796093022208) 62) 0) 0) 0) 0) 2) 0)), (53, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 72040001851883520 0) 0) 0) 0) 0) 0) 70656) 0)), (54, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9570150349078528 549688705024) 0) 0) 0) 0) 0) 0) 17213423616) 18874368)), (55, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 12304 8070458778585137152) 0) 0) 0) 0) 0) 0) 67108864) 68719476736)), (58, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2031 9799841585251221504) 0) 0) 0) 0) 0) 0) 541065280) 0)), (59, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2048 0) 287667426198290432) 0) 0) 0) 0) 0) 0) 21474836480)), (61, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 549481003089920) 0) 0) 0) 0) 0) 0) 11258999068426240)), (62, (word64 (word64 (word64 (word64 (word64 (word64 (word64 274743689216 0) 0) 0) 0) 0) 0) 135168)), (63, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 62914560 4398046511104) 0) 0) 0) 0) 0) 0) 0)), (71, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 52776558526464 4190208) 288230376151711744) 0) 0) 524288) 0) 0) 3363831808) 0)), (75, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1023 16140901064495857664) 0) 0) 0) 0) 0) 20) 18014398509481984)), (79, (word64 (word64 (word64 (word64 (word64 (word64 (word64 1729382256910270464 0) 576460752303423488) 0) 0) 1090921693184) 640) 0)), (85, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 281475681353728 0) 0) 0) 0) 0) 0) 8572109056) 1236950581248) 2377900603251621888)), (86, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2251810555314176 0) 0) 0) 0) 0) 128) 17825280) 1048576) 9502720)), (87, (word64 (word64 (word64 127 17293822569102704640) 0) 70368744177668)), (90, (word64 (word64 936609084516335616 4611686018427387904) 1101927546880)), (91, (word64 (word64 72196132503027712 92358976765952) 144115188075855872)), (93, (word64 (word64 255 10376337521926733824) 35184372089984)), (94, (word64 3454683135248171008 4611686018427387904)), (95, (word64 (word64 (word64 (word64 (word64 2048 25769803776) 0) 0) 3940649673949184) 0)), (101, (word64 (word64 (word64 (word64 279245888684032 0) 0) 549755813920) 1152921504606846976)), (103, (word64 (word64 (word64 (word64 281474992947200 0) 144115188075855872) 0) 2304)), (107, (word64 (word64 (word64 (word64 (word64 56 2203301445632) 0) 0) 0) 8805219827712)), (109, (word64 (word64 (word64 (word64 (word64 260036 0) 0) 0) 262152) 576460752303423488)), (111, (word64 (word64 (word64 (word64 (word64 262144 359162070282797056) 0) 0) 0) 4398046511104)), (117, (word64 (word64 (word64 (word64 (word64 3 18087019053473333312) 134217728) 0) 0) 171798691840)), (118, (word64 (word64 (word64 2164462190592 0) 0) 4503599627370530)), (119, (word64 (word64 (word64 6597069913600 0) 0) 8192)), (122, (word64 (word64 (word64 34426700032 0) 2097152) 36028797052518400)), (123, (word64 (word64 (word64 (word64 191 16140901064495857664) 0) 343597383680) 0)), (125, (word64 (word64 (word64 (word64 16128 4626744929681408) 0) 1) 9223372036854775808)), (126, (word64 (word64 (word64 139479647053152256 0) 2304) 0)), (127, (word64 (word64 (word64 2161727821137838080 0) 0) 0))]

def rightPlan : List (Nat × Nat) := [(1, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2048 0) 0) 562949953421312) 0) 0) 0) 0) 0)), (2, (word64 (word64 (word64 (word64 (word64 (word64 2200096997376 0) 0) 0) 0) 0) 0)), (3, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2097664 4194304) 18014398509484032) 1073741824) 0) 0) 0) 131072) 0)), (4, (word64 (word64 (word64 (word64 (word64 1125899906842624 0) 0) 0) 0) 0)), (5, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 36028797020012544 2048) 36028797018963968) 4611686020574871552) 34359738368) 0) 4294967296) 0) 281474976710656)), (6, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 34360262656 16) 72057594037927936) 4294967296) 0) 0) 524288) 0) 0)), (7, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 549755813888 1152921504606846976) 4398046511106) 2253998836940800) 281474976710656) 64) 0) 8388608) 288230376151711745)), (8, (word64 (word64 (word64 (word64 (word64 (word64 8798240505856 0) 0) 0) 0) 0) 0)), (9, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 256 2097156) 4294971392) 18014398509481984) 0) 0) 0) 16384) 0)), (10, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9223372036854775936 1048608) 16785408) 0) 0) 0) 576460752303423488) 34359746560) 0)), (12, (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 288230376185266176) 36028797018963968) 0) 0) 0) 0) 0)), (13, (word64 (word64 (word64 (word64 (word64 (word64 (word64 576742227280134144 17592186044420) 4507997673881664) 0) 0) 0) 8800387989504) 524800)), (14, (word64 (word64 (word64 (word64 (word64 (word64 (word64 137438953472 35184380477448) 576469548396445696) 0) 0) 0) 142936511610880) 17592186044416)), (16, (word64 (word64 (word64 (word64 (word64 (word64 8589934592 0) 0) 0) 0) 0) 0)), (17, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 18014398509481984 524288) 576460752303423488) 0) 0) 0) 2147483648) 0) 0)), (18, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 134217728) 262272) 0) 0) 0) 0) 288230376151973888) 524288) 0)), (19, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2048 1099511627776) 0) 70385924046848) 17592186044416) 0) 32) 70368744177664) 0) 262144)), (20, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 9007199523176448 256) 1152921504606846976) 0) 0) 0) 1073872896) 0) 0)), (21, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2199023255552 140737488355328) 0) 68987912192) 72057594037927936) 16) 0) 35184372092928) 2305843009213694016)), (22, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4398046511104 68719476736) 34359738368) 70368744177664) 0) 268435464) 0) 2305843026394611712) 134217728)), (23, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 278921216 4503600164503552) 4398046642688) 2305843009280802816) 8589934592) 0) 2199023255552) 536936448) 2251799813685248) 69793218564)), (24, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2 0) 65536) 4611686018427420672) 0) 0) 0) 0) 4611686018695823360) 0)), (25, (word64 (word64 (word64 (word64 (word64 (word64 (word64 144185556820033536 140806207832064) 140737488355328) 0) 0) 35184372088832) 1152921504606846976) 32784)), (28, (word64 (word64 (word64 (word64 (word64 (word64 (word64 35218731827200 137438953472) 281474976710656) 0) 0) 128) 281474976710656) 274877906952)), (32, (word64 (word64 (word64 (word64 (word64 1048576 0) 0) 0) 0) 0)), (33, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2251799813685248 0) 16384) 72057611217797120) 68719476736) 0) 0) 0) 4194304)), (34, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4 1073741824) 0) 64) 34359738368) 0) 0) 0) 0) 0)), (35, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4096 0) 72057594037927936) 281474976710672) 2097152) 25165824) 0) 0) 0) 140737488371712)), (36, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1125902054326272 0) 0) 144150372447944704) 137438953472) 0) 0) 16777216) 0)), (38, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8192 0) 17179869184) 32) 4194304) 32768) 536870912) 0) 33554432) 549755813888)), (40, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8 0) 0) 65536) 288230376151711744) 0) 0) 0) 0) 0)), (41, (word64 (word64 (word64 (word64 (word64 (word64 (word64 36055185298030592 1099511627776) 8388736) 33554432) 0) 0) 0) 565148976676864)), (42, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 288230376151711744 18014407099416576) 1126174784749568) 0) 67108864) 16384) 0) 64) 1125899906842624)), (44, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 144115188075856896 4294967296) 0) 16777472) 0) 0) 0) 0) 67108864)), (46, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 576460756631945216 1024) 134348928) 137439215616) 0) 140737488355328) 0) 2) 4096)), (48, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 32 562958543355904) 0) 0) 0) 0) 0) 0) 0) 0)), (49, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1152921504606846976 9007199321849856) 0) 33554432) 144115188075855872) 0) 0) 65536) 0)), (50, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2305843009213693952 4503601774854144) 549755813888) 0) 0) 1073774592) 0) 536870912) 16777216)), (51, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 64 281492173357056) 32768) 262400) 0) 0) 4611690416473899008) 0) 67108864) 4294967296)), (52, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16 0) 2200096997376) 0) 67108864) 562949953421312) 2147483648) 0) 1024) 2097152)), (56, (word64 (word64 (word64 (word64 (word64 (word64 (word64 2252899862183936 562949953421312) 0) 0) 65536) 0) 4194304) 0)), (57, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 128 140737496743936) 16384) 9223372036855300096) 1152921504606846976) 256) 9223372036854775808) 0) 0) 2251816993554432)), (60, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 256 70368815480832) 1) 0) 2305843284091600896) 512) 281474976710656) 0) 0) 9007199254872064)), (65, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 131136 0) 0) 0) 274877906944) 0) 268435456) 0) 0)), (66, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 65568 0) 0) 0) 0) 0) 1099511660544) 0) 0)), (67, (word64 (word64 (word64 (word64 (word64 (word64 2251799813685248 0) 134283264) 4) 18141941858304) 134217732) 0)), (68, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 32768 0) 0) 0) 549755813888) 0) 134234112) 0) 0)), (69, (word64 (word64 (word64 (word64 (word64 134218240 576460752303554560) 2) 274877907008) 1073741824) 1224979098644774912)), (70, (word64 (word64 (word64 (word64 262144 4294967297) 137438953472) 576460754450907136) 8388608)), (72, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 16 0) 0) 0) 0) 0) 36028797018963968) 0) 0)), (73, (word64 (word64 (word64 (word64 (word64 (word64 4503599627370496 1024) 268435456) 0) 8864812498976) 16) 0)), (74, (word64 (word64 (word64 (word64 (word64 (word64 (word64 33554432 9007199254740992) 0) 536870912) 256) 4432406249472) 288230376151711744) 18014400656965632)), (76, (word64 (word64 (word64 (word64 (word64 4 0) 0) 17179869200) 144115188075855872) 0)), (77, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 10133107768328192 16392) 2) 268435456) 9007199254740992) 288231475663340544) 0) 67108864) 1125899907105280) 35184372088832)), (78, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8196 0) 536870912) 549755813888) 1125899906842624) 562949953421312) 18014398509490176) 562958543356032) 0)), (80, (word64 (word64 9007199288299520 0) 0)), (81, (word64 (word64 (word64 (word64 1152921504606846976 0) 9223374235878031368) 1099511627776) 0)), (82, (word64 (word64 (word64 (word64 (word64 (word64 (word64 16777216 0) 0) 0) 8590196736) 4683743612465315840) 72057594037927936) 269484032)), (83, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4098 8192) 0) 2048) 1) 131072) 4503599627372800) 32768) 70368744177664)), (84, (word64 (word64 (word64 (word64 2305843009213693952 17179869184) 2305843009213693956) 36028934457917440) 65536)), (88, (word64 (word64 (word64 (word64 (word64 (word64 (word64 8388608 0) 0) 0) 524288) 2) 18031990695526400) 1099511627776)), (89, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1 4096) 144115188075855872) 0) 8589936642) 0) 2251799822073856) 0) 144115188075856000)), (92, (word64 (word64 (word64 (word64 (word64 (word64 (word64 8 0) 1099511627776) 17179873280) 1125899906842624) 1125899911037952) 0) 4611686018427388928)), (96, (word64 (word64 (word64 (word64 4294967296 0) 0) 0) 0)), (97, (word64 (word64 (word64 (word64 (word64 528384 4611686019501129728) 0) 144115188075855872) 32) 0)), (98, (word64 (word64 (word64 (word64 2148532224 68157440) 0) 0) 0)), (99, (word64 (word64 (word64 (word64 (word64 (word64 (word64 9223372036854775808 1049088) 0) 2256197860720644) 512) 0) 0) 8589936640)), (100, (word64 (word64 (word64 (word64 (word64 536879104 9223372036856872960) 68719476736) 0) 549755813888) 0)), (102, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 68719476736 288230376151711744) 1024) 0) 4512395720392704) 2251799813686272) 512) 0) 4503599627370752)), (104, (word64 (word64 (word64 (word64 (word64 16384 2199023255552) 2097152) 0) 0) 0)), (105, (word64 (word64 (word64 (word64 (word64 (word64 (word64 4611686018427387904 2097152) 9223372036854775808) 9024791440793608) 0) 0) 8) 536870912)), (106, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 512 0) 2305843009213693952) 4194304) 0) 18014398509482000) 8796093022208) 562949953421312) 0) 8796126576640)), (108, (word64 (word64 (word64 (word64 (word64 (word64 1 0) 36063981391052800) 13510798882111488) 0) 0) 576460752303423488)), (110, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 427847533723648 72057594037927936) 268435456) 0) 32776) 4194304) 144115325519003648) 8589934592) 9007199254741248) 4398046511104)), (112, (word64 (word64 (word64 (word64 (word64 1 0) 274886295552) 0) 0) 0)), (113, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 35184372088832 0) 0) 0) 70368744177696) 17592186046464) 2097152) 0) 34359738368)), (114, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 1024 137438953472) 0) 0) 0) 0) 2323857407723180032) 281474993487872) 0) 36028797018963970)), (115, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 79510615818240 4611686018427387904) 1125899906842624) 0) 18) 16384) 288230925924302848) 1152921504606846976) 70437463654400) 8192)), (116, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 17867063951360 0) 0) 0) 140737488355328) 36063981391061120) 1048576) 0) 137438953504)), (120, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 8796093022208 0) 0) 0) 128) 72127962782105600) 140737488355328) 2097152) 0)), (121, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 2852717413269504 0) 563499709235200) 0) 65568) 64) 576460752336977920) 1) 4672924418048) 9223372036854775808)), (124, (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 (word64 4521214899404800 0) 275012124672) 0) 131072) 0) 1152922638612430848) 0) 9227875636482148353) 0))]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def leftPlan_ok : projectionPlanOK (pairsG.map Prod.fst) leftPlan = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rightPlan_ok : projectionPlanOK (pairsG.map Prod.snd) rightPlan = true := by decide +kernel

def K := CodeTree.node
def Z := CodeTree.empty
noncomputable def t0 : CodeTree := (K 1140662 (K 264184 (K 116727 (K 51191 (K 18424 (K 10231 (K 2039 Z Z) (K 18423 Z Z)) (K 42999 (K 34807 Z Z) Z)) (K 83959 (K 59383 (K 51192 Z Z) (K 67575 Z Z)) (K 108535 (K 92151 Z Z) Z))) (K 190455 (K 174071 (K 141303 (K 133111 Z Z) (K 165879 Z Z)) (K 182263 (K 174072 Z Z) Z)) (K 239607 (K 223223 (K 206839 Z Z) (K 231415 Z Z)) (K 264183 (K 255991 Z Z) Z)))) (K 739190 (K 477175 (K 329719 (K 271862 (K 264185 Z Z) (K 296951 Z Z)) (K 403447 (K 337911 Z Z) Z)) (K 567287 (K 493559 (K 477176 Z Z) (K 542711 Z Z)) (K 714743 (K 583671 Z Z) Z))) (K 886776 (K 755703 (K 747383 (K 747382 Z Z) (K 747511 Z Z)) (K 886775 (K 829431 Z Z) Z)) (K 960503 (K 919543 (K 894967 Z Z) Z) (K 1034231 (K 985079 Z Z) Z))))) (K 2975736 (K 2090999 (K 1230839 (K 1165304 (K 1157111 (K 1148919 Z Z) (K 1165303 Z Z)) (K 1206263 (K 1173495 Z Z) Z)) (K 1583095 (K 1435639 (K 1386487 Z Z) (K 1550327 Z Z)) (K 1935351 (K 1796087 Z Z) Z))) (K 2754551 (K 2607095 (K 2279415 (K 2140151 Z Z) (K 2451447 Z Z)) (K 2721783 (K 2656247 Z Z) Z)) (K 2910199 (K 2877302 (K 2811895 Z Z) Z) (K 2975735 (K 2934775 Z Z) Z)))) (K 3352567 (K 3205111 (K 3065847 (K 3008503 (K 3000311 Z Z) (K 3057655 Z Z)) (K 3147767 (K 3131383 Z Z) Z)) (K 3344375 (K 3319286 (K 3221495 Z Z) (K 3327413 Z Z)) (K 3344377 (K 3344376 Z Z) Z))) (K 3426296 (K 3409911 (K 3377143 (K 3360759 Z Z) (K 3385335 Z Z)) (K 3426295 (K 3418103 Z Z) Z)) (K 3459064 (K 3459063 (K 3434487 Z Z) Z) (K 3483574 (K 3467190 Z Z) Z))))))
noncomputable def t1 : CodeTree := (K 5105655 (K 4139000 (K 3852279 (K 3663863 (K 3549175 (K 3491831 (K 3491767 Z Z) (K 3516407 Z Z)) (K 3622903 (K 3581943 Z Z) Z)) (K 3778551 (K 3737591 (K 3696631 Z Z) (K 3745783 Z Z)) (K 3844087 (K 3803127 Z Z) Z))) (K 4007798 (K 3901431 (K 3868664 (K 3868663 Z Z) (K 3893239 Z Z)) (K 3991543 (K 3983351 Z Z) Z)) (K 4114423 (K 4040695 (K 4015925 Z Z) (K 4065271 Z Z)) (K 4138999 (K 4122615 Z Z) Z)))) (K 4605943 (K 4507639 (K 4220919 (K 4171767 (K 4163575 Z Z) (K 4196214 Z Z)) (K 4351991 (K 4261879 Z Z) Z)) (K 4532086 (K 4524023 (K 4515831 Z Z) (K 4524024 Z Z)) (K 4548599 (K 4540407 Z Z) Z))) (K 4990967 (K 4949878 (K 4900855 (K 4876150 Z Z) (K 4909047 Z Z)) (K 4982775 (K 4958070 Z Z) Z)) (K 5056374 (K 5023606 (K 5007222 Z Z) Z) (K 5097463 (K 5064566 Z Z) Z))))) (K 5777399 (K 5195767 (K 5154808 (K 5154679 (K 5138424 (K 5138423 Z Z) (K 5154678 Z Z)) (K 5154807 (K 5154680 Z Z) Z)) (K 5187575 (K 5171062 (K 5162870 Z Z) (K 5179254 Z Z)) (K 5195639 (K 5195638 Z Z) Z))) (K 5515255 (K 5294071 (K 5236727 (K 5212022 Z Z) (K 5244919 Z Z)) (K 5343223 (K 5302263 Z Z) Z)) (K 5687287 (K 5646327 (K 5548023 Z Z) Z) (K 5761016 (K 5761015 Z Z) Z)))) (K 6055927 (K 5916663 (K 5859320 (K 5810167 (K 5793783 Z Z) (K 5859319 Z Z)) (K 5892087 (K 5875703 Z Z) Z)) (K 5998584 (K 5965815 (K 5957623 Z Z) (K 5998583 Z Z)) (K 6031351 (K 6014967 Z Z) Z))) (K 6227959 (K 6178807 (K 6088695 (K 6079990 Z Z) (K 6170615 Z Z)) (K 6203383 (K 6195191 Z Z) Z)) (K 6375415 (K 6359031 (K 6236151 Z Z) Z) (K 6383608 (K 6383607 Z Z) Z))))))
noncomputable def t2 : CodeTree := (K 7399416 (K 7177718 (K 6907895 (K 6850551 (K 6785015 (K 6514679 (K 6432759 Z Z) (K 6776310 Z Z)) (K 6841846 (K 6793207 Z Z) Z)) (K 6875128 (K 6866935 (K 6850552 Z Z) (K 6875127 Z Z)) (K 6899703 (K 6883319 Z Z) Z))) (K 7063543 (K 7014391 (K 6932471 (K 6923766 Z Z) (K 6940663 Z Z)) (K 7055351 (K 7047159 Z Z) Z)) (K 7145463 (K 7128566 (K 7071735 Z Z) (K 7137271 Z Z)) (K 7170039 (K 7161334 Z Z) Z)))) (K 7284727 (K 7235576 (K 7202807 (K 7178231 (K 7177719 Z Z) (K 7185910 Z Z)) (K 7235575 (K 7210999 Z Z) Z)) (K 7251959 (K 7235578 (K 7235577 Z Z) (K 7243767 Z Z)) (K 7276535 (K 7268343 Z Z) Z))) (K 7358455 (K 7325687 (K 7301111 (K 7292919 Z Z) (K 7317495 Z Z)) (K 7350263 (K 7342071 Z Z) Z)) (K 7383031 (K 7374839 (K 7366647 Z Z) Z) (K 7399415 (K 7391223 Z Z) Z))))) (K 7653367 (K 7538679 (K 7473143 (K 7440375 (K 7415799 (K 7407607 Z Z) (K 7423991 Z Z)) (K 7464951 (K 7448567 Z Z) Z)) (K 7522295 (K 7497719 (K 7489527 Z Z) (K 7514103 Z Z)) (K 7530488 (K 7530487 Z Z) Z))) (K 7612407 (K 7579639 (K 7555064 (K 7555063 Z Z) (K 7563255 Z Z)) (K 7604215 (K 7587831 Z Z) Z)) (K 7628791 (K 7620600 (K 7620599 Z Z) Z) (K 7645176 (K 7645175 Z Z) Z)))) (K 7792631 (K 7718903 (K 7702519 (K 7677943 (K 7669751 Z Z) (K 7694327 Z Z)) (K 7710712 (K 7710711 Z Z) Z)) (K 7759863 (K 7735288 (K 7735287 Z Z) (K 7743479 Z Z)) (K 7784439 (K 7768055 Z Z) Z))) (K 7849975 (K 7825399 (K 7817207 (K 7809015 Z Z) (K 7817208 Z Z)) (K 7841783 (K 7833591 Z Z) Z)) (K 7866359 (K 7858167 (K 7849976 Z Z) Z) (K 7882743 (K 7874551 Z Z) Z))))))
noncomputable def t3 : CodeTree := (K 3053955446 (K 1073892344 (K 8022007 (K 7940087 (K 7907319 (K 7890937 (K 7890936 Z Z) (K 7899127 Z Z)) (K 7931895 (K 7915511 Z Z) Z)) (K 7981048 (K 7964663 (K 7956471 Z Z) (K 7981047 Z Z)) (K 8005623 (K 7989239 Z Z) Z))) (K 8087543 (K 8079351 (K 8054775 (K 8038391 Z Z) (K 8062967 Z Z)) (K 8079353 (K 8079352 Z Z) Z)) (K 8144887 (K 8112119 (K 8095735 Z Z) (K 8128503 Z Z)) (K 8153080 (K 8153079 Z Z) Z)))) (K 2047085560 (K 1678125559 (K 1073957880 (K 1073916920 (K 1073900536 Z Z) (K 1073941496 Z Z)) (K 1677986295 (K 1073990648 Z Z) Z)) (K 2046994935 (K 2046839287 (K 1946569207 Z Z) (K 2046872055 Z Z)) (K 2047085048 (K 2047085047 Z Z) Z))) (K 2852178679 (K 2047298552 (K 2047298039 (K 2047224311 Z Z) (K 2047298040 Z Z)) (K 2852145911 (K 2047314423 Z Z) Z)) (K 2852391672 (K 2852391671 (K 2852301559 Z Z) Z) (K 2852604663 (K 2852391928 Z Z) Z))))) (K 4765428471 (K 3691875320 (K 3691252599 (K 3691006839 (K 3624380919 (K 3054152310 Z Z) (K 3624577783 Z Z)) (K 3691162487 (K 3691039607 Z Z) Z)) (K 3691817847 (K 3691252728 (K 3691252600 Z Z) (K 3691465591 Z Z)) (K 3691875192 (K 3691875191 Z Z) Z))) (K 4630776824 (K 4630686647 (K 4630530999 (K 3691883383 Z Z) (K 4630563767 Z Z)) (K 4630776760 (K 4630776759 Z Z) Z)) (K 4631399351 (K 4631259958 (K 4630989751 Z Z) Z) (K 4765231607 (K 4764904375 Z Z) Z)))) (K 5604477911 (K 5603642327 (K 4832102903 (K 4765813623 (K 4765633399 Z Z) (K 4765862839 Z Z)) (K 5603609559 (K 4833012215 Z Z) Z)) (K 5603855352 (K 5603855319 (K 5603765207 Z Z) (K 5603855320 Z Z)) (K 5604338518 (K 5604068311 Z Z) Z))) (K 6274943992 (K 6274853863 (K 6274698215 (K 5604756439 Z Z) (K 6274730983 Z Z)) (K 6274943976 (K 6274943975 Z Z) Z)) (K 6275566567 (K 6275427174 (K 6275156967 Z Z) Z) (K 6845369336 (K 6275845095 Z Z) Z))))))
noncomputable def t4 : CodeTree := (K 13086493175 (K 11173890999 (K 9261288440 (K 7885556215 (K 7617121272 (K 7315131384 (K 7180913639 Z Z) (K 7482903527 Z Z)) (K 7852002296 (K 7851756023 Z Z) Z)) (K 8758610807 (K 8523090936 (K 8221101048 Z Z) (K 8556882423 Z Z)) (K 9261075319 (K 9093516280 Z Z) Z))) (K 9999485944 (K 9529723863 (K 9497725765 (K 9294842743 Z Z) (K 9529510742 Z Z)) (K 9731050455 (K 9663941624 Z Z) Z)) (K 10637020152 (K 10303220728 (K 10301475832 Z Z) (K 10605276102 Z Z)) (K 10872540023 (K 10670811639 Z Z) Z)))) (K 12183104375 (K 12180761079 (K 11979197415 (K 11643652983 (K 11176348599 Z Z) (K 11811425015 Z Z)) (K 12079860215 (K 11981843431 Z Z) Z)) (K 12181629911 (K 12181162871 (K 12180957943 Z Z) (K 12181392311 Z Z)) (K 12182989751 (K 12181793767 Z Z) Z))) (K 12851612599 (K 12351007736 (K 12183210487 (K 12183145207 Z Z) (K 12348296184 Z Z)) (K 12750949368 (K 12482513912 Z Z) Z)) (K 13086280183 (K 13086247415 (K 12854479799 Z Z) Z) (K 13086403063 (K 13086312951 Z Z) Z))))) (K 13691341752 (K 13690620407 (K 13087394295 (K 13086976374 (K 13086493688 (K 13086493176 Z Z) (K 13086706167 Z Z)) (K 13087386038 (K 13087115767 Z Z) Z)) (K 13190089207 (K 13089204727 (K 13087402487 Z Z) (K 13153602039 Z Z)) (K 13690473464 (K 13690383287 Z Z) Z))) (K 13690956663 (K 13690907383 (K 13690710520 (K 13690710519 Z Z) (K 13690711032 Z Z)) (K 13690907640 (K 13690907384 Z Z) Z)) (K 13691112440 (K 13691112312 (K 13691112311 Z Z) Z) (K 13691341751 (K 13691292535 Z Z) Z)))) (K 13691997176 (K 13691743207 (K 13691579351 (K 13691374584 (K 13691341816 Z Z) (K 13691390455 Z Z)) (K 13691579384 (K 13691579352 Z Z) Z)) (K 13691923448 (K 13691743224 (K 13691743208 Z Z) (K 13691882488 Z Z)) (K 13691964391 (K 13691931640 Z Z) Z))) (K 13692472312 (K 13692218360 (K 13692070904 (K 13692038119 Z Z) (K 13692128248 Z Z)) (K 13692431352 (K 13692423160 Z Z) Z)) (K 13692586967 (K 13692570616 (K 13692537815 Z Z) Z) (K 13692726264 (K 13692652536 Z Z) Z))))))
noncomputable def t5 : CodeTree := (K 14296451894 (K 14028016503 (K 13693406200 (K 13693258744 (K 13693159927 (K 13693094647 (K 13693053815 Z Z) (K 13693135847 Z Z)) (K 13693250552 (K 13693225976 Z Z) Z)) (K 13693398008 (K 13693324280 (K 13693316088 Z Z) (K 13693348791 Z Z)) (K 13693405688 (K 13693405687 Z Z) Z))) (K 14026254839 (K 13693512631 (K 13693479350 (K 13693438903 Z Z) (K 13693488055 Z Z)) (K 13961841078 (K 13726960054 Z Z) Z)) (K 14026934710 (K 14026656631 (K 14026451703 Z Z) (K 14026886071 Z Z)) (K 14027287527 (K 14027123671 Z Z) Z)))) (K 14161726374 (K 14160472567 (K 14028950007 (K 14028949942 (K 14028082006 Z Z) (K 14028949943 Z Z)) (K 14160382390 (K 14028950455 Z Z) Z)) (K 14161341399 (K 14160874359 (K 14160669431 Z Z) (K 14161103799 Z Z)) (K 14161693623 (K 14161505255 Z Z) Z))) (K 14294887094 (K 14163167735 (K 14163020727 (K 14161889783 Z Z) (K 14163086263 Z Z)) (K 14294690230 (K 14163274166 Z Z) Z)) (K 14295722918 (K 14295559062 (K 14295092022 Z Z) Z) (K 14296263590 (K 14296107446 Z Z) Z))))) (K 16076032822 (K 15838391031 (K 14664190839 (K 14361562104 (K 14296779670 (K 14296509205 Z Z) (K 14297385398 Z Z)) (K 14529768183 (K 14395353591 Z Z) Z)) (K 15670184439 (K 14832430039 (K 14700186487 Z Z) (K 15000366055 Z Z)) (K 15838194167 (K 15673264631 Z Z) Z))) (K 15874591736 (K 15839226855 (K 15838825399 (K 15838595959 Z Z) (K 15839062999 Z Z)) (K 15841520119 (K 15840889335 Z Z) Z)) (K 16009333752 (K 16008809464 (K 16005729272 Z Z) Z) (K 16075918199 (K 16072838007 Z Z) Z)))) (K 16945490423 (K 16479210423 (K 16475278134 (K 16411314485 (K 16243771701 Z Z) (K 16412076341 Z Z)) (K 16478571447 (K 16475491255 Z Z) Z)) (K 16512240310 (K 16509045495 (K 16479234870 Z Z) (K 16512125687 Z Z)) (K 16747006455 (K 16743926263 Z Z) Z))) (K 16948185591 (K 16946359255 (K 16945892215 (K 16945687287 Z Z) (K 16946121655 Z Z)) (K 16946744295 (K 16946523111 Z Z) Z)) (K 16949078519 (K 16949021431 (K 16948915063 Z Z) Z) (K 17113025528 (K 16981887992 Z Z) Z))))))
noncomputable def t6 : CodeTree := (K 21043571447 (K 19498470392 (K 18522311672 (K 17582787447 (K 17418095608 (K 17116900344 (K 17116220343 Z Z) (K 17415015416 Z Z)) (K 17552313207 (K 17549233015 Z Z) Z)) (K 18119658488 (K 17784114168 (K 17585867639 Z Z) (K 17787194360 Z Z)) (K 18522098551 (K 18122738680 Z Z) Z))) (K 18525243895 (K 18523179959 (K 18522745591 (K 18522548727 Z Z) (K 18522950519 Z Z)) (K 18523581415 (K 18523417559 Z Z) Z)) (K 18623212023 (K 18556103030 (K 18556012918 Z Z) (K 18589657591 Z Z)) (K 19495390200 (K 19129371511 Z Z) Z)))) (K 20974865271 (K 20233587447 (K 19967617846 (K 19931597816 (K 19565579127 Z Z) (K 19934678008 Z Z)) (K 20202089045 (K 20201589349 Z Z) Z)) (K 20837566967 (K 20639320951 (K 20236667639 Z Z) (K 20706224950 Z Z)) (K 20840729014 (K 20840647159 Z Z) Z))) (K 21039762359 (K 21039131127 (K 21008419703 (K 21005339511 Z Z) (K 21008567094 Z Z)) (K 21039532919 (K 21039327991 Z Z) Z)) (K 21040458727 (K 21040163815 (K 21039999959 Z Z) Z) (K 21041826295 (K 21040958423 Z Z) Z))))) (K 21107272679 (K 21106871094 (K 21106240375 (K 21106239862 (K 21106002807 (K 21043718647 Z Z) (K 21106149750 Z Z)) (K 21106239991 (K 21106239863 Z Z) Z)) (K 21106436983 (K 21106436727 (K 21106436726 Z Z) (K 21106436855 Z Z)) (K 21106641783 (K 21106486135 Z Z) Z))) (K 21107108695 (K 21106903927 (K 21106871159 (K 21106871095 Z Z) (K 21106871223 Z Z)) (K 21107108694 (K 21106919798 Z Z) Z)) (K 21107272550 (K 21107108823 (K 21107108727 Z Z) Z) (K 21107272567 (K 21107272551 Z Z) Z)))) (K 21108001655 (K 21107567462 (K 21107493734 (K 21107452791 (K 21107411831 Z Z) (K 21107460983 Z Z)) (K 21107551095 (K 21107526519 Z Z) Z)) (K 21107747703 (K 21107657591 (K 21107600247 Z Z) (K 21107714918 Z Z)) (K 21107960695 (K 21107952503 Z Z) Z))) (K 21108222806 (K 21108116310 (K 21108067158 (K 21108050807 Z Z) (K 21108099959 Z Z)) (K 21108181879 (K 21108157270 Z Z) Z)) (K 21108623990 (K 21108468534 (K 21108255607 Z Z) Z) (K 21108689270 (K 21108665190 Z Z) Z))))))
noncomputable def t7 : CodeTree := (K 21307329528 (K 21110082423 (K 21109082999 (K 21108935030 (K 21108853623 (K 21108788087 (K 21108779895 Z Z) (K 21108845431 Z Z)) (K 21108927351 (K 21108878134 Z Z) Z)) (K 21108968246 (K 21108935159 (K 21108935031 Z Z) (K 21108935543 Z Z)) (K 21109041974 (K 21109033269 Z Z) Z))) (K 21109648247 (K 21109230390 (K 21109083128 (K 21109083000 Z Z) (K 21109164919 Z Z)) (K 21109615479 (K 21109565814 Z Z) Z)) (K 21109885815 (K 21109770870 (K 21109762870 Z Z) (K 21109827958 Z Z)) (K 21109992311 (K 21109918583 Z Z) Z)))) (K 21275233078 (K 21110827382 (K 21110664055 (K 21110500215 (K 21110164343 Z Z) (K 21110606711 Z Z)) (K 21110819703 (K 21110680182 Z Z) Z)) (K 21274643254 (K 21274012022 (K 21110877047 Z Z) (K 21274208886 Z Z)) (K 21275044710 (K 21274880854 Z Z) Z))) (K 21276969847 (K 21275831126 (K 21275331430 (K 21275265829 Z Z) (K 21275429238 Z Z)) (K 21276813621 (K 21276707190 Z Z) Z)) (K 21278444150 (K 21277690678 (K 21277002550 Z Z) Z) (K 21307116407 (K 21278599542 Z Z) Z))))) (K 23191267958 (K 22179744760 (K 21513546615 (K 21312203768 (K 21310491511 (K 21310409720 Z Z) (K 21310491575 Z Z)) (K 21341989718 (K 21312220023 Z Z) Z)) (K 21847280632 (K 21748427639 (K 21580655222 Z Z) (K 21844200440 Z Z)) (K 22117526134 (K 21849090935 Z Z) Z))) (K 22518516406 (K 22184635255 (K 22181997560 (K 22181489656 Z Z) (K 22182824952 Z Z)) (K 22517615318 (K 22517099238 Z Z) Z)) (K 22717254519 (K 22582634999 (K 22548843512 Z Z) Z) (K 23189457655 (K 23186377463 Z Z) Z)))) (K 23589669751 (K 23525001975 (K 23426148726 (K 23421258231 (K 23191759607 Z Z) (K 23424338423 Z Z)) (K 23521921783 (K 23521675510 Z Z) Z)) (K 23526852725 (K 23525148853 (K 23525116150 Z Z) (K 23526812278 Z Z)) (K 23589464823 (K 23589267959 Z Z) Z))) (K 23593053047 (K 23591144407 (K 23590136791 (K 23589899191 Z Z) (K 23590300647 Z Z)) (K 23591963127 (K 23591906231 Z Z) Z)) (K 23759883256 (K 23756803064 (K 23594486263 Z Z) Z) (K 23762299896 (K 23761693559 Z Z) Z))))))
noncomputable def t8 : CodeTree := (K 27249544184 (K 24735615992 (K 24365672822 (K 23995714423 (K 23992789975 (K 23992322935 (K 23992118007 Z Z) (K 23992552375 Z Z)) (K 23994616311 (K 23992953831 Z Z) Z)) (K 24165051384 (K 24162536440 (K 24159456248 Z Z) (K 24164346743 Z Z)) (K 24363862519 (K 24360782327 Z Z) Z))) (K 24565041655 (K 24562977719 (K 24562543351 (K 24562346487 Z Z) (K 24562748279 Z Z)) (K 24563379175 (K 24563215319 Z Z) Z)) (K 24729881592 (K 24665852920 (K 24567794167 Z Z) (K 24667663223 Z Z)) (K 24734772087 (K 24732961784 Z Z) Z)))) (K 26139601655 (K 25640741751 (K 25573632887 (K 25202723832 (K 25199643640 Z Z) (K 25204534135 Z Z)) (K 25638931448 (K 25635851256 Z Z) Z)) (K 26138921463 (K 25773148663 (K 25770068471 Z Z) (K 25774958966 Z Z)) (K 26139404791 (K 26139167736 Z Z) Z))) (K 26341133175 (K 26140437479 (K 26140036023 (K 26139806583 Z Z) (K 26140273623 Z Z)) (K 26307578743 (K 26142099959 Z Z) Z)) (K 26645678518 (K 26645563895 (K 26642483703 Z Z) Z) (K 27246463992 (K 26647374198 Z Z) Z))))) (K 28053040103 (K 27716226040 (K 27486234998 (K 27447790071 (K 27316652535 (K 27251354487 Z Z) (K 27318462838 Z Z)) (K 27452680566 (K 27450870263 Z Z) Z)) (K 27654007158 (K 27650861559 (K 27649116663 Z Z) (K 27652196855 Z Z)) (K 27715979767 (K 27654269431 Z Z) Z))) (K 27955997046 (K 27721116535 (K 27719420407 (K 27719306232 Z Z) (K 27719453110 Z Z)) (K 27954186743 (K 27721156982 Z Z) Z)) (K 28052409207 (K 28052204279 (K 28052007415 Z Z) Z) (K 28052876247 (K 28052638647 Z Z) Z)))) (K 28219542520 (K 28153703399 (K 28153072503 (K 28152670711 (K 28054702583 Z Z) (K 28152867575 Z Z)) (K 28153539543 (K 28153301943 Z Z) Z)) (K 28157324151 (K 28155365879 (K 28154087927 Z Z) (K 28155513848 Z Z)) (K 28158937591 (K 28157913334 Z Z) Z))) (K 28524751286 (K 28226128888 (K 28222737335 (K 28222622712 Z Z) (K 28224433015 Z Z)) (K 28524612087 (K 28521531895 Z Z) Z)) (K 28692384760 (K 28689304568 (K 28526422390 Z Z) Z) (K 28694195063 (K 28692532151 Z Z) Z))))))
noncomputable def t9 : CodeTree := (K 29629000696 (K 29628664824 (K 29165677047 (K 29158820343 (K 29094210039 (K 29091957239 (K 28962630519 Z Z) (K 29093702135 Z Z)) (K 29096847734 (K 29095037431 Z Z) Z)) (K 29162293686 (K 29162146808 (K 29159066616 Z Z) (K 29162260983 Z Z)) (K 29163997558 (K 29163957111 Z Z) Z))) (K 29397977462 (K 29394815414 (K 29394381046 (K 29198018806 Z Z) (K 29394585974 Z Z)) (K 29395216870 (K 29395053014 Z Z) Z)) (K 29628591096 (K 29399583223 (K 29399542263 Z Z) (K 29628582904 Z Z)) (K 29628640248 (K 29628615672 Z Z) Z)))) (K 29628886008 (K 29628812280 (K 29628738552 (K 29628713976 (K 29628689400 Z Z) (K 29628722168 Z Z)) (K 29628779512 (K 29628763128 Z Z) Z)) (K 29628852727 (K 29628828665 (K 29628828664 Z Z) (K 29628845048 Z Z)) (K 29628877303 (K 29628869624 Z Z) Z))) (K 29628959223 (K 29628935160 (K 29628918263 (K 29628910584 Z Z) (K 29628926455 Z Z)) (K 29628951544 (K 29628943352 Z Z) Z)) (K 29628976120 (K 29628975608 (K 29628975607 Z Z) Z) (K 29628991991 (K 29628983799 Z Z) Z))))) (K 29629221880 (K 29629090808 (K 29629065719 (K 29629032951 (K 29629017080 (K 29629008375 Z Z) (K 29629024759 Z Z)) (K 29629049335 (K 29629041656 Z Z) Z)) (K 29629066233 (K 29629065721 (K 29629065720 Z Z) (K 29629066232 Z Z)) (K 29629082616 (K 29629073911 Z Z) Z))) (K 29629172471 (K 29629139960 (K 29629114871 (K 29629099000 Z Z) (K 29629123576 Z Z)) (K 29629164023 (K 29629156087 Z Z) Z)) (K 29629197047 (K 29629189112 (K 29629180920 Z Z) Z) (K 29629213431 (K 29629205496 Z Z) Z)))) (K 29629328247 (K 29629262585 (K 29629254648 (K 29629238264 (K 29629229815 Z Z) (K 29629245943 Z Z)) (K 29629262584 (K 29629262583 Z Z) Z)) (K 29629287416 (K 29629262841 (K 29629262840 Z Z) (K 29629271032 Z Z)) (K 29629311863 (K 29629295608 Z Z) Z))) (K 29629385591 (K 29629361144 (K 29629344503 (K 29629336055 Z Z) (K 29629352952 Z Z)) (K 29629377528 (K 29629369336 Z Z) Z)) (K 29629418488 (K 29629410167 (K 29629402104 Z Z) Z) (K 29629434743 (K 29629426551 Z Z) Z))))))
noncomputable def t10 : CodeTree := (K 29629901783 (K 29629680632 (K 29629557239 (K 29629475832 (K 29629467513 (K 29629467511 (K 29629451256 Z Z) (K 29629467512 Z Z)) (K 29629467641 (K 29629467640 Z Z) Z)) (K 29629516279 (K 29629500279 (K 29629492216 Z Z) (K 29629508471 Z Z)) (K 29629541368 (K 29629533176 Z Z) Z))) (K 29629623288 (K 29629590520 (K 29629574071 (K 29629565687 Z Z) (K 29629582199 Z Z)) (K 29629615096 (K 29629606391 Z Z) Z)) (K 29629655927 (K 29629639672 (K 29629631415 Z Z) (K 29629647735 Z Z)) (K 29629672375 (K 29629664248 Z Z) Z)))) (K 29629787128 (K 29629729784 (K 29629696953 (K 29629696951 (K 29629688824 Z Z) (K 29629696952 Z Z)) (K 29629697017 (K 29629697016 Z Z) Z)) (K 29629754295 (K 29629745656 (K 29629745655 Z Z) (K 29629746168 Z Z)) (K 29629778936 (K 29629762552 Z Z) Z))) (K 29629852647 (K 29629827959 (K 29629811687 (K 29629802999 Z Z) (K 29629819639 Z Z)) (K 29629844472 (K 29629836215 Z Z) Z)) (K 29629877240 (K 29629868983 (K 29629860856 Z Z) Z) (K 29629893624 (K 29629885399 Z Z) Z))))) (K 29630098408 (K 29629991415 (K 29629934584 (K 29629934551 (K 29629917687 (K 29629910008 Z Z) (K 29629926392 Z Z)) (K 29629934553 (K 29629934552 Z Z) Z)) (K 29629967319 (K 29629942776 (K 29629934585 Z Z) (K 29629959160 Z Z)) (K 29629983703 (K 29629975544 Z Z) Z))) (K 29630057447 (K 29630032888 (K 29630016504 (K 29630008312 Z Z) (K 29630024696 Z Z)) (K 29630049272 (K 29630041063 Z Z) Z)) (K 29630082040 (K 29630073591 (K 29630065656 Z Z) Z) (K 29630098407 (K 29630090232 Z Z) Z)))) (K 29630204920 (K 29630139367 (K 29630106616 (K 29630098424 (K 29630098409 Z Z) (K 29630098425 Z Z)) (K 29630131192 (K 29630123000 Z Z) Z)) (K 29630180087 (K 29630163943 (K 29630155768 Z Z) (K 29630172152 Z Z)) (K 29630196728 (K 29630188536 Z Z) Z))) (K 29630254072 (K 29630237688 (K 29630221304 (K 29630213112 Z Z) (K 29630229496 Z Z)) (K 29630245623 (K 29630237689 Z Z) Z)) (K 29630278648 (K 29630270456 (K 29630262264 Z Z) Z) (K 29630286841 (K 29630286840 Z Z) Z))))))
noncomputable def t11 : CodeTree := (K 29630737400 (K 29630491127 (K 29630393336 (K 29630335992 (K 29630319592 (K 29630311399 (K 29630303159 Z Z) (K 29630319591 Z Z)) (K 29630327800 (K 29630319608 Z Z) Z)) (K 29630368760 (K 29630352376 (K 29630344184 Z Z) (K 29630352377 Z Z)) (K 29630393320 (K 29630393319 Z Z) Z))) (K 29630442488 (K 29630426104 (K 29630409720 (K 29630401511 Z Z) (K 29630417912 Z Z)) (K 29630434296 (K 29630426105 Z Z) Z)) (K 29630475256 (K 29630458872 (K 29630450663 Z Z) (K 29630467047 Z Z)) (K 29630483449 (K 29630483448 Z Z) Z)))) (K 29630614503 (K 29630565351 (K 29630532600 (K 29630516216 (K 29630508024 Z Z) (K 29630524391 Z Z)) (K 29630557176 (K 29630548967 Z Z) Z)) (K 29630589944 (K 29630573561 (K 29630573560 Z Z) (K 29630581752 Z Z)) (K 29630606328 (K 29630598119 Z Z) Z))) (K 29630680056 (K 29630647288 (K 29630630904 (K 29630622712 Z Z) (K 29630639079 Z Z)) (K 29630671607 (K 29630663672 Z Z) Z)) (K 29630712824 (K 29630695927 (K 29630688231 Z Z) Z) (K 29630729191 (K 29630720999 Z Z) Z))))) (K 29630942167 (K 29630835575 (K 29630786553 (K 29630770168 (K 29630753784 (K 29630745592 Z Z) (K 29630761976 Z Z)) (K 29630786552 (K 29630778360 Z Z) Z)) (K 29630819320 (K 29630802936 (K 29630794744 Z Z) (K 29630811128 Z Z)) (K 29630827513 (K 29630827512 Z Z) Z))) (K 29630901207 (K 29630893015 (K 29630859767 (K 29630851959 Z Z) (K 29630868472 Z Z)) (K 29630893048 (K 29630893016 Z Z) Z)) (K 29630925816 (K 29630917624 (K 29630909432 Z Z) Z) (K 29630933751 (K 29630925817 Z Z) Z)))) (K 29631056855 (K 29630991319 (K 29630958551 (K 29630942200 (K 29630942168 Z Z) (K 29630950392 Z Z)) (K 29630974935 (K 29630966776 Z Z) Z)) (K 29631024120 (K 29631007736 (K 29630999544 Z Z) (K 29631007737 Z Z)) (K 29631040504 (K 29631032312 Z Z) Z))) (K 29631106040 (K 29631081465 (K 29631073239 (K 29631065080 Z Z) (K 29631081464 Z Z)) (K 29631097848 (K 29631089656 Z Z) Z)) (K 29631130583 (K 29631122424 (K 29631114199 Z Z) Z) (K 29631147000 (K 29631138775 Z Z) Z))))))
noncomputable def t12 : CodeTree := (K 29631597560 (K 29631409015 (K 29631294391 (K 29631228920 (K 29631196119 (K 29631179255 (K 29631163384 Z Z) (K 29631187960 Z Z)) (K 29631212503 (K 29631204344 Z Z) Z)) (K 29631261688 (K 29631245304 (K 29631237047 Z Z) (K 29631253479 Z Z)) (K 29631277559 (K 29631269815 Z Z) Z))) (K 29631343351 (K 29631310327 (K 29631294456 (K 29631294392 Z Z) (K 29631302631 Z Z)) (K 29631335287 (K 29631327224 Z Z) Z)) (K 29631384568 (K 29631359479 (K 29631351767 Z Z) (K 29631368151 Z Z)) (K 29631400823 (K 29631392631 Z Z) Z)))) (K 29631491064 (K 29631449848 (K 29631425528 (K 29631409144 (K 29631409016 Z Z) (K 29631417319 Z Z)) (K 29631449847 (K 29631433720 Z Z) Z)) (K 29631482855 (K 29631457783 (K 29631450104 Z Z) (K 29631466471 Z Z)) (K 29631491048 (K 29631491047 Z Z) Z))) (K 29631540216 (K 29631515640 (K 29631515127 (K 29631507448 Z Z) (K 29631515128 Z Z)) (K 29631532024 (K 29631523832 Z Z) Z)) (K 29631581176 (K 29631556600 (K 29631548408 Z Z) Z) (K 29631589368 (K 29631581177 Z Z) Z))))) (K 29631801847 (K 29631704056 (K 29631663096 (K 29631638520 (K 29631613944 (K 29631605752 Z Z) (K 29631613945 Z Z)) (K 29631654839 (K 29631646712 Z Z) Z)) (K 29631687159 (K 29631679480 (K 29631671288 Z Z) (K 29631679481 Z Z)) (K 29631703992 (K 29631703991 Z Z) Z))) (K 29631760888 (K 29631744951 (K 29631728567 (K 29631720440 Z Z) (K 29631736824 Z Z)) (K 29631760887 (K 29631753208 Z Z) Z)) (K 29631761401 (K 29631761400 (K 29631760889 Z Z) Z) (K 29631794168 (K 29631777271 Z Z) Z)))) (K 29631966135 (K 29631867896 (K 29631834615 (K 29631818744 (K 29631810039 Z Z) (K 29631826871 Z Z)) (K 29631850999 (K 29631843320 Z Z) Z)) (K 29631908857 (K 29631900599 (K 29631876023 Z Z) (K 29631908856 Z Z)) (K 29631958008 (K 29631933432 Z Z) Z))) (K 29632064439 (K 29632023544 (K 29632007160 (K 29631990776 Z Z) (K 29632015287 Z Z)) (K 29632056247 (K 29632039863 Z Z) Z)) (K 29632097207 (K 29632089080 (K 29632072696 Z Z) Z) (K 29632121848 (K 29632104951 Z Z) Z))))))
noncomputable def t13 : CodeTree := (K 29632653815 (K 29632424952 (K 29632277496 (K 29632203703 (K 29632170935 (K 29632154487 (K 29632138103 Z Z) (K 29632162808 Z Z)) (K 29632195576 (K 29632178679 Z Z) Z)) (K 29632244663 (K 29632219639 (K 29632211703 Z Z) (K 29632236536 Z Z)) (K 29632269304 (K 29632252407 Z Z) Z))) (K 29632358903 (K 29632326648 (K 29632293367 (K 29632285688 Z Z) (K 29632318456 Z Z)) (K 29632351224 (K 29632334327 Z Z) Z)) (K 29632391672 (K 29632383479 (K 29632375800 Z Z) (K 29632391671 Z Z)) (K 29632400376 (K 29632392184 Z Z) Z)))) (K 29632530935 (K 29632490359 (K 29632474104 (K 29632441336 (K 29632433144 Z Z) (K 29632449528 Z Z)) (K 29632482167 (K 29632474105 Z Z) Z)) (K 29632506615 (K 29632490488 (K 29632490360 Z Z) (K 29632498680 Z Z)) (K 29632522743 (K 29632514999 Z Z) Z))) (K 29632596728 (K 29632588728 (K 29632564151 (K 29632539575 Z Z) (K 29632588727 Z Z)) (K 29632596727 (K 29632588792 Z Z) Z)) (K 29632621047 (K 29632613368 (K 29632596984 Z Z) Z) (K 29632645623 (K 29632637944 Z Z) Z))))) (K 29632867191 (K 29632793592 (K 29632711672 (K 29632670712 (K 29632654328 (K 29632653816 Z Z) (K 29632662007 Z Z)) (K 29632703480 (K 29632695288 Z Z) Z)) (K 29632752503 (K 29632744440 (K 29632719864 Z Z) (K 29632744441 Z Z)) (K 29632776695 (K 29632768759 Z Z) Z))) (K 29632850807 (K 29632818169 (K 29632809976 (K 29632801784 Z Z) (K 29632818168 Z Z)) (K 29632842615 (K 29632834039 Z Z) Z)) (K 29632858999 (K 29632850936 (K 29632850808 Z Z) Z) (K 29632859128 (K 29632859000 Z Z) Z)))) (K 29632981879 (K 29632924664 (K 29632900088 (K 29632883575 (K 29632875512 Z Z) (K 29632891767 Z Z)) (K 29632908281 (K 29632908280 Z Z) Z)) (K 29632957303 (K 29632940919 (K 29632932856 Z Z) (K 29632949240 Z Z)) (K 29632973687 (K 29632965624 Z Z) Z))) (K 29633031031 (K 29633006584 (K 29632990201 (K 29632990200 Z Z) (K 29632998392 Z Z)) (K 29633022968 (K 29633014647 Z Z) Z)) (K 29633055607 (K 29633047415 (K 29633039352 Z Z) Z) (K 29633088504 (K 29633063928 Z Z) Z))))))
noncomputable def t14 : CodeTree := (K 29633653240 (K 29633350648 (K 29633244152 (K 29633186679 (K 29633153911 (K 29633137527 (K 29633129335 Z Z) (K 29633145848 Z Z)) (K 29633178487 (K 29633162232 Z Z) Z)) (K 29633219576 (K 29633203192 (K 29633194871 Z Z) (K 29633211384 Z Z)) (K 29633235831 (K 29633227639 Z Z) Z))) (K 29633301496 (K 29633276920 (K 29633260536 (K 29633252344 Z Z) (K 29633268728 Z Z)) (K 29633293304 (K 29633285112 Z Z) Z)) (K 29633326073 (K 29633317880 (K 29633309688 Z Z) (K 29633326072 Z Z)) (K 29633342327 (K 29633334135 Z Z) Z)))) (K 29633481720 (K 29633407992 (K 29633383416 (K 29633367032 (K 29633358840 Z Z) (K 29633375224 Z Z)) (K 29633399800 (K 29633391608 Z Z) Z)) (K 29633432569 (K 29633424376 (K 29633416184 Z Z) (K 29633432568 Z Z)) (K 29633456631 (K 29633448695 Z Z) Z))) (K 29633579382 (K 29633530359 (K 29633506040 (K 29633506039 Z Z) (K 29633506296 Z Z)) (K 29633563640 (K 29633538551 Z Z) Z)) (K 29633612792 (K 29633604471 (K 29633596279 Z Z) Z) (K 29633653239 (K 29633636855 Z Z) Z))))) (K 29633940472 (K 29633768441 (K 29633702904 (K 29633694583 (K 29633678328 (K 29633653752 Z Z) (K 29633686391 Z Z)) (K 29633694712 (K 29633694584 Z Z) Z)) (K 29633719288 (K 29633719159 (K 29633711096 Z Z) (K 29633719160 Z Z)) (K 29633768440 (K 29633760119 Z Z) Z))) (K 29633891320 (K 29633841911 (K 29633792503 (K 29633784567 Z Z) (K 29633825784 Z Z)) (K 29633883128 (K 29633849847 Z Z) Z)) (K 29633915896 (K 29633899513 (K 29633899512 Z Z) Z) (K 29633932023 (K 29633924088 Z Z) Z)))) (K 29634055160 (K 29633997816 (K 29633981432 (K 29633956856 (K 29633948407 Z Z) (K 29633972983 Z Z)) (K 29633989624 (K 29633981433 Z Z) Z)) (K 29634030584 (K 29634014200 (K 29634005751 Z Z) (K 29634022135 Z Z)) (K 29634046711 (K 29634038519 Z Z) Z))) (K 29634128631 (K 29634096120 (K 29634071544 (K 29634063095 Z Z) (K 29634087415 Z Z)) (K 29634120696 (K 29634104055 Z Z) Z)) (K 29634153207 (K 29634145272 (K 29634136823 Z Z) Z) (K 29634169848 (K 29634161399 Z Z) Z))))))
noncomputable def t15 : CodeTree := (K 29634661368 (K 29634391032 (K 29634284024 (K 29634227192 (K 29634218743 (K 29634194167 (K 29634185975 Z Z) (K 29634202359 Z Z)) (K 29634226936 (K 29634226935 Z Z) Z)) (K 29634267895 (K 29634243319 (K 29634234871 Z Z) (K 29634259960 Z Z)) (K 29634284023 (K 29634276344 Z Z) Z))) (K 29634317047 (K 29634308855 (K 29634292728 (K 29634284536 Z Z) (K 29634300663 Z Z)) (K 29634309112 (K 29634308856 Z Z) Z)) (K 29634366456 (K 29634333688 (K 29634325496 Z Z) (K 29634350072 Z Z)) (K 29634382840 (K 29634366457 Z Z) Z)))) (K 29634513400 (K 29634464760 (K 29634423800 (K 29634407416 (K 29634399224 Z Z) (K 29634415608 Z Z)) (K 29634448376 (K 29634431992 Z Z) Z)) (K 29634497528 (K 29634472439 (K 29634464761 Z Z) (K 29634489336 Z Z)) (K 29634513399 (K 29634505207 Z Z) Z))) (K 29634587640 (K 29634554872 (K 29634538488 (K 29634513912 Z Z) (K 29634546167 Z Z)) (K 29634571256 (K 29634563064 Z Z) Z)) (K 29634611703 (K 29634604025 (K 29634604024 Z Z) Z) (K 29634636279 (K 29634628600 Z Z) Z))))) (K 29634906615 (K 29634825208 (K 29634718712 (K 29634694136 (K 29634677752 (K 29634669560 Z Z) (K 29634685944 Z Z)) (K 29634710520 (K 29634702328 Z Z) Z)) (K 29634776056 (K 29634726391 (K 29634718713 Z Z) (K 29634751480 Z Z)) (K 29634817016 (K 29634783735 Z Z) Z))) (K 29634857976 (K 29634849271 (K 29634833400 (K 29634825209 Z Z) (K 29634841592 Z Z)) (K 29634857464 (K 29634857463 Z Z) Z)) (K 29634882552 (K 29634873847 (K 29634865655 Z Z) Z) (K 29634898936 (K 29634890231 Z Z) Z)))) (K 29635054071 (K 29634980343 (K 29634955767 (K 29634931191 (K 29634914807 Z Z) (K 29634948088 Z Z)) (K 29634972664 (K 29634963959 Z Z) Z)) (K 29635029495 (K 29635013111 (K 29635005432 Z Z) (K 29635021303 Z Z)) (K 29635045879 (K 29635037687 Z Z) Z))) (K 29635103223 (K 29635070968 (K 29635070455 (K 29635062263 Z Z) (K 29635070456 Z Z)) (K 29635095544 (K 29635086839 Z Z) Z)) (K 29635127799 (K 29635120120 (K 29635111415 Z Z) Z) (K 29635144696 (K 29635135991 Z Z) Z))))))
noncomputable def t16 : CodeTree := (K 29635668471 (K 29635365880 (K 29635258871 (K 29635210232 (K 29635185656 (K 29635169272 (K 29635160567 Z Z) (K 29635176951 Z Z)) (K 29635202040 (K 29635193848 Z Z) Z)) (K 29635234295 (K 29635218425 (K 29635218424 Z Z) (K 29635226103 Z Z)) (K 29635250679 (K 29635243000 Z Z) Z))) (K 29635308536 (K 29635283447 (K 29635267064 (K 29635267063 Z Z) (K 29635267576 Z Z)) (K 29635300344 (K 29635292152 Z Z) Z)) (K 29635324407 (K 29635316216 (K 29635316215 Z Z) (K 29635316728 Z Z)) (K 29635333113 (K 29635333112 Z Z) Z)))) (K 29635529208 (K 29635439608 (K 29635398648 (K 29635382264 (K 29635373559 Z Z) (K 29635389943 Z Z)) (K 29635423224 (K 29635415032 Z Z) Z)) (K 29635513336 (K 29635455993 (K 29635455992 Z Z) (K 29635480568 Z Z)) (K 29635529207 (K 29635521015 Z Z) Z))) (K 29635570681 (K 29635554296 (K 29635537399 (K 29635529720 Z Z) (K 29635546104 Z Z)) (K 29635570680 (K 29635562488 Z Z) Z)) (K 29635644408 (K 29635595256 (K 29635587064 Z Z) Z) (K 29635660792 (K 29635652600 Z Z) Z))))) (K 30300785592 (K 29897698039 (K 29635742199 (K 29635685368 (K 29635668984 (K 29635668472 Z Z) (K 29635676663 Z Z)) (K 29635718136 (K 29635685369 Z Z) Z)) (K 29696174583 (K 29635783672 (K 29635759096 Z Z) (K 29635791864 Z Z)) (K 29864143607 (K 29736463352 Z Z) Z))) (K 30233676727 (K 30133013431 (K 29998566263 (K 29937789944 Z Z) (K 30038453240 Z Z)) (K 30200122295 (K 30166567863 Z Z) Z)) (K 30300351223 (K 30300154359 (K 30267231159 Z Z) Z) (K 30300785591 (K 30300556151 Z Z) Z)))) (K 30642433016 (K 30306888696 (K 30302849527 (K 30301023191 (K 30300785656 Z Z) (K 30301187047 Z Z)) (K 30306159095 (K 30302997431 Z Z) Z)) (K 30468959207 (K 30401686487 (K 30368132055 Z Z) (K 30441106424 Z Z)) (K 30541769720 (K 30502513639 Z Z) Z))) (K 30837894103 (K 30837222135 (K 30743096312 (K 30705502711 Z Z) (K 30837025271 Z Z)) (K 30837656503 (K 30837427063 Z Z) Z)) (K 30838786935 (K 30838311928 (K 30838057959 Z Z) Z) (K 30843759608 (K 30839720439 Z Z) Z))))))
noncomputable def t17 : CodeTree := (K 31575624567 (K 31212325367 (K 31009450871 (K 30939106296 (K 30938319799 (K 30937885431 (K 30937688567 Z Z) (K 30938090359 Z Z)) (K 30938721255 (K 30938557399 Z Z) Z)) (K 31004560376 (K 30942931703 (K 30940383735 Z Z) (K 30944422904 Z Z)) (K 31007640568 (K 31006305272 Z Z) Z))) (K 31206525815 (K 31112195064 (K 31011531769 (K 31011531768 Z Z) (K 31074601463 Z Z)) (K 31206320887 (K 31206124023 Z Z) Z)) (K 31207885816 (K 31206992855 (K 31206755255 Z Z) (K 31207156711 Z Z)) (K 31209647031 (K 31208819191 Z Z) Z)))) (K 31373659128 (K 31307656151 (K 31306984183 (K 31279967224 (K 31212858360 Z Z) (K 31306787319 Z Z)) (K 31307418551 (K 31307189111 Z Z) Z)) (K 31309482487 (K 31308204535 (K 31307820007 Z Z) (K 31308729336 Z Z)) (K 31313521656 (K 31313054199 Z Z) Z))) (K 31409793911 (K 31380146679 (K 31376739320 (K 31375911928 Z Z) (K 31378549623 Z Z)) (K 31380630521 (K 31380630520 Z Z) Z)) (K 31544363511 (K 31481293816 (K 31443454455 Z Z) Z) (K 31575419639 (K 31575222775 Z Z) Z))))) (K 31681063158 (K 31676287863 (K 31577917943 (K 31576984439 (K 31576091607 (K 31575854007 Z Z) (K 31576255463 Z Z)) (K 31577771000 (K 31577049942 Z Z) Z)) (K 31649065976 (K 31581957112 (K 31579925367 Z Z) (K 31611472375 Z Z)) (K 31676082935 (K 31675886071 Z Z) Z))) (K 31678187990 (K 31676918759 (K 31676566007 (K 31676517303 Z Z) (K 31676754903 Z Z)) (K 31677303287 (K 31677090295 Z Z) Z)) (K 31678581752 (K 31678581240 (K 31678581239 Z Z) Z) (K 31680514935 (K 31679490551 Z Z) Z)))) (K 31880637303 (K 31742757880 (K 31682152951 (K 31681374711 (K 31681128694 Z Z) (K 31681677815 Z Z)) (K 31682620408 (K 31682505207 Z Z) Z)) (K 31749729273 (K 31747648375 (K 31745838072 Z Z) (K 31749729272 Z Z)) (K 31850392568 (K 31813429751 Z Z) Z))) (K 32012061623 (K 32011430391 (K 31914355191 (K 31880735542 Z Z) (K 31951055864 Z Z)) (K 32011832183 (K 32011627255 Z Z) Z)) (K 32013192055 (K 32012463079 (K 32012299223 Z Z) Z) (K 32015182840 (K 32014125559 Z Z) Z))))))
noncomputable def t18 : CodeTree := (K 32315181944 (K 32313928502 (K 32313183224 (K 32146279351 (K 32145648119 (K 32048769911 (K 32018164728 Z Z) (K 32082332535 Z Z)) (K 32146049911 (K 32145844983 Z Z) Z)) (K 32149490680 (K 32146680807 (K 32146516951 Z Z) (K 32148343287 Z Z)) (K 32312970232 (K 32152382456 Z Z) Z))) (K 32313617400 (K 32313420792 (K 32313420279 (K 32313330167 Z Z) (K 32313420280 Z Z)) (K 32313617144 (K 32313617143 Z Z) Z)) (K 32313822071 (K 32313731959 (K 32313650039 Z Z) (K 32313805687 Z Z)) (K 32313822200 (K 32313822072 Z Z) Z)))) (K 32314592248 (K 32314289112 (K 32314051576 (K 32314051511 (K 32313994103 Z Z) (K 32314051512 Z Z)) (K 32314289111 (K 32314100215 Z Z) Z)) (K 32314452967 (K 32314338134 (K 32314289144 Z Z) (K 32314362743 Z Z)) (K 32314452984 (K 32314452968 Z Z) Z))) (K 32314928120 (K 32314747879 (K 32314674151 (K 32314641400 Z Z) (K 32314706936 Z Z)) (K 32314838008 (K 32314780664 Z Z) Z)) (K 32314993639 (K 32314969063 (K 32314960888 Z Z) Z) (K 32315181943 (K 32315141112 Z Z) Z))))) (K 32316345336 (K 32315648951 (K 32315296727 (K 32315247479 (K 32315247446 (K 32315182072 Z Z) (K 32315247447 Z Z)) (K 32315280376 (K 32315247575 Z Z) Z)) (K 32315468759 (K 32315436024 (K 32315362296 Z Z) (K 32315460600 Z Z)) (K 32315509719 (K 32315493335 Z Z) Z))) (K 32316034040 (K 32315869687 (K 32315804407 (K 32315763575 Z Z) (K 32315845607 Z Z)) (K 32315968504 (K 32315935736 Z Z) Z)) (K 32316115448 (K 32316115447 (K 32316058551 Z Z) Z) (K 32316263416 (K 32316115960 Z Z) Z)))) (K 32317172728 (K 32316943158 (K 32316828664 (K 32316517239 (K 32316410807 Z Z) (K 32316746231 Z Z)) (K 32316885366 (K 32316844919 Z Z) Z)) (K 32316951287 (K 32316943223 (K 32316943159 Z Z) (K 32316943287 Z Z)) (K 32317099000 (K 32317008375 Z Z) Z))) (K 32317442935 (K 32317287287 (K 32317213559 (K 32317205367 Z Z) (K 32317262840 Z Z)) (K 32317361015 (K 32317344760 Z Z) Z)) (K 32317680632 (K 32317598583 (K 32317557623 Z Z) Z) (K 32317787128 (K 32317705079 Z Z) Z))))))
noncomputable def t19 : CodeTree := (K 32682920823 (K 32319621623 (K 32318581495 (K 32318123000 (K 32318073719 (K 32318007799 (K 32317967223 Z Z) (K 32318049143 Z Z)) (K 32318122872 (K 32318122871 Z Z) Z)) (K 32318393079 (K 32318335992 (K 32318254072 Z Z) (K 32318385144 Z Z)) (K 32318417655 (K 32318401271 Z Z) Z))) (K 32319073272 (K 32318819320 (K 32318663415 (K 32318638583 Z Z) (K 32318721016 Z Z)) (K 32318958584 (K 32318867959 Z Z) Z)) (K 32319244791 (K 32319212023 (K 32319179768 Z Z) (K 32319237112 Z Z)) (K 32319572984 (K 32319425015 Z Z) Z)))) (K 32320670712 (K 32320023031 (K 32319810552 (K 32319678967 (K 32319670775 Z Z) (K 32319687672 Z Z)) (K 32319925240 (K 32319883767 Z Z) Z)) (K 32320154617 (K 32320039928 (K 32320031223 Z Z) (K 32320154616 Z Z)) (K 32320580600 (K 32320490488 Z Z) Z))) (K 32618105335 (K 32555035640 (K 32454372344 (K 32347605943 Z Z) (K 32455027704 Z Z)) (K 32586443255 (K 32555691000 Z Z) Z)) (K 32656354296 (K 32655698936 (K 32620039031 Z Z) Z) (K 32682715895 (K 32682519031 Z Z) Z))))) (K 33084951031 (K 32756362232 (K 32689138167 (K 32683936247 (K 32683387863 (K 32683150263 Z Z) (K 32683551719 Z Z)) (K 32687352824 (K 32685214199 Z Z) Z)) (K 32754281335 (K 32749390840 (K 32689253368 Z Z) (K 32752471032 Z Z)) (K 32756230647 (K 32754543608 Z Z) Z))) (K 32922847735 (K 32788424950 (K 32757017592 (K 32756362233 Z Z) (K 32788400631 Z Z)) (K 32890579960 (K 32823471096 Z Z) Z)) (K 33059007480 (K 33058352120 (K 32957688824 Z Z) Z) (K 33084935160 (K 33084689400 Z Z) Z)))) (K 33085574008 (K 33085172728 (K 33085147639 (K 33085049335 (K 33085016567 Z Z) (K 33085082103 Z Z)) (K 33085172216 (K 33085172215 Z Z) Z)) (K 33085369080 (K 33085344247 (K 33085262070 Z Z) (K 33085369079 Z Z)) (K 33085574007 (K 33085369336 Z Z) Z))) (K 33086041047 (K 33085803512 (K 33085803447 (K 33085574136 Z Z) (K 33085803448 Z Z)) (K 33086015991 (K 33085852151 Z Z) Z)) (K 33086204903 (K 33086041080 (K 33086041048 Z Z) Z) (K 33086204920 (K 33086204904 Z Z) Z))))))
noncomputable def t20 : CodeTree := (K 33088776695 (K 33087474134 (K 33086680056 (K 33086532600 (K 33086426087 (K 33086376439 (K 33086344184 Z Z) (K 33086393336 Z Z)) (K 33086499815 (K 33086458872 Z Z) Z)) (K 33086614007 (K 33086589432 (K 33086589431 Z Z) (K 33086589944 Z Z)) (K 33086671334 (K 33086663159 Z Z) Z))) (K 33087048663 (K 33086934008 (K 33086745575 (K 33086737400 Z Z) (K 33086893048 Z Z)) (K 33087032312 (K 33086999511 Z Z) Z)) (K 33087261655 (K 33087187960 (K 33087114232 Z Z) (K 33087253496 Z Z)) (K 33087400887 (K 33087293943 Z Z) Z)))) (K 33087973879 (K 33087720440 (K 33087621623 (K 33087556343 (K 33087515511 Z Z) (K 33087597543 Z Z)) (K 33087687672 (K 33087638007 Z Z) Z)) (K 33087867384 (K 33087810487 (K 33087785976 Z Z) (K 33087867383 Z Z)) (K 33087924727 (K 33087867896 Z Z) Z))) (K 33088498167 (K 33088146359 (K 33088015352 (K 33088006582 Z Z) (K 33088130040 Z Z)) (K 33088170935 (K 33088162743 Z Z) Z)) (K 33088695223 (K 33088596855 (K 33088580600 Z Z) Z) (K 33088760311 (K 33088703223 Z Z) Z))))) (K 33090414839 (K 33089825655 (K 33089170424 (K 33088965495 (K 33088924664 (K 33088850936 Z Z) (K 33088957303 Z Z)) (K 33089096696 (K 33089014776 Z Z) Z)) (K 33089612535 (K 33089432568 (K 33089382903 Z Z) (K 33089539064 Z Z)) (K 33089801079 (K 33089759735 Z Z) Z))) (K 33090202103 (K 33090087928 (K 33089874936 (K 33089866615 Z Z) (K 33090006008 Z Z)) (K 33090169591 (K 33090161656 Z Z) Z)) (K 33090349302 (K 33090333431 (K 33090267382 Z Z) Z) (K 33090414838 (K 33090390519 Z Z) Z)))) (K 33091176951 (K 33090660855 (K 33090472952 (K 33090415351 (K 33090415095 Z Z) (K 33090423030 Z Z)) (K 33090619895 (K 33090571256 Z Z) Z)) (K 33090939383 (K 33090825208 (K 33090710520 Z Z) (K 33090931704 Z Z)) (K 33091054071 (K 33090963959 Z Z) Z))) (K 33091398135 (K 33091324920 (K 33091250679 (K 33091226103 Z Z) (K 33091291639 Z Z)) (K 33091373559 (K 33091348983 Z Z) Z)) (K 33091439096 (K 33091439095 (K 33091422711 Z Z) Z) (K 33091504631 (K 33091439608 Z Z) Z))))))
noncomputable def t21 : CodeTree := (K 15121909263735 (K 33387793335 (K 33092668408 (K 33091865079 (K 33091791351 (K 33091677176 (K 33091635703 Z Z) (K 33091774967 Z Z)) (K 33091791864 (K 33091791352 Z Z) Z)) (K 33092332536 (K 33091906553 (K 33091906552 Z Z) (K 33092242424 Z Z)) (K 33092561912 (K 33092422648 Z Z) Z))) (K 33260522488 (K 33193413624 (K 33124731383 (K 33119357879 Z Z) (K 33192569848 Z Z)) (K 33259678712 (K 33225591287 Z Z) Z)) (K 33387162103 (K 33327631352 (K 33326787576 Z Z) (K 33360071159 Z Z)) (K 33387563895 (K 33387358967 Z Z) Z)))) (K 33393428983 (K 33389251543 (K 33388735463 (K 33388194791 (K 33388030935 Z Z) (K 33388579319 Z Z)) (K 33388989270 (K 33388923767 Z Z) Z)) (K 33391864695 (K 33390152631 (K 33389857271 Z Z) (K 33390684982 Z Z)) (K 33392404726 (K 33392159479 Z Z) Z))) (K 33428294648 (K 33394551800 (K 33393781239 (K 33393667064 Z Z) (K 33393896440 Z Z)) (K 33427450872 (K 33394740216 Z Z) Z)) (K 15120331967863 (K 11684358343927 (K 11684358130935 Z Z) Z) (K 15121137274487 (K 15120332180855 Z Z) Z))))) (K 56078784507255 (K 25703131598311 (K 22954352315863 (K 18969427971767 (K 18968622665143 (K 15121909460599 Z Z) (K 18968622878135 Z Z)) (K 18970267455287 (K 18970266832695 Z Z) Z)) (K 22955997106007 (K 22955157622487 (K 22954352528855 Z Z) (K 22955996483415 Z Z)) (K 25703131385319 (K 22956936007575 Z Z) Z))) (K 53604883107191 (K 25705715077031 (K 25704775552871 (K 25703936691943 Z Z) (K 25704776175463 Z Z)) (K 53604044246263 (K 25706688155591 Z Z) Z)) (K 53606795709911 (K 53605822631351 (K 53604883729783 Z Z) Z) (K 56077945646327 (K 53607466798567 Z Z) Z)))) (K 56088179944695 (K 56080697511767 (K 56079724433207 (K 56079724031415 (K 56078784704119 Z Z) (K 56079724228279 Z Z)) (K 56080697306839 (K 56080697109975 Z Z) Z)) (K 56081368600423 (K 56081368198631 (K 56080697741207 Z Z) (K 56081368395495 Z Z)) (K 56081369067463 (K 56081368829863 Z Z) Z))) (K 56088182295991 (K 56088180780519 (K 56088180379063 (K 56088180149623 Z Z) (K 56088180616663 Z Z)) (K 56088181001638 (K 56088180968887 Z Z) Z)) (K 57462569684278 (K 57462569479350 (K 56088182361527 Z Z) Z) (K 57462570315174 (K 57462570151318 Z Z) Z))))))
noncomputable def t22 : CodeTree := (K 121361448734456 (K 86462793314135 (K 86455376915814 (K 86051082259766 (K 86049871367543 (K 67633658514614 (K 65846952119606 Z Z) (K 70107559677367 Z Z)) (K 86050813824310 (K 86050478280055 Z Z) Z)) (K 86454705827158 (K 86453732748598 (K 86451954363510 Z Z) (K 86453732945462 Z Z)) (K 86454706458390 (K 86454706024022 Z Z) Z))) (K 86462189497702 (K 86462188661878 (K 86455377547046 (K 86455377112678 Z Z) (K 86455377784646 Z Z)) (K 86462189333846 (K 86462189096246 Z Z) Z)) (K 86462792445303 (K 86462189718821 (K 86462189686070 Z Z) (K 86462191078710 Z Z)) (K 86462793076535 (K 86462792642167 Z Z) Z)))) (K 121360643190264 (K 109140220399031 (K 86465613712437 (K 86462795140471 (K 86462793477991 Z Z) (K 86463130684726 Z Z)) (K 109131159834039 (K 86466217692470 Z Z) Z)) (K 121360643124728 (K 121360643001848 (K 109147635928374 Z Z) (K 121360643116536 Z Z)) (K 121360643173880 (K 121360643149304 Z Z) Z))) (K 121361448546040 (K 121361448545527 (K 121361448308472 (K 121360643214840 Z Z) (K 121361448455415 Z Z)) (K 121361448545784 (K 121361448545528 Z Z) Z)) (K 121361448685304 (K 121361448668920 (K 121361448660728 Z Z) Z) (K 121361448718072 (K 121361448701688 Z Z) Z))))) (K 121363227332407 (K 121362287759224 (K 121362287603319 (K 121362287406456 (K 121362287316343 (K 121362287169400 Z Z) (K 121362287406455 Z Z)) (K 121362287406968 (K 121362287406584 Z Z) Z)) (K 121362287710072 (K 121362287603448 (K 121362287603320 Z Z) (K 121362287603576 Z Z)) (K 121362287742840 (K 121362287718264 Z Z) Z))) (K 121363226930680 (K 121363226840503 (K 121362287791992 (K 121362287783800 Z Z) (K 121363226693560 Z Z)) (K 121363226930616 (K 121363226930615 Z Z) Z)) (K 121363227127480 (K 121363227127479 (K 121363226931128 Z Z) Z) (K 121363227127736 (K 121363227127544 Z Z) Z)))) (K 121363428887991 (K 121363227529144 (K 121363227479992 (K 121363227332472 (K 121363227332408 Z Z) (K 121363227332536 Z Z)) (K 121363227504568 (K 121363227488184 Z Z) Z)) (K 121363428453623 (K 121363227553720 (K 121363227545528 Z Z) (K 121363428167095 Z Z)) (K 121363428846967 (K 121363428658551 Z Z) Z))) (K 121364200206039 (K 121364200009176 (K 121364199919063 (K 121364199772120 Z Z) (K 121364200009175 Z Z)) (K 121364200009688 (K 121364200009208 Z Z) Z)) (K 121364200206296 (K 121364200206072 (K 121364200206040 Z Z) Z) (K 121364200410968 (K 121364200410967 Z Z) Z))))))
noncomputable def t23 : CodeTree := (K 121365676601063 (K 121364871729064 (K 121364871007719 (K 121364200787928 (K 121364200640440 (K 121364200640407 (K 121364200411096 Z Z) (K 121364200640408 Z Z)) (K 121364200689111 (K 121364200640472 Z Z) Z)) (K 121364200853464 (K 121364200820696 (K 121364200804312 Z Z) (K 121364200837080 Z Z)) (K 121364870860776 (K 121364200869848 Z Z) Z))) (K 121364871294712 (K 121364871098344 (K 121364871097832 (K 121364871097831 Z Z) (K 121364871097848 Z Z)) (K 121364871294696 (K 121364871294695 Z Z) Z)) (K 121364871499640 (K 121364871499623 (K 121364871294952 Z Z) (K 121364871499624 Z Z)) (K 121364871729063 (K 121364871499752 Z Z) Z)))) (K 121365441523192 (K 121364871966696 (K 121364871966663 (K 121364871729128 (K 121364871729080 Z Z) (K 121364871777767 Z Z)) (K 121364871966680 (K 121364871966664 Z Z) Z)) (K 121364872097768 (K 121364872065000 (K 121364872056808 Z Z) (K 121364872081384 Z Z)) (K 121364872122344 (K 121364872114152 Z Z) Z))) (K 121365643046648 (K 121365442392024 (K 121365441924984 (K 121365441720056 Z Z) (K 121365442154424 Z Z)) (K 121365642849784 (K 121365442555880 Z Z) Z)) (K 121365643718616 (K 121365643481016 (K 121365643251576 Z Z) Z) (K 121365644021736 (K 121365643882472 Z Z) Z))))) (K 121366448557944 (K 121366079057383 (K 121365911285240 (K 121365777469287 (K 121365777067495 (K 121365710360375 Z Z) (K 121365777264359 Z Z)) (K 121365777936327 (K 121365777698727 Z Z) Z)) (K 121365912154072 (K 121365911687032 (K 121365911482104 Z Z) (K 121365911916472 Z Z)) (K 121365912506344 (K 121365912317928 Z Z) Z))) (K 121366213676920 (K 121366079926215 (K 121366079459175 (K 121366079254247 Z Z) (K 121366079688615 Z Z)) (K 121366213471992 (K 121366213275128 Z Z) Z)) (K 121366214307816 (K 121366214143960 (K 121366213906360 Z Z) Z) (K 121366448353016 (K 121366448156152 Z Z) Z)))) (K 121367455420327 (K 121366817886136 (K 121366817254904 (K 121366449024984 (K 121366448787384 Z Z) (K 121366449188840 Z Z)) (K 121366817656696 (K 121366817451768 Z Z) Z)) (K 121367253659384 (K 121366818287592 (K 121366818123736 Z Z) (K 121367186353656 Z Z)) (K 121367388082040 (K 121367320972663 Z Z) Z))) (K 121367690538968 (K 121367689867000 (K 121367522766808 (K 121367488974776 Z Z) (K 121367689670136 Z Z)) (K 121367690301368 (K 121367690071928 Z Z) Z)) (K 121367690923943 (K 121367690891192 (K 121367690702824 Z Z) Z) (K 121367857639160 (K 121367857442296 Z Z) Z))))))
noncomputable def t24 : CodeTree := (K 121369771077543 (K 121368328236999 (K 121368127205319 (K 121368125877719 (K 121367858728824 (K 121367858311128 (K 121367858073528 Z Z) (K 121367858474984 Z Z)) (K 121367958105463 (K 121367859163096 Z Z) Z)) (K 121368126910407 (K 121368126279511 (K 121368126074583 Z Z) (K 121368126508951 Z Z)) (K 121368127123334 (K 121368127098775 Z Z) Z))) (K 121368261267416 (K 121368260726712 (K 121368260292344 (K 121368260095480 Z Z) (K 121368260497272 Z Z)) (K 121368261128168 (K 121368260964312 Z Z) Z)) (K 121368327401175 (K 121368293649655 (K 121368261455608 Z Z) (K 121368327204311 Z Z)) (K 121368327835543 (K 121368327606103 Z Z) Z)))) (K 121368898260920 (K 121368596271032 (K 121368595639800 (K 121368328564439 (K 121368328425415 Z Z) (K 121368328695494 Z Z)) (K 121368596041592 (K 121368595836664 Z Z) Z)) (K 121368897629688 (K 121368596672488 (K 121368596508632 Z Z) (K 121368597057016 Z Z)) (K 121368898031480 (K 121368897826552 Z Z) Z))) (K 121369636859880 (K 121369401143032 (K 121368898662376 (K 121368898498520 Z Z) (K 121369333837304 Z Z)) (K 121369569349560 (K 121369502011256 Z Z) Z)) (K 121369770241719 (K 121369770044855 (K 121369671257990 Z Z) Z) (K 121369770913687 (K 121369770446647 Z Z) Z))))) (K 121370577678183 (K 121370408611559 (K 121370240675671 (K 121370239806839 (K 121369772256695 (K 121369771216807 Z Z) (K 121370174902054 Z Z)) (K 121370240438071 (K 121370240003703 Z Z) Z)) (K 121370407980663 (K 121370242035511 (K 121370240839527 Z Z) (K 121370407578871 Z Z)) (K 121370408447703 (K 121370408210103 Z Z) Z))) (K 121370575982503 (K 121370575351271 (K 121370409807543 (K 121370408750807 Z Z) (K 121370409922167 Z Z)) (K 121370575753063 (K 121370575548135 Z Z) Z)) (K 121370577211368 (K 121370576711399 (K 121370576220103 Z Z) Z) (K 121370577555367 (K 121370577227719 Z Z) Z)))) (K 121370945081272 (K 121370677046759 (K 121370676415863 (K 121370577743335 (K 121370577735399 Z Z) (K 121370676210935 Z Z)) (K 121370676882903 (K 121370676645303 Z Z) Z)) (K 121370944450040 (K 121370678357367 (K 121370678242743 Z Z) (K 121370678398199 Z Z)) (K 121370944851832 (K 121370944646904 Z Z) Z))) (K 121370946834168 (K 121370945621992 (K 121370945482728 (K 121370945318872 Z Z) (K 121370945621976 Z Z)) (K 121370946793336 (K 121370946678712 Z Z) Z)) (K 121371078864632 (K 121371078667768 (K 121370946899448 Z Z) Z) (K 121371079299000 (K 121371079069560 Z Z) Z))))))
noncomputable def t25 : CodeTree := (K 121371684154872 (K 121371682909559 (K 121371447766455 (K 121371347734456 (K 121371347103224 (K 121371080429432 (K 121371079700456 Z Z) (K 121371080494935 Z Z)) (K 121371347505016 (K 121371347300088 Z Z) Z)) (K 121371348963064 (K 121371348135912 (K 121371347972056 Z Z) (K 121371348324280 Z Z)) (K 121371349528295 (K 121371348979415 Z Z) Z))) (K 121371682409976 (K 121371448799143 (K 121371448168247 (K 121371447963319 Z Z) (K 121371448635287 Z Z)) (K 121371450387895 (K 121371449642903 Z Z) Z)) (K 121371682843896 (K 121371682647544 (K 121371682557367 Z Z) (K 121371682843895 Z Z)) (K 121371682844408 (K 121371682844152 Z Z) Z)))) (K 121371683516376 (K 121371683278264 (K 121371683049336 (K 121371683048824 (K 121371683048823 Z Z) (K 121371683048952 Z Z)) (K 121371683278263 (K 121371683237239 Z Z) Z)) (K 121371683515863 (K 121371683278776 (K 121371683278328 Z Z) (K 121371683327480 Z Z)) (K 121371683515896 (K 121371683515864 Z Z) Z))) (K 121371683868152 (K 121371683680232 (K 121371683679720 (K 121371683679719 Z Z) (K 121371683679736 Z Z)) (K 121371683851768 (K 121371683819000 Z Z) Z)) (K 121371683974631 (K 121371683933688 (K 121371683900903 Z Z) Z) (K 121371684064760 (K 121371684007416 Z Z) Z))))) (K 121372287660008 (K 121371685162488 (K 121371684589048 (K 121371684474327 (K 121371684367864 (K 121371684351480 Z Z) (K 121371684408824 Z Z)) (K 121371684523479 (K 121371684507128 Z Z) Z)) (K 121371684990327 (K 121371684875703 (K 121371684662776 Z Z) (K 121371684949463 Z Z)) (K 121371685072359 (K 121371685031159 Z Z) Z))) (K 121371685334520 (K 121371685260792 (K 121371685195256 (K 121371685178872 Z Z) (K 121371685244408 Z Z)) (K 121371685301687 (K 121371685285303 Z Z) Z)) (K 121372287029112 (K 121372286824184 (K 121372286627320 Z Z) Z) (K 121372287496152 (K 121372287258552 Z Z) Z)))) (K 121373529173735 (K 121373159239416 (K 121372691975607 (K 121372389985719 (K 121372289322488 Z Z) (K 121372624866743 Z Z)) (K 121373092130039 (K 121373024824824 Z Z) Z)) (K 121373394791895 (K 121373228846455 (K 121373192998263 Z Z) (K 121373327216504 Z Z)) (K 121373495619495 (K 121373461901272 Z Z) Z))) (K 121374267370983 (K 121374266740087 (K 121373629837288 (K 121373562727911 Z Z) (K 121374266535159 Z Z)) (K 121374267207127 (K 121374266969527 Z Z) Z)) (K 121374602079992 (K 121374601883128 (K 121374302588408 Z Z) Z) (K 121374602514360 (K 121374602284920 Z Z) Z))))))
noncomputable def t26 : CodeTree := (K 121375711874552 (K 121375105601143 (K 121374737346214 (K 121374669188727 (K 121374604578296 (K 121374603104184 (K 121374602915816 Z Z) (K 121374603104232 Z Z)) (K 121374668991863 (K 121374605209080 Z Z) Z)) (K 121374670245735 (K 121374669860695 (K 121374669623095 Z Z) (K 121374670024551 Z Z)) (K 121374671687031 (K 121374670712663 Z Z) Z))) (K 121375073406904 (K 121375072513943 (K 121375071841975 (K 121375071645111 Z Z) (K 121375072046903 Z Z)) (K 121375072890791 (K 121375072677799 Z Z) Z)) (K 121375075086007 (K 121375074340279 (K 121375073472407 Z Z) (K 121375075069751 Z Z)) (K 121375105199351 (K 121375075102135 Z Z) Z)))) (K 121375341333991 (K 121375174168279 (K 121375106453223 (K 121375106068183 (K 121375105830583 Z Z) (K 121375106232039 Z Z)) (K 121375108623991 (K 121375107894519 Z Z) Z)) (K 121375340711351 (K 121375340276983 (K 121375174733510 Z Z) (K 121375340481911 Z Z)) (K 121375341112807 (K 121375340948951 Z Z) Z))) (K 121375709810616 (K 121375709179384 (K 121375343611127 (K 121375343504759 Z Z) (K 121375409884664 Z Z)) (K 121375709581176 (K 121375709376248 Z Z) Z)) (K 121375710433256 (K 121375710212072 (K 121375710048216 Z Z) Z) (K 121375710900184 (K 121375710900152 Z Z) Z))))) (K 121376179810135 (K 121376145386871 (K 121376011800504 (K 121376011169272 (K 121375712710392 (K 121375712604024 Z Z) (K 121375712767480 Z Z)) (K 121376011571064 (K 121376011366136 Z Z) Z)) (K 121376012930936 (K 121376012201960 (K 121376012038104 Z Z) (K 121376012455800 Z Z)) (K 121376013864440 (K 121376013782776 Z Z) Z))) (K 121376148000375 (K 121376146419559 (K 121376146018103 (K 121376145583735 Z Z) (K 121376146255703 Z Z)) (K 121376147263319 (K 121376146607975 Z Z) Z)) (K 121376178941303 (K 121376148082039 (K 121376148025143 Z Z) Z) (K 121376179572535 (K 121376179138167 Z Z) Z)))) (K 121376716681176 (K 121376381136856 (K 121376380464888 (K 121376181636471 (K 121376179973991 Z Z) (K 121376380268024 Z Z)) (K 121376380899256 (K 121376380669816 Z Z) Z)) (K 121376716009208 (K 121376382963192 (K 121376381300712 Z Z) (K 121376715812344 Z Z)) (K 121376716443576 (K 121376716214136 Z Z) Z))) (K 121377555541847 (K 121377353543416 (K 121376718507512 (K 121376716845032 Z Z) (K 121377252683256 Z Z)) (K 121377521987415 (K 121377421086648 Z Z) Z)) (K 121377691585911 (K 121377622814696 (K 121377589096408 Z Z) Z) (K 121378091740920 (K 121378091544056 Z Z) Z))))))
noncomputable def t27 : CodeTree := (K 121379703189351 (K 121379434122615 (K 121378529513336 (K 121378127793527 (K 121378092830584 (K 121378092412888 (K 121378092175288 Z Z) (K 121378092576744 Z Z)) (K 121378094239224 (K 121378092830696 Z Z) Z)) (K 121378528382904 (K 121378527948536 (K 121378527751672 Z Z) (K 121378528153464 Z Z)) (K 121378528784360 (K 121378528620504 Z Z) Z))) (K 121378830773991 (K 121378830143095 (K 121378530446840 (K 121378529513432 Z Z) (K 121378829741303 Z Z)) (K 121378830610135 (K 121378830372535 Z Z) Z)) (K 121378832436471 (K 121378831068903 (K 121378830962359 Z Z) (K 121378831568599 Z Z)) (K 121379433917687 (K 121379201535351 Z Z) Z)))) (K 121379602697591 (K 121379570634103 (K 121379435048423 (K 121379434589655 (K 121379434352055 Z Z) (K 121379434753511 Z Z)) (K 121379438161143 (K 121379435548119 Z Z) Z)) (K 121379602173303 (K 121379601690231 (K 121379601493367 Z Z) (K 121379602124599 Z Z)) (K 121379602526055 (K 121379602362199 Z Z) Z))) (K 121379605097847 (K 121379604188536 (K 121379603795286 (K 121379602910583 Z Z) (K 121379604188535 Z Z)) (K 121379604189048 (K 121379604188664 Z Z) Z)) (K 121379702353527 (K 121379702156663 (K 121379606080887 Z Z) Z) (K 121379703025495 (K 121379702787895 Z Z) Z))))) (K 121380775898616 (K 121379906031544 (K 121379904352216 (K 121379903680248 (K 121379704999800 (K 121379704851831 Z Z) (K 121379903483384 Z Z)) (K 121379904114616 (K 121379903885176 Z Z) Z)) (K 121379904810984 (K 121379904704440 (K 121379904516072 Z Z) (K 121379904737191 Z Z)) (K 121379906031480 (K 121379905310680 Z Z) Z))) (K 121380440756088 (K 121379908070904 (K 121379907162040 (K 121379906178552 Z Z) (K 121379907923704 Z Z)) (K 121380440551160 (K 121380440354296 Z Z) Z)) (K 121380441386984 (K 121380441223128 (K 121380440985528 Z Z) Z) (K 121380443049464 (K 121380441771512 Z Z) Z)))) (K 121381782531319 (K 121381245660664 (K 121380776767448 (K 121380776300408 (K 121380776095480 Z Z) (K 121380776529848 Z Z)) (K 121380778593784 (K 121380776931304 Z Z) Z)) (K 121381514964695 (K 121381414063799 (K 121381346725752 Z Z) (K 121381447618488 Z Z)) (K 121381582237672 (K 121381548519384 Z Z) Z))) (K 121381784407767 (K 121381783564007 (K 121381783162551 (K 121381782933111 Z Z) (K 121381783400151 Z Z)) (K 121381783752423 (K 121381783703288 Z Z) Z)) (K 121381785226487 (K 121381785046759 (K 121381784759974 Z Z) Z) (K 121381852335351 (K 121381786308215 Z Z) Z))))))
noncomputable def t28 : CodeTree := (K 121383129337207 (K 121382354833368 (K 121382119493368 (K 121382020050359 (K 121382018280919 (K 121382017813879 (K 121382017608951 Z Z) (K 121382018043319 Z Z)) (K 121382019288535 (K 121382018444775 Z Z) Z)) (K 121382118706871 (K 121382118075639 (K 121382021197175 Z Z) (K 121382118477431 Z Z)) (K 121382119108327 (K 121382118944471 Z Z) Z))) (K 121382353588152 (K 121382352956920 (K 121382122703990 (K 121382120770807 Z Z) (K 121382123293943 Z Z)) (K 121382353358712 (K 121382353153784 Z Z) Z)) (K 121382354317048 (K 121382353989608 (K 121382353825752 Z Z) (K 121382354178024 Z Z)) (K 121382354448103 (K 121382354317288 Z Z) Z)))) (K 121382757469944 (K 121382358175224 (K 121382355595192 (K 121382355472360 (K 121382355185575 Z Z) (K 121382355570424 Z Z)) (K 121382356742008 (K 121382355652088 Z Z) Z)) (K 121382756241336 (K 121382755806968 (K 121382755610104 Z Z) (K 121382756011896 Z Z)) (K 121382756642792 (K 121382756478936 Z Z) Z))) (K 121382957133047 (K 121382758305272 (K 121382757486295 (K 121382757470168 Z Z) (K 121382758035175 Z Z)) (K 121382760910584 (K 121382759403384 Z Z) Z)) (K 121382957805015 (K 121382957567415 (K 121382957337975 Z Z) Z) (K 121383127404024 (K 121382957968871 Z Z) Z))))) (K 121384366419191 (K 121383796428728 (K 121383328648952 (K 121383326666680 (K 121383326232312 (K 121383326035448 Z Z) (K 121383326437240 Z Z)) (K 121383327068136 (K 121383326904280 Z Z) Z)) (K 121383795797496 (K 121383328730616 (K 121383328649144 Z Z) (K 121383331483128 Z Z)) (K 121383796199288 (K 121383795994360 Z Z) Z))) (K 121384232201976 (K 121383799549688 (K 121383796830184 (K 121383796666328 Z Z) (K 121383798492664 Z Z)) (K 121384232005112 (K 121383799549816 Z Z) Z)) (K 121384232873944 (K 121384232636344 (K 121384232406904 Z Z) Z) (K 121384234700280 (K 121384233037800 Z Z) Z)))) (K 121385239268791 (K 121385071496631 (K 121384367255015 (K 121384366853559 (K 121384366624119 Z Z) (K 121384367091159 Z Z)) (K 121384970604408 (K 121384836181752 Z Z) Z)) (K 121385205714359 (K 121385138605495 (K 121385105051063 Z Z) (K 121385172159927 Z Z)) (K 121385239039351 (K 121385238834423 Z Z) Z))) (K 121385340170200 (K 121385239506391 (K 121385239268856 (K 121385239268792 Z Z) (K 121385239269304 Z Z)) (K 121385241333175 (K 121385239670247 Z Z) Z)) (K 121385440997352 (K 121385407442407 (K 121385373887975 Z Z) Z) (K 121385842814712 (K 121385842617848 Z Z) Z))))))
noncomputable def t29 : CodeTree := (K 121387288153592 (K 121386315075064 (K 121386245467383 (K 121386044140791 (K 121385844035064 (K 121385843486680 (K 121385843249080 Z Z) (K 121385843650536 Z Z)) (K 121385845313016 (K 121385844035560 Z Z) Z)) (K 121386044976615 (K 121386044575159 (K 121386044345719 Z Z) (K 121386044812759 Z Z)) (K 121386047466935 (K 121386045705720 Z Z) Z))) (K 121386312576760 (K 121386246303207 (K 121386245901751 (K 121386245672311 Z Z) (K 121386246139351 Z Z)) (K 121386312379896 (K 121386247286264 Z Z) Z)) (K 121386313412584 (K 121386313011128 (K 121386312781688 Z Z) (K 121386313248728 Z Z)) (K 121386314321880 (K 121386314321400 Z Z) Z)))) (K 121387118718439 (K 121386816729064 (K 121386816098168 (K 121386815696376 (K 121386317008247 Z Z) (K 121386815893240 Z Z)) (K 121386816565208 (K 121386816327608 Z Z) Z)) (K 121387118087543 (K 121386818391992 (K 121386818391544 Z Z) (K 121387117882615 Z Z)) (K 121387118554583 (K 121387118316983 Z Z) Z))) (K 121387286089656 (K 121387285458424 (K 121387121438200 (K 121387119447415 Z Z) (K 121387155033463 Z Z)) (K 121387285860216 (K 121387285655288 Z Z) Z)) (K 121387286875640 (K 121387286491112 (K 121387286327256 Z Z) Z) (K 121387287285591 (K 121387287220088 Z Z) Z))))) (K 121387761724920 (K 121387755417336 (K 121387688307959 (K 121387290161016 (K 121387289300472 (K 121387288981303 Z Z) (K 121387289300856 Z Z)) (K 121387291725304 (K 121387290701047 Z Z) Z)) (K 121387689143783 (K 121387688742327 (K 121387688512887 Z Z) (K 121387688979927 Z Z)) (K 121387755220472 (K 121387693026808 Z Z) Z))) (K 121387757645543 (K 121387756253160 (K 121387755851704 (K 121387755622264 Z Z) (K 121387756089304 Z Z)) (K 121387757096663 (K 121387757080312 Z Z) Z)) (K 121387760053752 (K 121387759848823 (K 121387757915640 Z Z) Z) (K 121387760520952 (K 121387760054008 Z Z) Z)))) (K 127023222074872 (K 124112979709847 (K 124112006000055 (K 122625175760632 (K 121800541842936 Z Z) (K 123037492825976 Z Z)) (K 124112006401847 (K 124112006196919 Z Z) Z)) (K 124137004683192 (K 124120462347703 (K 124113650798503 Z Z) (K 124134018338231 Z Z)) (K 125099077758952 (K 124686760734680 Z Z) Z))) (K 127023224770040 (K 127023222943704 (K 127023222476664 (K 127023222271736 Z Z) (K 127023222706104 Z Z)) (K 127023223582696 (K 127023223107560 Z Z) Z)) (K 128535050964856 (K 128535050759928 (K 128535050563064 Z Z) Z) (K 128535051431896 (K 128535051194296 Z Z) Z))))))
noncomputable def t30 : CodeTree := (K 132367741144503 (K 132359316688727 (K 130046879920088 (K 129755459841511 (K 129755459210615 (K 128535053258232 (K 128535052578776 Z Z) (K 129755459005687 Z Z)) (K 129755459677655 (K 129755459440055 Z Z) Z)) (K 130046879248120 (K 129772003839480 (K 129763380350327 Z Z) (K 130046879051256 Z Z)) (K 130046879682488 (K 130046879453048 Z Z) Z))) (K 132357403881079 (K 130046884843000 (K 130046881746424 (K 130046880083944 Z Z) (K 130046881894328 Z Z)) (K 132357403684215 (K 132356564823287 Z Z) Z)) (K 132358343782199 (K 132358343405239 (K 132358343208375 Z Z) (K 132358343610167 Z Z)) (K 132359316483799 (K 132359316286935 Z Z) Z)))) (K 132363242352214 (K 132362973719927 (K 132359987777383 (K 132359987375591 (K 132359316918167 Z Z) (K 132359987572455 Z Z)) (K 132359988244423 (K 132359988006823 Z Z) Z)) (K 132362974752615 (K 132362974351159 (K 132362973916791 Z Z) (K 132362974588759 Z Z)) (K 132363242155350 (K 132362975440727 Z Z) Z))) (K 132366799326583 (K 132363243400965 (K 132363243188038 (K 132363242786582 Z Z) (K 132363243376406 Z Z)) (K 132366799121655 (K 132363243482950 Z Z) Z)) (K 132366799957479 (K 132366799793623 (K 132366799556023 Z Z) Z) (K 132366800751958 (K 132366800686455 Z Z) Z))))) (K 132375022686007 (K 132373947846230 (K 132370189684535 (K 132370188791574 (K 132370187922742 (K 132369853623845 Z Z) (K 132370188119606 Z Z)) (K 132370189168422 (K 132370188955430 Z Z) Z)) (K 132370191379766 (K 132370190617910 (K 132370189750038 Z Z) (K 132370191363638 Z Z)) (K 132373947346534 (K 132372705374039 Z Z) Z))) (K 132375020793703 (K 132375019957879 (K 132374720466295 (K 132374551825750 Z Z) (K 132375019761015 Z Z)) (K 132375020629847 (K 132375020392247 Z Z) Z)) (K 132375021088615 (K 132375021014822 (K 132375020982071 Z Z) Z) (K 132375022456183 (K 132375021588311 Z Z) Z)))) (K 132383343087447 (K 132383341260280 (K 132380355546551 (K 132375024201335 (K 132375023439671 Z Z) (K 132375024348535 Z Z)) (K 132381163744566 (K 132381161983351 Z Z) Z)) (K 132383342129112 (K 132383341662072 (K 132383341457144 Z Z) (K 132383341891512 Z Z)) (K 132383343021944 (K 132383342292968 Z Z) Z))) (K 134170047852280 (K 132383345962872 (K 132383344783159 (K 132383343955448 Z Z) (K 132383345184632 Z Z)) (K 134170047655416 (K 133611671047543 Z Z) Z)) (K 134170048524248 (K 134170048286648 (K 134170048057208 Z Z) Z) (K 134170050350584 (K 134170048688104 Z Z) Z))))))
noncomputable def t31 : CodeTree := (K 135544437190136 (K 135527895887335 (K 135521083502311 (K 135519439540023 (K 135518499810935 (K 135517660925175 (K 135517660753143 Z Z) (K 135518499614071 Z Z)) (K 135519439335095 (K 135519439138231 Z Z) Z)) (K 135520412848023 (K 135520412413655 (K 135520412216791 Z Z) (K 135520412618583 Z Z)) (K 135521083305447 (K 135520413060567 Z Z) Z))) (K 135522661232087 (K 135522660560119 (K 135521083936679 (K 135521083707239 Z Z) (K 135521084174279 Z Z)) (K 135522660994487 (K 135522660765047 Z Z) Z)) (K 135527895256439 (K 135524540902597 (K 135522661395943 Z Z) (K 135527895051511 Z Z)) (K 135527895723479 (K 135527895485879 Z Z) Z)))) (K 135542525455831 (K 135538331700471 (K 135538330913974 (K 135537727171798 (K 135535816396151 Z Z) (K 135538330684534 Z Z)) (K 135538331315430 (K 135538331151574 Z Z) Z)) (K 135542524783863 (K 135541451476407 (K 135538566655206 Z Z) (K 135541653204455 Z Z)) (K 135542525218231 (K 135542524988791 Z Z) Z))) (K 135543968460263 (K 135543967829367 (K 135542526668247 (K 135542525619687 Z Z) (K 135543967624439 Z Z)) (K 135543968296407 (K 135543968058807 Z Z) Z)) (K 135543969852646 (K 135543969303766 (K 135543969287415 Z Z) Z) (K 135543972728055 (K 135543972416759 Z Z) Z))))) (K 497110514586530471 (K 497103778299228343 (K 135544439885304 (K 135544438058968 (K 135544437591928 (K 135544437387000 Z Z) (K 135544437821368 Z Z)) (K 135544438607352 (K 135544438222824 Z Z) Z)) (K 135544443809272 (K 135544442949112 (K 135544442432759 Z Z) (K 135544443457016 Z Z)) (K 497099930008531063 (K 135678890429879 Z Z) Z))) (K 497107765807461015 (K 497107764867739991 (K 497103779138286135 (K 497103779138089271 Z Z) (K 497107764028879063 Z Z)) (K 497107765807264151 (K 497107764867936855 Z Z) Z)) (K 497110513646809447 (K 497110512807948519 (K 497107765807665943 Z Z) Z) (K 497110514586333607 (K 497110513647006311 Z Z) Z)))) (K 497138416338456935 (K 497138413754560631 (K 497110515559813959 (K 497110515559412167 (K 497110514586735399 Z Z) (K 497110515559609031 Z Z)) (K 497137045405848198 (K 497110515560043399 Z Z) Z)) (K 497138415667368279 (K 497138414694289719 (K 497138414694084791 Z Z) (K 497138415667163351 Z Z)) (K 497138416338252007 (K 497138415667597719 Z Z) Z))) (K 497170858743656807 (K 497170858742820983 (K 497138416338923975 (K 497138416338686375 Z Z) (K 497156702196093478 Z Z)) (K 497170858743492951 (K 497170858743255351 Z Z) Z)) (K 497193940031492407 (K 497193940031287479 (K 497182128402485927 Z Z) Z) (K 497193941675889063 (K 497193941004800407 Z Z) Z))))))
noncomputable def n4 : CodeTree := K 3491766 t0 t1
noncomputable def n5 : CodeTree := K 7890935 t2 t3
noncomputable def n3 : CodeTree := K 6424567 n4 n5
noncomputable def n7 : CodeTree := K 13692939191 t4 t5
noncomputable def n8 : CodeTree := K 21108755319 t6 t7
noncomputable def n6 : CodeTree := K 17116105720 n7 n8
noncomputable def n2 : CodeTree := K 7046695928 n3 n6
noncomputable def n11 : CodeTree := K 28828412278 t8 t9
noncomputable def n12 : CodeTree := K 29630295015 t10 t11
noncomputable def n10 : CodeTree := K 29629443064 n11 n12
noncomputable def n14 : CodeTree := K 29632129527 t12 t13
noncomputable def n15 : CodeTree := K 29634178040 t14 t15
noncomputable def n13 : CodeTree := K 29633121272 n14 n15
noncomputable def n9 : CodeTree := K 29631155159 n10 n13
noncomputable def n1 : CodeTree := K 23991921143 n2 n9
noncomputable def n19 : CodeTree := K 30910868472 t16 t17
noncomputable def n20 : CodeTree := K 32317860599 t18 t19
noncomputable def n18 : CodeTree := K 32017893879 n19 n20
noncomputable def n22 : CodeTree := K 33091562488 t20 t21
noncomputable def n23 : CodeTree := K 121364200411000 t22 t23
noncomputable def n21 : CodeTree := K 57462571044150 n22 n23
noncomputable def n17 : CodeTree := K 33086228983 n18 n21
noncomputable def n26 : CodeTree := K 121371079536600 t24 t25
noncomputable def n27 : CodeTree := K 121378091945848 t26 t27
noncomputable def n25 : CodeTree := K 121374602751960 n26 n27
noncomputable def n29 : CodeTree := K 121385843019640 t28 t29
noncomputable def n30 : CodeTree := K 134170052570872 t30 t31
noncomputable def n28 : CodeTree := K 128535051595752 n29 n30
noncomputable def n24 : CodeTree := K 121381854268534 n25 n28
noncomputable def n16 : CodeTree := K 121367857844088 n17 n24
noncomputable def certTree : CodeTree := K 29635152888 n1 n16
noncomputable def lc : Nat → Bool := staticCheckGrouped certDict basis certTree dom_127 goalM pairsG leftPlan rightPlan
def pivotCodes : List Nat := [29635152888, 23991921143, 7046695928, 6424567, 3491766, 7890935, 17116105720, 13692939191, 21108755319, 29631155159, 29629443064, 28828412278, 29630295015, 29633121272, 29632129527, 29634178040, 121367857844088, 33086228983, 32017893879, 30910868472, 32317860599, 57462571044150, 33091562488, 121364200411000, 121381854268534, 121374602751960, 121371079536600, 121378091945848, 128535051595752, 121385843019640, 134170052570872]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem an {t : CodeTree} {code : Nat} {left right : CodeTree} {f : Nat → Bool}
    (he : t = CodeTree.node code left right) (hc : f code = true)
    (hl : left.all f = true) (hr : right.all f = true) : t.all f = true := by
  rw [he]; simp only [CodeTree.all, hc, hl, hr, Bool.true_and]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem asm
    (h0 : t0.all lc = true)
    (h1 : t1.all lc = true)
    (h2 : t2.all lc = true)
    (h3 : t3.all lc = true)
    (h4 : t4.all lc = true)
    (h5 : t5.all lc = true)
    (h6 : t6.all lc = true)
    (h7 : t7.all lc = true)
    (h8 : t8.all lc = true)
    (h9 : t9.all lc = true)
    (h10 : t10.all lc = true)
    (h11 : t11.all lc = true)
    (h12 : t12.all lc = true)
    (h13 : t13.all lc = true)
    (h14 : t14.all lc = true)
    (h15 : t15.all lc = true)
    (h16 : t16.all lc = true)
    (h17 : t17.all lc = true)
    (h18 : t18.all lc = true)
    (h19 : t19.all lc = true)
    (h20 : t20.all lc = true)
    (h21 : t21.all lc = true)
    (h22 : t22.all lc = true)
    (h23 : t23.all lc = true)
    (h24 : t24.all lc = true)
    (h25 : t25.all lc = true)
    (h26 : t26.all lc = true)
    (h27 : t27.all lc = true)
    (h28 : t28.all lc = true)
    (h29 : t29.all lc = true)
    (h30 : t30.all lc = true)
    (h31 : t31.all lc = true)
    (hp : pivotCodes.all lc = true) : certTree.all lc = true := by
  exact (an (t := certTree) (f := lc) rfl (List.all_eq_true.mp hp 29635152888 (by decide +kernel)) (an (t := n1) (f := lc) rfl (List.all_eq_true.mp hp 23991921143 (by decide +kernel)) (an (t := n2) (f := lc) rfl (List.all_eq_true.mp hp 7046695928 (by decide +kernel)) (an (t := n3) (f := lc) rfl (List.all_eq_true.mp hp 6424567 (by decide +kernel)) (an (t := n4) (f := lc) rfl (List.all_eq_true.mp hp 3491766 (by decide +kernel)) h0 h1) (an (t := n5) (f := lc) rfl (List.all_eq_true.mp hp 7890935 (by decide +kernel)) h2 h3)) (an (t := n6) (f := lc) rfl (List.all_eq_true.mp hp 17116105720 (by decide +kernel)) (an (t := n7) (f := lc) rfl (List.all_eq_true.mp hp 13692939191 (by decide +kernel)) h4 h5) (an (t := n8) (f := lc) rfl (List.all_eq_true.mp hp 21108755319 (by decide +kernel)) h6 h7))) (an (t := n9) (f := lc) rfl (List.all_eq_true.mp hp 29631155159 (by decide +kernel)) (an (t := n10) (f := lc) rfl (List.all_eq_true.mp hp 29629443064 (by decide +kernel)) (an (t := n11) (f := lc) rfl (List.all_eq_true.mp hp 28828412278 (by decide +kernel)) h8 h9) (an (t := n12) (f := lc) rfl (List.all_eq_true.mp hp 29630295015 (by decide +kernel)) h10 h11)) (an (t := n13) (f := lc) rfl (List.all_eq_true.mp hp 29633121272 (by decide +kernel)) (an (t := n14) (f := lc) rfl (List.all_eq_true.mp hp 29632129527 (by decide +kernel)) h12 h13) (an (t := n15) (f := lc) rfl (List.all_eq_true.mp hp 29634178040 (by decide +kernel)) h14 h15)))) (an (t := n16) (f := lc) rfl (List.all_eq_true.mp hp 121367857844088 (by decide +kernel)) (an (t := n17) (f := lc) rfl (List.all_eq_true.mp hp 33086228983 (by decide +kernel)) (an (t := n18) (f := lc) rfl (List.all_eq_true.mp hp 32017893879 (by decide +kernel)) (an (t := n19) (f := lc) rfl (List.all_eq_true.mp hp 30910868472 (by decide +kernel)) h16 h17) (an (t := n20) (f := lc) rfl (List.all_eq_true.mp hp 32317860599 (by decide +kernel)) h18 h19)) (an (t := n21) (f := lc) rfl (List.all_eq_true.mp hp 57462571044150 (by decide +kernel)) (an (t := n22) (f := lc) rfl (List.all_eq_true.mp hp 33091562488 (by decide +kernel)) h20 h21) (an (t := n23) (f := lc) rfl (List.all_eq_true.mp hp 121364200411000 (by decide +kernel)) h22 h23))) (an (t := n24) (f := lc) rfl (List.all_eq_true.mp hp 121381854268534 (by decide +kernel)) (an (t := n25) (f := lc) rfl (List.all_eq_true.mp hp 121374602751960 (by decide +kernel)) (an (t := n26) (f := lc) rfl (List.all_eq_true.mp hp 121371079536600 (by decide +kernel)) h24 h25) (an (t := n27) (f := lc) rfl (List.all_eq_true.mp hp 121378091945848 (by decide +kernel)) h26 h27)) (an (t := n28) (f := lc) rfl (List.all_eq_true.mp hp 128535051595752 (by decide +kernel)) (an (t := n29) (f := lc) rfl (List.all_eq_true.mp hp 121385843019640 (by decide +kernel)) h28 h29) (an (t := n30) (f := lc) rfl (List.all_eq_true.mp hp 134170052570872 (by decide +kernel)) h30 h31)))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v0 : t0.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v1 : t1.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v2 : t2.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v3 : t3.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v4 : t4.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v5 : t5.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v6 : t6.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v7 : t7.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v8 : t8.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v9 : t9.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v10 : t10.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v11 : t11.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v12 : t12.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v13 : t13.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v14 : t14.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v15 : t15.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v16 : t16.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v17 : t17.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v18 : t18.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v19 : t19.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v20 : t20.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v21 : t21.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v22 : t22.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v23 : t23.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v24 : t24.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v25 : t25.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v26 : t26.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v27 : t27.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v28 : t28.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v29 : t29.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v30 : t30.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def v31 : t31.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def vp : pivotCodes.all lc = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cta : certTree.all lc = true := asm v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 vp

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem allTreeSound : ∀ code, certTree.contains code = true → CodeSound certDict basis dom_127 goalM code := by
  exact staticTreeGrouped_sound (dm := dom_127) (T := goal_127) (by decide +kernel) pairsG leftPlan rightPlan (by decide +kernel) leftPlan_ok rightPlan_ok cta

end PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7

namespace PEqualNP.Outside.V_meta_97123__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
noncomputable def rootsVerified :
 (PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certTree 9 xsM &&
  PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.staticClosed PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certDict basis PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certTree 10 xsM) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem eightImpossible (h : RunD dom_127 goalM 9 xsM) : False := by
  exact PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 9) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.1) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem nineImpossible (h : RunD dom_127 goalM 10 xsM) : False := by
  exact PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.staticClosed_sound (dict := PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certDict) (roots := basis) (tree := PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.certTree) (dm := dom_127) (goal := goalM) (k := 10) (ws := xsM)
    (fun code _ hc => PEqualNP.Outside.V_meta_97123__k11_aux.CodeReplay7.allTreeSound code hc)
    (by have hh := rootsVerified; simp only [Bool.and_eq_true] at hh; exact hh.2) h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem padFull {s : Nat} (h : RunD dom_127 goalM s xsM) : RunD dom_127 goalM (s+2) xsM := by
  change RunD dom_127 goalM (s+2) [(word64 12297829382473034410 12297829382473034410), (word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]
  change RunD dom_127 goalM s ((word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) at h
  have hinv : negD dom_127 (negD dom_127 (word64 12297829382473034410 12297829382473034410)) = (word64 12297829382473034410 12297829382473034410) := by decide +kernel
  have hstep : RunD dom_127 goalM (s+1) (negD dom_127 (word64 12297829382473034410 12297829382473034410) :: [(word64 14757395258967641292 14757395258967641292), (word64 17361641481138401520 17361641481138401520), (word64 18374966859414961920 18374966859414961920), (word64 18446462603027742720 18446462603027742720), (word64 18446744069414584320 18446744069414584320), (word64 18446744073709551615 0)]) := by
    apply Run.one false
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ 0)
    · simpa only [hinv] using (by decide +kernel : (word64 12297829382473034410 12297829382473034410) ≠ dom_127)
    · rw [hinv]; decide +kernel
    · simpa [hinv, kept] using h
  exact Run.one false (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simpa [kept] using hstep)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s+1 at hl; omega
  interval_cases s
  · exact nineImpossible (padFull (padFull h))
  · exact eightImpossible (padFull h)
  · exact nineImpossible (padFull h)
  · exact eightImpossible h
  · exact nineImpossible h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsE (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

def target (x : Fin 7 → Bool) : Bool := goal_127.testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ht7 : ∀ r : Fin 128, goal_127.testBit r.val = target (pt7 r.val) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 target t → 11 ≤ t := lower_to_circuit7 target goal_127 11 ht7 (by unfold IsConst; decide) noCircuit
end PEqualNP.Outside.V_meta_97123__k11_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_97123__k11 :
 (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_97123__k11_aux.word64 1377916076853000063 1377916076867680255).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_97123__k11_aux.word64 1377916076853000063 1377916076867680255).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_97123__k11_aux.upper, PEqualNP.Outside.V_meta_97123__k11_aux.lower⟩
