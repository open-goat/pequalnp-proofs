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
namespace PEqualNP.Outside.V_meta_127252__k11_aux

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

def dom_90 : Nat := 0x55005500000000
def goal_90 : Nat := 0x45004000000000
def roots_90 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_90
def pairsG : List (Nat × Nat) := [(36, 38), (34, 50), (52, 54), (32, 48), (34, 38), (52, 48), (34, 54), (36, 54), (32, 38), (32, 50), (52, 38), (52, 50), (34, 48), (36, 48), (32, 54), (36, 50)]
def r1sG : List Nat := [0x24, 0x22, 0x34, 0x20, 0x22, 0x34, 0x22, 0x24, 0x20, 0x20, 0x34, 0x34, 0x22, 0x24, 0x20, 0x24]
def r2sG : List Nat := [0x26, 0x32, 0x36, 0x30, 0x26, 0x30, 0x36, 0x36, 0x26, 0x32, 0x26, 0x32, 0x30, 0x30, 0x36, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x343434303030]
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe590c14fa1f74a59
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000140014000000002200220000000011001100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc24aca51052efad
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfaee45d5cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_90.map (· &&& dom_90)).sublists.all
  (rootCheck dom_90 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_90 roots_90 goal_90 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 4 := S_90.noCircuit

def dom_122 : Nat := 0x5555555500000000
def goal_122 : Nat := 0x4545444000000000
def roots_122 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_122 : Lower dom_122 roots_122 goal_122 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 34, 42)] (by decide +kernel) (by decide +kernel) low_90

def dom_227 : Nat := 0xa0a0a0a00000000
def goal_227 : Nat := 0x20a020000000000
def roots_227 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_227
def pairsG : List (Nat × Nat) := [(33, 49), (35, 51), (33, 41), (43, 41), (59, 51), (59, 57), (33, 57), (33, 51), (35, 41), (43, 51), (43, 57), (35, 49), (59, 41), (59, 49), (35, 57), (43, 49)]
def r1sG : List Nat := [0x21, 0x23, 0x21, 0x2b, 0x3b, 0x3b, 0x21, 0x21, 0x23, 0x2b, 0x2b, 0x23, 0x3b, 0x3b, 0x23, 0x2b]
def r2sG : List Nat := [0x31, 0x33, 0x29, 0x29, 0x33, 0x39, 0x39, 0x33, 0x29, 0x33, 0x39, 0x31, 0x29, 0x31, 0x39, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b292929, 0x3b3b3b292929, 0x3b3b3b313131]
def goalM : Nat := goal_227 &&& dom_227
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe582c53ab2eb2c41
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a000a0000000000808080800000000202020200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030b638ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeef3556c0292fd6d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_227 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_227 goalM u ys) : RunD dom_227 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_227 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_227.map (· &&& dom_227)).sublists.all
  (rootCheck dom_227 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_227 roots_227 goal_227 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_227

theorem low_227 : Lower dom_227 roots_227 goal_227 4 := S_227.noCircuit

def dom_277 : Nat := 0xaaaaaaaa00000000
def goal_277 : Nat := 0x20a020000000000
def roots_277 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_277 : Lower dom_277 roots_277 goal_277 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_227

def dom_365 : Nat := 0xc0c0c0c00000000
def goal_365 : Nat := 0x40c040000000000
def roots_365 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_365
def pairsG : List (Nat × Nat) := [(34, 50), (34, 42), (35, 51), (43, 42), (59, 51), (59, 58), (34, 51), (34, 58), (35, 50), (35, 42), (43, 51), (43, 58), (59, 50), (59, 42), (35, 58), (43, 50)]
def r1sG : List Nat := [0x22, 0x22, 0x23, 0x2b, 0x3b, 0x3b, 0x22, 0x22, 0x23, 0x23, 0x2b, 0x2b, 0x3b, 0x3b, 0x23, 0x2b]
def r2sG : List Nat := [0x32, 0x2a, 0x33, 0x2a, 0x33, 0x3a, 0x33, 0x3a, 0x32, 0x2a, 0x33, 0x3a, 0x32, 0x2a, 0x3a, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x3b3b3b2a2a2a, 0x3b3b3b323232]
def goalM : Nat := goal_365 &&& dom_365
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9cc900fc141c444b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c000c0000000000808080800000000404040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030bc38ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddf56aaa0454fbab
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_365 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_365 goalM u ys) : RunD dom_365 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_365 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_365.map (· &&& dom_365)).sublists.all
  (rootCheck dom_365 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_365 roots_365 goal_365 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_365

theorem low_365 : Lower dom_365 roots_365 goal_365 4 := S_365.noCircuit

def dom_423 : Nat := 0xcc00cc00000000
def goal_423 : Nat := 0x4c004000000000
def roots_423 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_423
def pairsG : List (Nat × Nat) := [(34, 50), (35, 51), (34, 38), (55, 54), (39, 38), (55, 51), (34, 54), (34, 51), (35, 50), (35, 38), (39, 54), (39, 51), (55, 50), (55, 38), (35, 54), (39, 50)]
def r1sG : List Nat := [0x22, 0x23, 0x22, 0x37, 0x27, 0x37, 0x22, 0x22, 0x23, 0x23, 0x27, 0x27, 0x37, 0x37, 0x23, 0x27]
def r2sG : List Nat := [0x32, 0x33, 0x26, 0x36, 0x26, 0x33, 0x36, 0x33, 0x32, 0x26, 0x36, 0x33, 0x32, 0x26, 0x36, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727262626, 0x373737262626, 0x373737323232]
def goalM : Nat := goal_423 &&& dom_423
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4bae933741145c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c000c0000000008800880000000044004400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028bc38ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddeb665c08a2f75d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_423 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_423 goalM u ys) : RunD dom_423 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_423 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_423.map (· &&& dom_423)).sublists.all
  (rootCheck dom_423 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_423 roots_423 goal_423 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_423

theorem low_423 : Lower dom_423 roots_423 goal_423 4 := S_423.noCircuit

def dom_454 : Nat := 0xcccccccc00000000
def goal_454 : Nat := 0x444c444000000000
def roots_454 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_454 : Lower dom_454 roots_454 goal_454 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_365

def dom_469 : Nat := 0xf0000000000
def goal_469 : Nat := 0x60000000000
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_469
def pairsG : List (Nat × Nat) := [(40, 42), (40, 41), (43, 41), (43, 42)]
def r1sG : List Nat := [0x28, 0x28, 0x2b, 0x2b]
def r2sG : List Nat := [0x2a, 0x29, 0x29, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b292929, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_469 &&& dom_469
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6e66c9e217cb0d9700411702
  | 3, 0 => 0xeb629f716e66c9e217cb0d97
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0x383388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000a00000000005000000000030000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_469 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_469 == dom_469) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_469 goalM u ys) : RunD dom_469 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_469 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_469.map (· &&& dom_469)).sublists.all
  (rootCheck dom_469 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_469 roots_469 goal_469 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_469

theorem low_469 : Lower dom_469 roots_469 goal_469 4 := S_469.noCircuit

def dom_484 : Nat := 0xf000f0000000000
def goal_484 : Nat := 0x700060000000000
def roots_484 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_484 : Lower dom_484 roots_484 goal_484 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf00000000000000, 40, 56)] (by decide +kernel) (by decide +kernel) low_469

def dom_495 : Nat := 0xf0f00000000
def goal_495 : Nat := 0x60000000000
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_495 : Lower dom_495 roots_495 goal_495 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_469

def dom_507 : Nat := 0xf0f0f0f00000000
def goal_507 : Nat := 0x70f060000000000
def roots_507 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_507 : Lower dom_507 roots_507 goal_507 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_484

def dom_508 : Nat := 0xf0f0f0f00000000
def goal_508 : Nat := 0x70f060000000000
def roots_508 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_508
def pairsG : List (Nat × Nat) := [(33, 49), (34, 50), (34, 42), (32, 48), (35, 51), (40, 42), (40, 56), (33, 41), (40, 41), (43, 41), (43, 42), (59, 51), (59, 57), (59, 58), (32, 49), (40, 58), (34, 51), (33, 57), (40, 57), (32, 56), (33, 51), (32, 42), (32, 41), (32, 50), (34, 58), (35, 41), (35, 50), (33, 48), (35, 42), (40, 48), (43, 51), (43, 57), (34, 48), (35, 49), (43, 58), (59, 41), (59, 50), (59, 56), (59, 42), (59, 49), (32, 58), (32, 57), (32, 51), (40, 49), (34, 41), (34, 56), (33, 56), (35, 57), (33, 42), (35, 58), (33, 50), (34, 49), (40, 50), (43, 50), (43, 56), (35, 48), (43, 49), (59, 48), (33, 58), (40, 51), (34, 57), (35, 56), (43, 48)]
def r1sG : List Nat := [0x21, 0x22, 0x22, 0x20, 0x23, 0x28, 0x28, 0x21, 0x28, 0x2b, 0x2b, 0x3b, 0x3b, 0x3b, 0x20, 0x28, 0x22, 0x21, 0x28, 0x20, 0x21, 0x20, 0x20, 0x20, 0x22, 0x23, 0x23, 0x21, 0x23, 0x28, 0x2b, 0x2b, 0x22, 0x23, 0x2b, 0x3b, 0x3b, 0x3b, 0x3b, 0x3b, 0x20, 0x20, 0x20, 0x28, 0x22, 0x22, 0x21, 0x23, 0x21, 0x23, 0x21, 0x22, 0x28, 0x2b, 0x2b, 0x23, 0x2b, 0x3b, 0x21, 0x28, 0x22, 0x23, 0x2b]
def r2sG : List Nat := [0x31, 0x32, 0x2a, 0x30, 0x33, 0x2a, 0x38, 0x29, 0x29, 0x29, 0x2a, 0x33, 0x39, 0x3a, 0x31, 0x3a, 0x33, 0x39, 0x39, 0x38, 0x33, 0x2a, 0x29, 0x32, 0x3a, 0x29, 0x32, 0x30, 0x2a, 0x30, 0x33, 0x39, 0x30, 0x31, 0x3a, 0x29, 0x32, 0x38, 0x2a, 0x31, 0x3a, 0x39, 0x33, 0x31, 0x29, 0x38, 0x38, 0x39, 0x2a, 0x3a, 0x32, 0x31, 0x32, 0x32, 0x38, 0x30, 0x31, 0x30, 0x3a, 0x33, 0x39, 0x38, 0x30]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x2b2b2b292929, 0x3b3b3b292929, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_508 &&& dom_508
def NN : Nat → Nat
  | 3 => 2
  | 4 => 13
  | 5 => 18
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6012951059691d44
  | 4, 0 => 0xef7070fec51121e9b9de3da49a69aeda86592b1d79c2a2425eb906c54d2e5235266a1b282382eb51169363f00e6b67d70cc91cfc
  | 5, 0 => 0xe5b82e81c49380e99a69aeda90b16c5d72cf0b17700a5fc564d77b804cbb8bc14cb0b135430349443cd9f9fd3a5b20a93a414fa539a439de37e1190b151129e0068772e50068fe2a
  | 6, 0 => 0x96cfe11890b16c5d1b2f9e9b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x28811c1a63
  | 4, 0 => 0x7904044882047ac60483c82482902481041483c6247a8804a3d64483dc64a3d22483ca2493d024
  | 5, 0 => 0x41e412020f48920f5248a0824414041eb1a460f59160f5a88b183d69583d4912ce0f4895eb4880b07b1645041e81241e920960f5a4eb07a4e25
  | 5, 1 => 0xf4880905a4415
  | 6, 0 => 0x20f5a50107a44907ad245
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f0000000000e0e0e0e00000000e000e0000000000d0d0d0d00000000c0c0c0c00000000c000c0000000000a0a0a0a00000000a000a000000000080808080000000070707070000000050f050f0000000050505050000000050005000000000030303030000000000f000f000000000000f0f00000000
  | 1 => 0xf0f0c0000000000f0f0a0a00000000f0f0a0000000000f0f050500000000f0f000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x96e011f9c0097ec1dfbfc3ff7c4cfa5e1b0007e60001f007bfabffff7edff7ee7d561ffae027c2d0d8003f30000f8033f3e07f6f091f48c36000fcc0003e00c7c501fdac007c207075fc04a7ff07bde4fff819fffe0ff98183f0121edc16e10201000400902c030553c00a3fb07a5a47fb818ffda04ffdffff07ffffc7ff
  | 1 => 0x436000fcc0003e00cfcf81fdbc247d230d8003f30000f800d0c1ffc90f6fcb7020000f800003800
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6887e6d926dd6fc874fe7f7b5fdffedca01c9a649b35bd26ef765757db9ac7e186e0aa8ab63586c100c051044829090c844f45612badc890009208824613801000080080221021dfffeffeffbbdfbf7ffb6fbbedcf63fe6f761753da8a46e4886c2c8225148c9cf23eaaea9394f265de0649b648a40d80011048126007a4
  | 1 => 0x7fffeff7fdbffc7ffffdff7fdfbff7b7fffbfeffbf7fef6fffff7fbfedffe3ffffeefb7ed9ff85b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe104a10481046104610361022103210200040003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 21 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 0 = true)
def wireS (i : Nat) := if i < 21 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 21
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xebd6a33ce5b82e8196cfe11890b16c5d7628d480700a5fc56dc9396964d77b8056da6f4e4f9aca4e4d12007946562c0844306ee84281701b3dff8dc637e1190b28fe27a6173a0c730dded63f07c06184
  | 5, 0 => 0xebd6a33ce9373903df7ef686d3d9500ecdbadb53ac8b0ad6a66c961b9ecef91198b0845696cfe1188008f9347b01a4dc7650b6b77628d48074e3302155c56c9c4fa6f7e14edfb33d4bf396e34a31d7e145d52228452770c042f86eb8407995643f08fc053dff8dc6391f0bde330097232febf761217105241b2f9e9b17b8c2a7119a4dec
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc849b725550757a70727
  | 5, 0 => 0x300270128453228385207223721116038
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_227 roots_227 4 s ws hint
  | 1 => checkCutEntry dom_365 roots_365 4 s ws hint
  | 2 => checkCutEntry dom_484 roots_484 5 s ws hint
  | 3 => checkCutEntry dom_495 roots_495 5 s ws hint
  | 4 => checkCutEntry dom_507 roots_507 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_508 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_484 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_495 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_508 == dom_508) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_508 goalM u ys) : RunD dom_508 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_508 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_508.map (· &&& dom_508)).sublists.all
  (rootCheck dom_508 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_508 roots_508 goal_508 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_508

theorem low_508 : Lower dom_508 roots_508 goal_508 7 := S_508.noCircuit

def dom_583 : Nat := 0xff000000000000
def goal_583 : Nat := 0x4f000000000000
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_583
def pairsG : List (Nat × Nat) := [(52, 54), (53, 49), (55, 54), (55, 51), (52, 48), (53, 51), (53, 54), (52, 50), (52, 49), (55, 49), (55, 50), (53, 48), (52, 51), (53, 50), (55, 48)]
def r1sG : List Nat := [0x34, 0x35, 0x37, 0x37, 0x34, 0x35, 0x35, 0x34, 0x34, 0x37, 0x37, 0x35, 0x34, 0x35, 0x37]
def r2sG : List Nat := [0x36, 0x31, 0x36, 0x33, 0x30, 0x33, 0x36, 0x32, 0x31, 0x31, 0x32, 0x30, 0x33, 0x32, 0x30]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x343434303030, 0x353535303030, 0x373737303030]
def goalM : Nat := goal_583 &&& dom_583
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x302e61fc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000cc000000000000aa000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe3066e6e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x115a76932a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_583 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_583 goalM u ys) : RunD dom_583 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_583 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_583.map (· &&& dom_583)).sublists.all
  (rootCheck dom_583 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_583 roots_583 goal_583 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_583

theorem low_583 : Lower dom_583 roots_583 goal_583 4 := S_583.noCircuit

def dom_589 : Nat := 0xff00ff00000000
def goal_589 : Nat := 0x4f004000000000
def roots_589 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_589 : Lower dom_589 roots_589 goal_589 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_90

def dom_590 : Nat := 0xff00ff00000000
def goal_590 : Nat := 0x4f004000000000
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_590
def pairsG : List (Nat × Nat) := [(33, 49), (36, 38), (34, 50), (52, 54), (32, 48), (35, 51), (34, 38), (53, 49), (55, 54), (39, 38), (55, 51), (52, 48), (32, 49), (34, 54), (34, 51), (36, 54), (32, 38), (33, 51), (32, 50), (37, 38), (35, 50), (53, 51), (52, 38), (35, 38), (33, 48), (53, 54), (52, 50), (37, 49), (52, 49), (34, 48), (39, 54), (35, 49), (39, 51), (36, 48), (55, 49), (55, 50), (53, 48), (55, 38), (32, 51), (32, 54), (52, 51), (37, 51), (35, 54), (37, 54), (36, 50), (33, 38), (36, 49), (33, 50), (34, 49), (53, 38), (53, 50), (39, 49), (35, 48), (39, 50), (37, 48), (55, 48), (36, 51), (33, 54), (37, 50), (39, 48)]
def r1sG : List Nat := [0x21, 0x24, 0x22, 0x34, 0x20, 0x23, 0x22, 0x35, 0x37, 0x27, 0x37, 0x34, 0x20, 0x22, 0x22, 0x24, 0x20, 0x21, 0x20, 0x25, 0x23, 0x35, 0x34, 0x23, 0x21, 0x35, 0x34, 0x25, 0x34, 0x22, 0x27, 0x23, 0x27, 0x24, 0x37, 0x37, 0x35, 0x37, 0x20, 0x20, 0x34, 0x25, 0x23, 0x25, 0x24, 0x21, 0x24, 0x21, 0x22, 0x35, 0x35, 0x27, 0x23, 0x27, 0x25, 0x37, 0x24, 0x21, 0x25, 0x27]
def r2sG : List Nat := [0x31, 0x26, 0x32, 0x36, 0x30, 0x33, 0x26, 0x31, 0x36, 0x26, 0x33, 0x30, 0x31, 0x36, 0x33, 0x36, 0x26, 0x33, 0x32, 0x26, 0x32, 0x33, 0x26, 0x26, 0x30, 0x36, 0x32, 0x31, 0x31, 0x30, 0x36, 0x31, 0x33, 0x30, 0x31, 0x32, 0x30, 0x26, 0x33, 0x36, 0x33, 0x33, 0x36, 0x36, 0x32, 0x26, 0x31, 0x32, 0x31, 0x26, 0x32, 0x31, 0x30, 0x32, 0x30, 0x30, 0x33, 0x36, 0x32, 0x30]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x272727262626, 0x373737262626, 0x343434303030]
def goalM : Nat := goal_590 &&& dom_590
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe772d40988c475fb
  | 5, 0 => 0x27e14a88
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xb114ac84
  | 5, 0 => 0xb194
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff000000000000f000f000000000cc00cc00000000c000c000000000aa00aa000000000f000f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x86013c16600d88dee5b3f5e688f8a8b9042de09067648a8002d40000700efeae3dcbba07a1211a4c0a1977075
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffddfdfff36fdbd2022ca042c9a34a726bfe946ffe76e2022ca042c9a34a1094345982254a1dfdd35fbd365cb5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 3 => 1
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xca19c1de
  | 4, 0 => 0xacd13989933bdb528a47ac9172fa7f4461dd6c034f49458e27e14a88003df1a7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x810e
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 4 s ws hint
  | 1 => checkCutEntry dom_423 roots_423 4 s ws hint
  | 2 => checkCutEntry dom_583 roots_583 4 s ws hint
  | 3 => checkCutEntry dom_589 roots_589 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_590 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_423 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_583 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_589 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_590 goalM u ys) : RunD dom_590 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_590 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) := ((roots_590.map (· &&& dom_590)).sublists.all
  (rootCheck dom_590 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_590 roots_590 goal_590 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_590

theorem low_590 : Lower dom_590 roots_590 goal_590 6 := S_590.noCircuit

def dom_603 : Nat := 0xff0000000000
def goal_603 : Nat := 0x460000000000
def roots_603 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_603 : Lower dom_603 roots_603 goal_603 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf00000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_469

def dom_611 : Nat := 0xff00000000000000
def goal_611 : Nat := 0x4700000000000000
def roots_611 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_611
def pairsG : List (Nat × Nat) := [(60, 62), (60, 56), (63, 62), (59, 57), (59, 58), (61, 57), (61, 62), (60, 58), (59, 62), (60, 57), (63, 57), (61, 56), (63, 58), (59, 56), (61, 58), (63, 56)]
def r1sG : List Nat := [0x3c, 0x3c, 0x3f, 0x3b, 0x3b, 0x3d, 0x3d, 0x3c, 0x3b, 0x3c, 0x3f, 0x3d, 0x3f, 0x3b, 0x3d, 0x3f]
def r2sG : List Nat := [0x3e, 0x38, 0x3e, 0x39, 0x3a, 0x39, 0x3e, 0x3a, 0x3e, 0x39, 0x39, 0x38, 0x3a, 0x38, 0x3a, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b383838, 0x3c3c3c383838, 0x3d3d3d383838]
def goalM : Nat := goal_611 &&& dom_611
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfce57dbaf734c51dc4e7f29b8ea747c64ee3d29324a0b88f
  | 4, 0 => 0xf734c51d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547ac3b01e84fd87ab3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc00000000000000f000000000000000cc00000000000000aa000000000000008800000000000000550000000000000033000000000000000f00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdee7b51cfd7cb51c02834ae32118
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x51d5014551d506280000f9d7ae2afeba
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 8 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 0 = true)
def wireS (i : Nat) := if i < 8 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 8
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_611 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_611 goalM u ys) : RunD dom_611 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_611 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_611.map (· &&& dom_611)).sublists.all
  (rootCheck dom_611 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_611 roots_611 goal_611 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_611

theorem low_611 : Lower dom_611 roots_611 goal_611 5 := S_611.noCircuit

def dom_621 : Nat := 0xff00ff0000000000
def goal_621 : Nat := 0x4700460000000000
def roots_621 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_621 : Lower dom_621 roots_621 goal_621 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_484

def dom_622 : Nat := 0xff00ff0000000000
def goal_622 : Nat := 0x4700460000000000
def roots_622 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_622
def pairsG : List (Nat × Nat) := [(44, 46), (40, 42), (60, 62), (40, 56), (40, 41), (43, 41), (60, 56), (45, 41), (43, 42), (63, 62), (47, 46), (59, 57), (59, 58), (61, 57), (40, 58), (40, 57), (44, 62), (40, 46), (43, 46), (44, 42), (44, 56), (45, 46), (44, 41), (60, 46), (47, 62), (43, 57), (61, 62), (60, 58), (45, 57), (43, 58), (59, 62), (60, 57), (59, 41), (63, 57), (61, 56), (61, 41), (63, 58), (59, 56), (59, 42), (47, 41), (63, 46), (47, 42), (40, 62), (45, 62), (44, 58), (44, 57), (43, 62), (47, 57), (45, 56), (59, 46), (60, 42), (45, 42), (43, 56), (47, 58), (61, 46), (60, 41), (61, 58), (63, 41), (63, 56), (63, 42), (45, 58), (61, 42), (47, 56)]
def r1sG : List Nat := [0x2c, 0x28, 0x3c, 0x28, 0x28, 0x2b, 0x3c, 0x2d, 0x2b, 0x3f, 0x2f, 0x3b, 0x3b, 0x3d, 0x28, 0x28, 0x2c, 0x28, 0x2b, 0x2c, 0x2c, 0x2d, 0x2c, 0x3c, 0x2f, 0x2b, 0x3d, 0x3c, 0x2d, 0x2b, 0x3b, 0x3c, 0x3b, 0x3f, 0x3d, 0x3d, 0x3f, 0x3b, 0x3b, 0x2f, 0x3f, 0x2f, 0x28, 0x2d, 0x2c, 0x2c, 0x2b, 0x2f, 0x2d, 0x3b, 0x3c, 0x2d, 0x2b, 0x2f, 0x3d, 0x3c, 0x3d, 0x3f, 0x3f, 0x3f, 0x2d, 0x3d, 0x2f]
def r2sG : List Nat := [0x2e, 0x2a, 0x3e, 0x38, 0x29, 0x29, 0x38, 0x29, 0x2a, 0x3e, 0x2e, 0x39, 0x3a, 0x39, 0x3a, 0x39, 0x3e, 0x2e, 0x2e, 0x2a, 0x38, 0x2e, 0x29, 0x2e, 0x3e, 0x39, 0x3e, 0x3a, 0x39, 0x3a, 0x3e, 0x39, 0x29, 0x39, 0x38, 0x29, 0x3a, 0x38, 0x2a, 0x29, 0x2e, 0x2a, 0x3e, 0x3e, 0x3a, 0x39, 0x3e, 0x39, 0x38, 0x2e, 0x2a, 0x2a, 0x38, 0x3a, 0x2e, 0x29, 0x3a, 0x29, 0x38, 0x2a, 0x3a, 0x2a, 0x38]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x2b2b2b292929, 0x2d2d2d292929, 0x2f2f2f292929]
def goalM : Nat := goal_622 &&& dom_622
def NN : Nat → Nat
  | 4 => 30
  | 5 => 20
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf85ce1cfd8a63630c9b535e1c8f99553c7217e68c1ee1727c04209c0b9c2f26ea9cf4e999eb33cd07309a90d6e4d8d0c6e1b1d1d6cd55e426bb9d59368d01cd96675013255949929517adc1d4e23c5ca394ef21d36ffb88e24613e2822178fa11f44168c19ebaebf1471781e136c976d0f2677da00306ac1
  | 5, 0 => 0xe9263eead8a39b08b9e1af15b9c2f26eb81dfce5aee1136673bc8b8e71b1366a6ed440426c8a91bb5ee47a38599979f453796a91344f23d716498d95152a9b43136c976d0ab50bda08c875c80435f488
  | 6, 0 => 0x5f9d9d5d0435f488
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xbb5414c59aa48b5494bd5ac46a8e24bd94648b54849c5aa4bd9854ba8a24d59aa4b35404cc5454bd9aa4c45454ba8a34
  | 4, 1 => 0xb354748b9aa4bc9ac4bd9454bb5814c354248a8a04bc5454bda0c48a8e546a8404bc9aa4cd9aa48a8a44
  | 5, 0 => 0xbd22d52de2d6156f16b14b78bdac505ecd6202ed5090198b5480c45aa4bc5aa2ade306b16f17b54a0bc585405ecd52022d5012f68b54a0bc5aa4
  | 5, 1 => 0x45aa3a5e2d5196f16b16a0bc5454
  | 6, 0 => 0xbc5ac4bc5aa4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xdd00dd0000000000dd00cc0000000000cc00cc0000000000aa00aa00000000008800880000000000550055000000000055005000000000005500440000000000550000000000000044004400000000003300330000000000330000000000000030003000000000000f000f000000000003000300000000000000ff0000000000
  | 1 => 0xff00fc0000000000ff00f00000000000ff00cc0000000000ff00000000000000fc00fc0000000000f800f80000000000f500f50000000000f500f00000000000f400f40000000000f000f00000000000ee00ee0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d6defe7d7bfbeff3adb0fcfae107d9271961f9b1820f907f7bcbff77243fa09c6587e6c6083e400210d002236f017c0421800446c80228084000088800044010800011100008800000000000000018e69e064e7df06fa1c4000c8c802044639a701939f2418a00491185881b64e800002000001600d5039fe80337fc5bb
  | 1 => 0x1ffffeffffff4ff97ff7ddffeefc9f62eff6c3ffef843f645f8c02ff99007489ffffeffffff4ff97ffffdfffffe9ff2ffedbf9e9dfbe6dfffdb773d3bf24d8bffb6ee7a77e49b17ff6ddcf4efc9362ff7bcbff77243fa0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfafebee8db7eae9ff5fd7dd1b6fd5d3dcb72fa836d7ab838280a08b9240a8b00000000000000001f5fd7dd1b6fd5d3eab9ae9a36dbab26fd7f5f746dbf574faa62b868da22a498e5b97d41b6bd5c1e348d057c928547c4411a0269210a8480000000000000001fef6cbfee963e7ea348d057c928547c2ace03c900ee05b3
  | 1 => 0x1f5fffddbfefffd3eab9fe9b7fdbff26fd7fff76ffbfff4faa63f86dfe23f498e5b97d41b6bd5c1c021268022d38302fd7f5f746dbf574faae6ba68db6eac9ae5b97d41b6bd5c1c021268022d38302bbeeffdbffefffb7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x491010e1030a10306103061020610106100041020210302102021010210000003000020000100000
  | 1 => 0x8d1034d1034910349102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 27 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 0 = true)
def wireS (i : Nat) := if i < 27 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 27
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 48
  | 5 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbc4f415f6c4277be9263eead6f87ffbc83d0717c7f23a90c739176bc437c5aec193aaafba4c230db748605cb73ed41bb50122c9b09f03f4a60b15b07d7f38767aabbf6178e2ab0e755357946fd920f36ed440426c8a91bb6a8e20af6861e30d664d3cf2661cb4af612928325f9d9d5d5ee47a385ba512cf5b981396599979f4572c9cea4d9ee3e54aa36cdb49cb601a448de7bf358d3a101ba9b2951b3d4fae152a9b431384f9db12b00931100d73a70d22dbfc0ab50bda0435f488003d69fa
  | 5, 0 => 0xdc423661d9957eb1d29af562c7f23a90c7216488bfe92a11bd4e18ebba9e29cdba4c230db50122c99fe1defb99e987d880da8d8c6d0b5ca26bb9bbb3661cb4af64301e9d61e6701661532be05f9d9d5d4a2aeec33e81df03381f954e32f384d11b50d2e61605d2a20c06acc905eb830b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x320a5534905cca691809819e9891622b8a320526110860895061026294e5
  | 5, 0 => 0x98000980600820284a1010032908000444
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_484 roots_484 5 s ws hint
  | 1 => checkCutEntry dom_603 roots_603 5 s ws hint
  | 2 => checkCutEntry dom_611 roots_611 5 s ws hint
  | 3 => checkCutEntry dom_621 roots_621 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_622 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_484 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_603 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_611 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_621 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_622 goalM u ys) : RunD dom_622 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_622 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 0 = true)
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
def RootG (s : Nat) := ((roots_622.map (· &&& dom_622)).sublists.all
  (rootCheck dom_622 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_622 roots_622 goal_622 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_622

theorem low_622 : Lower dom_622 roots_622 goal_622 7 := S_622.noCircuit

def dom_632 : Nat := 0xffff00000000
def goal_632 : Nat := 0x464000000000
def roots_632 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_632 : Lower dom_632 roots_632 goal_632 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_495

def dom_633 : Nat := 0xffff00000000
def goal_633 : Nat := 0x464000000000
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_633
def pairsG : List (Nat × Nat) := [(36, 38), (34, 42), (34, 38), (44, 46), (40, 42), (33, 41), (40, 41), (43, 41), (45, 41), (43, 42), (47, 46), (39, 38), (34, 46), (36, 46), (32, 38), (32, 42), (32, 41), (40, 46), (43, 46), (37, 38), (44, 42), (35, 41), (44, 38), (35, 38), (45, 46), (37, 41), (35, 42), (44, 41), (39, 46), (47, 41), (47, 38), (47, 42), (32, 46), (35, 46), (36, 42), (34, 41), (37, 46), (36, 41), (33, 38), (33, 42), (40, 38), (45, 38), (45, 42), (43, 38), (39, 41), (39, 42), (33, 46), (37, 42)]
def r1sG : List Nat := [0x24, 0x22, 0x22, 0x2c, 0x28, 0x21, 0x28, 0x2b, 0x2d, 0x2b, 0x2f, 0x27, 0x22, 0x24, 0x20, 0x20, 0x20, 0x28, 0x2b, 0x25, 0x2c, 0x23, 0x2c, 0x23, 0x2d, 0x25, 0x23, 0x2c, 0x27, 0x2f, 0x2f, 0x2f, 0x20, 0x23, 0x24, 0x22, 0x25, 0x24, 0x21, 0x21, 0x28, 0x2d, 0x2d, 0x2b, 0x27, 0x27, 0x21, 0x25]
def r2sG : List Nat := [0x26, 0x2a, 0x26, 0x2e, 0x2a, 0x29, 0x29, 0x29, 0x29, 0x2a, 0x2e, 0x26, 0x2e, 0x2e, 0x26, 0x2a, 0x29, 0x2e, 0x2e, 0x26, 0x2a, 0x29, 0x26, 0x26, 0x2e, 0x29, 0x2a, 0x29, 0x2e, 0x29, 0x26, 0x2a, 0x2e, 0x2e, 0x2a, 0x29, 0x2e, 0x29, 0x26, 0x2a, 0x26, 0x26, 0x2a, 0x26, 0x29, 0x2a, 0x2e, 0x2a]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x272727262626, 0x2f2f2f262626, 0x2b2b2b292929]
def goalM : Nat := goal_633 &&& dom_633
def NN : Nat → Nat
  | 4 => 20
  | 5 => 32
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4b12ebdf09eac7beba02f75dd3c3918d887e34ccdd85ebfb08f8cd0a3b62519a35467ae9f15e9f094ad86899457989e870df9f37251a3c0713a836a5eef305d45742e7d2878650b160a8fe3055b02ae
  | 5, 0 => 0xf3941836e92f4d54e82b4fe3d12fce34c5650227c168fa17bef4bd9cb9c4e765ac7a4763aad1f9d7a35467aea292daf3a00a3ff196fe99a983e64d807cf693517881d12f6ae2449969de47285946f5f94c0bd0d740a7b4e13ff1c87e3fb602d23b77deaa32e9219c25adfc7a21bd373621a1706920dfe3ae19f1ec930e3580ba
  | 6, 0 => 0xca58d9924c0bd0d725adfc7a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x731464b49a84bb8a24b39634b38a24514204bd5454731484bc5454b49454b14414b41454b51454714404731454bc5484
  | 4, 1 => 0x7b9454b49484731024b41484
  | 5, 0 => 0xb55ca2ada2e5156ce518aa0bb9454059ca2a59ca28d6ce51cab6735485b394512ddca4156ce520ab6728a45059c81259cb5214165142969b9455
  | 5, 1 => 0xb29050ada2e5216ce520ca0728a04b39a832d9cd5156ce5206b6729025b39492ab94828141671449672d455b394822d9cd4096ce6a8cb6720a25
  | 6, 0 => 0x2ce521016728a96729055
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0ff00000000f0f000000000eeee00000000ee0000000000dddd00000000cccc00000000cc0000000000aaaa00000000aa00000000008888000000005555000000005500000000004444000000003333000000000f0f0000000000ff00000000
  | 1 => 0xfff000000000ff0000000000fcfc00000000fcf000000000fafa00000000f8f800000000f5f500000000f5f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf6fffff9fd2fb634fb582d09fedaf7ac1fa60e00e1040780392ffcf7fedf380af4a41e860800e0040680fed2f7ac0fa00e00e10407803802f4a40e80012d0853f05f010008520058000800001006c7f50b5be17949cb04a7d2f6f0ff16a9f827
  | 1 => 0xbf34fb5e2fd90f00e95607d8be3efffc3f8fbe34fb5c2f89fef6fffc2fa9be36fffc2f89b73dfb5bfd5fb734fb5a2d59
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b5351ce7c0d4b5351ce7c0dfffffffffffff4bfbf37b7faefd7d5defe1fefd7d5defe1fe4979516b61a10282a2101e010282a2101e0000000000000efd7d5defe1fe4979516b61aefd7d5defe1f10282a2101e0b4acae3183f20b4040c84805
  | 1 => 0xfffffffffffff4bfbf37b7faefd7d5defe1fefd7d5defe1f5b7b7bef7ded4b5351ce7c0defd7d5defe1fefd7d5defe1f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d1020e1020a102061020610106100021020210102100000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 24 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 24 0 = true)
def wireS (i : Nat) := if i < 24 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 24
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 4 => 23
  | 5 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf903e4b0ef878c25df49f36fd793feb4d12fce34ca58d992c67bb4d4b78fd416b4df9301a6c56dc6a1002c09983ef54e8983cf3d7ab6dbf55d96fc2a5946f5f94f7cd6ef4c0bd0d72edc958b272d11b521a1706919f1ec931150bc10
  | 5, 0 => 0xfc342bc3f6ced9eaeca16ad2e8408fffe7c32188e4629486d793feb4ca58d992c0cabd24be3ed139b7009e1a9cab1d889b641ebc983ef54e8c828975894e65167a81347e6aee738d697618cd668d98ba62af9d414f7cd6ef3f17c5df38b3955f2ac7501e1af8264319b127770b015c5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x163b423367494403a563834
  | 5, 0 => 0x3043140241133000014011041003
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_495 roots_495 5 s ws hint
  | 1 => checkCutEntry dom_603 roots_603 5 s ws hint
  | 2 => checkCutEntry dom_632 roots_632 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_633 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_495 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_603 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_632 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_633 goalM u ys) : RunD dom_633 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_633 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_633.map (· &&& dom_633)).sublists.all
  (rootCheck dom_633 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_633 roots_633 goal_633 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_633

theorem low_633 : Lower dom_633 roots_633 goal_633 7 := S_633.noCircuit

def dom_649 : Nat := 0xffff000000000000
def goal_649 : Nat := 0x474f000000000000
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_649 : Lower dom_649 roots_649 goal_649 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 51, 59)] (by decide +kernel) (by decide +kernel) low_611

def dom_658 : Nat := 0xffffffff00000000
def goal_658 : Nat := 0x474f464000000000
def roots_658 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_658 : Lower dom_658 roots_658 goal_658 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_508

def dom_659 : Nat := 0xffffffff00000000
def goal_659 : Nat := 0x474f464000000000
def roots_659 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_659
def pairsG : List (Nat × Nat) := [(33, 49), (36, 38), (34, 50), (34, 42), (52, 54), (32, 48), (35, 51), (34, 38), (44, 46), (40, 42), (60, 62), (40, 56), (33, 41), (40, 41), (43, 41), (60, 56), (45, 41), (43, 42), (63, 62), (59, 51), (53, 49), (47, 46), (59, 57), (55, 54), (39, 38), (59, 58), (61, 57), (55, 51), (52, 48), (32, 49), (34, 54), (34, 46), (40, 58), (34, 51), (33, 57), (36, 54), (36, 46), (40, 57), (52, 62), (32, 38), (32, 56), (44, 62), (33, 51), (32, 42), (32, 41), (32, 50), (40, 46), (34, 58), (43, 46), (37, 38), (44, 42), (35, 41), (35, 50), (44, 38), (44, 56), (53, 51), (52, 56), (52, 38), (60, 54), (35, 38), (45, 46), (33, 48), (37, 41), (35, 42), (55, 62), (40, 48), (53, 54), (43, 51), (52, 50), (44, 41), (60, 46), (47, 62), (43, 57), (39, 46), (37, 49), (52, 49), (61, 62), (34, 48), (60, 58), (39, 54), (45, 57), (35, 49), (53, 57), (43, 58), (39, 51), (59, 62), (36, 48), (60, 57), (59, 41), (59, 50), (63, 57), (61, 56), (55, 49), (61, 41), (63, 58), (59, 56), (59, 42), (61, 49), (55, 50), (47, 41), (63, 46), (63, 54), (47, 38), (59, 49), (53, 48), (55, 38), (47, 42), (60, 48), (63, 51), (32, 58), (40, 62), (32, 57), (36, 62), (32, 51), (34, 62), (32, 46), (32, 54), (35, 46), (36, 42), (52, 51), (37, 51), (36, 56), (40, 49), (35, 54), (34, 41), (37, 46), (44, 54), (34, 56)]
def r1sG : List Nat := [0x21, 0x24, 0x22, 0x22, 0x34, 0x20, 0x23, 0x22, 0x2c, 0x28, 0x3c, 0x28, 0x21, 0x28, 0x2b, 0x3c, 0x2d, 0x2b, 0x3f, 0x3b, 0x35, 0x2f, 0x3b, 0x37, 0x27, 0x3b, 0x3d, 0x37, 0x34, 0x20, 0x22, 0x22, 0x28, 0x22, 0x21, 0x24, 0x24, 0x28, 0x34, 0x20, 0x20, 0x2c, 0x21, 0x20, 0x20, 0x20, 0x28, 0x22, 0x2b, 0x25, 0x2c, 0x23, 0x23, 0x2c, 0x2c, 0x35, 0x34, 0x34, 0x3c, 0x23, 0x2d, 0x21, 0x25, 0x23, 0x37, 0x28, 0x35, 0x2b, 0x34, 0x2c, 0x3c, 0x2f, 0x2b, 0x27, 0x25, 0x34, 0x3d, 0x22, 0x3c, 0x27, 0x2d, 0x23, 0x35, 0x2b, 0x27, 0x3b, 0x24, 0x3c, 0x3b, 0x3b, 0x3f, 0x3d, 0x37, 0x3d, 0x3f, 0x3b, 0x3b, 0x3d, 0x37, 0x2f, 0x3f, 0x3f, 0x2f, 0x3b, 0x35, 0x37, 0x2f, 0x3c, 0x3f, 0x20, 0x28, 0x20, 0x24, 0x20, 0x22, 0x20, 0x20, 0x23, 0x24, 0x34, 0x25, 0x24, 0x28, 0x23, 0x22, 0x25, 0x2c, 0x22]
def r2sG : List Nat := [0x31, 0x26, 0x32, 0x2a, 0x36, 0x30, 0x33, 0x26, 0x2e, 0x2a, 0x3e, 0x38, 0x29, 0x29, 0x29, 0x38, 0x29, 0x2a, 0x3e, 0x33, 0x31, 0x2e, 0x39, 0x36, 0x26, 0x3a, 0x39, 0x33, 0x30, 0x31, 0x36, 0x2e, 0x3a, 0x33, 0x39, 0x36, 0x2e, 0x39, 0x3e, 0x26, 0x38, 0x3e, 0x33, 0x2a, 0x29, 0x32, 0x2e, 0x3a, 0x2e, 0x26, 0x2a, 0x29, 0x32, 0x26, 0x38, 0x33, 0x38, 0x26, 0x36, 0x26, 0x2e, 0x30, 0x29, 0x2a, 0x3e, 0x30, 0x36, 0x33, 0x32, 0x29, 0x2e, 0x3e, 0x39, 0x2e, 0x31, 0x31, 0x3e, 0x30, 0x3a, 0x36, 0x39, 0x31, 0x39, 0x3a, 0x33, 0x3e, 0x30, 0x39, 0x29, 0x32, 0x39, 0x38, 0x31, 0x29, 0x3a, 0x38, 0x2a, 0x31, 0x32, 0x29, 0x2e, 0x36, 0x26, 0x31, 0x30, 0x26, 0x2a, 0x30, 0x33, 0x3a, 0x3e, 0x39, 0x3e, 0x33, 0x3e, 0x2e, 0x36, 0x2e, 0x2a, 0x33, 0x33, 0x38, 0x31, 0x36, 0x29, 0x2e, 0x36, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x272727262626, 0x2f2f2f262626, 0x373737262626]
def goalM : Nat := goal_659 &&& dom_659
def NN : Nat → Nat
  | 4 => 1
  | 5 => 109
  | 6 => 453
  | 7 => 172
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea3f1954
  | 5, 0 => 0x98ab88db9814c6f696e9a875933de31490add14a9082d13b8fdc2cde8dd5e08e8d97b2d989ed334d89ccbec389c08095877d0c277f8dd85b7ba52b1a793503f4781211e1753fe14074fb0ef573c1dbaa726653396dd32b7969079522677a571265d9b9e863748ff26340621360118ff05c67ae4e571b32495692b0a756867cbd55be7e9754f859e053e7322953263b6f51c987bd516bd9c850770ea248d32a164638283a4596b954449fcc084419d944422c854741ea7b14416b8e8d400edadb3fdf53d3394a8531388b59653323865a315342c22c59fa7e2a1edfd1299ca60a1e11f24b1850e1ea144f6d7f0f7d79f5093e141305491d3904eb6f4401b8c431
  | 5, 1 => 0xfb3b0998faf60be0f9cdd639f6c2add2f6a36711f38e7057f1aa555feedec6d2ed2ed05cebfd1ff6eb1c0e0ee66731a0e5466824de707074dd2419f0d426696bd15f3effcfb9ab4dcedc11bdcc82cae1ca4cedc5ca31f8ffc9a8a247c68c7949c2f8de13c17d660dbe5ddb2cbd886f33bd2ac13eb8da0ec7b824188db3f0ba7fb3b8f4a1ad9a67eeac0257e9abcdc251ab8bb81ea8a45557a5a8b24ca27474d19f525fbb9e2435119ba7e02f9af47fcc99adee9a
  | 6, 0 => 0x20e770742060d6442038542c1eea08301e7962e61e72c63b1e537da91d4c34e01cdbb2931cd764bc1c73c6ef1c4869a91c2c10a21c28590d1be64eda1b59af281ab6aa22197604f9194f55e7165b5593165aba0d1459435014203ae6141aa88b138b3202133e749e132300db121e22b71218ce1111e5f64511a1d9b810f8a44910aeafef102abe081002dc290fa27b9d0de4086f0c98d0c70bd4954a0b4f16880b074db40a476f3e093a64740875985507cb115e075cce28074c6f7706d8bfd106cbd03b05aa0b6c053f19c2046076d403f6e80b03d1e663039879d00317acbb02f432fe029e966e025ffba9025fde66022fd7f6015a736a00dd67f700359f17
  | 6, 1 => 0x4b11cdbd4ada63274ad89e644a9d64ef4a12eb05497b81fc48d6002048b0069548a6d61947d3576b47765b1b4774bc9c46abbd0f4674a60f44f7c7d24466f13443ea0993439d1f5f4120c17f411c8d5e3fb24e0f3e85bfa33d50225f3d2796843d142cf83ced63713c90528e3bc2638c39b925f6398b4f38395b2b8538fff9863893a78837c0d51a357382d6355d9040351328d234e3b94d33b40f4932fbd89c31d7fcc930fc195330f440782ff51e0c2f9ba2ae2f25a8b52f06e1c22de305ef2d635d392c191c2a2b711dc32b6ce9a22b30b1db2ad5a5ac289e0d2c27a07ea3279aa70527517d74273abee826ae22e9248efcc02262b0be2262937b2144f173
  | 6, 2 => 0x712ee0a57116853b7041d9586f0371c96eec28a96d44723d6b569f406b50a29c6a49f09969b686e168f152cf68c970f06892ab0e687fc794671d448e6620c2e265e056fa6534a411648fdd11648426f263e9071363b8e0826357de3762b35fa061ea64076144b98e6034351d5efc6a0a5e0c2bb95cd4fd035bbdf33a5b8cf6c65af66cbd5ac36ba15a65961f598e044d58965c9d57c93ffb57c38a2f55a4b67555a0fee0559e19ca5466e89653d65a0e53b309e3522be45052145d6d51ec2cea5195dc375058e4ef4f68c9b24f2cf7d34d75eb074d7078d64d41bd284cc873304c3095714c1dac694bb6ad6e4b73d2d84b6f9eb74b54a8544b4e7e004b232692
  | 6, 3 => 0x94f0d78d93f14377930f2c0692e3d49892c0cd7a92994c6a91193a50908769e190737b369050a3ff904dbee990448e6d8eeeddbe8d4d60028c75cfe68c3622868a4e62df8a0c58ac88f78ddc8870cc93882590268824064d87a551bc8738410686f6b5a886c628f786a8cf5a862d60d9862377f785a93b44849bcc658489b86384514437842b271b83f39642827504f98216220b8205b6b681fc863a81ddd4d781a59bda80fd9d7380fac4cc80686e578034124e7f6a53927d666b547d4bfa4a7d3430dc7998aacf7975205a794700bb77db6fc477d73ba3773d841277395b02770d96ed75a3b3f5740ad0a473ee8e627296975572135aed71be83a2717e673c
  | 6, 4 => 0xbcb0dfd4bb79f467bb567aaab9be1e78b8317427b731df64b69970afb689e0fdb5d1d27bb4956ac3b476cd8bb25dce7bb24ec79ab08a1ef6b06d7bd5b0535914b02ec584af7cff59ade17340ad9f690dad2d7d5dacdece0bac7884fbaa5117f4aa2b810aaa100838a99bcdc8a8cb39f9a8bf7265a7238d0da62ec558a495ab09a440475ea3062870a24216c3a22573a2a20b50e1a1b03954a1741733a1005288a0edb89fa00afd979ffe069b9ee5c7079eb383a19df215949dd3aa099d0830bb9cae2abf9c3ee3829c090fc19b9568359abdd8199a957d829a8331c699f99c9c99da44589949b5d0979bc303975f88ac9738d032972f2a4f95ed9a5495519403
  | 6, 5 => 0xdbed3bd2dbabb074db2b4800daed7a82dac4f86ad984436dd8e021e7d7c2cae0d7365126d7295a2ad6d50de7d6b8b4e0d51d6923d519e705d48e584ed3eb2da3d3dbfa25d2f5fc1cd23bb521d20f10e5d1e92ba8d1a97e48d18ea7e1d1734cc0d0f6ab4ad0317a99d00974eed00418d9cfc1bea1cf7fb46ece301912cc3984b9cc1e92edcc1c2b1cca851869ca2f1fdbca12bd4dc9ec2109c9dd1a02c99e82ddc964e3edc7c8de68c7a0b545c7257505c720e001c641e144c57ba444c52ca315c4e30025c4677c8cc36016cac234b1c0c1e97266c1d913b5c179b66ec1587479c08df127c04c65c9bfbfabf4bf9c2022bf6a4349bee87c1cbe838c49bd80d73c
  | 6, 6 => 0xfc2210c7fbe7515afa76ce1bf94ca0d2f9046744f8d1925ef883c808f7a37c84f67a5a39f6013020f5a22146f531d465f4cfa488f3846ce0f343fdd3f33f6f28f2c03163f21b6da2f0e346a6f0d0d06df0be0e0bf00f6b59f00c2a03ef4a784eeeecca59edb76c54ed74a2aced230b47eca75c6bec31330beb501908ea993f3ae9f3b8a7e9dfcf17e9187cc0e8729bb8e7beb4a1e798cf64e75a1913e749ba62e7282a1ae7239516e67dbe42e6236bdce5b918aae571625de53c64ade4fcb74de3c9bdc7e3997c50e3657156e314f7a6e2f17de9e2d2ed73e17c6b83e03964bfdfeac5f4df9dc66adf6f6421df19b6eedd8fcb6cdd2defc1dcef37b9dcd083bd
  | 6, 7 => 0xff64a612fe50c894fe111b34fd928081fc295b8d
  | 7, 0 => 0x67358bf166019916639a05e463586a7d61688b65613ab617604d58335fa50f0a5d7da203592e238b5745cd5256d55afc51d767954dee19bd4dea62284de77d124a359032481d619c45bf4e4f4445c45f43bd3620438f5f624297b7b241c4e5443f9f74df3f7793003b00297d396a24c737d380e635752ded3570f9cc34d9b5d6334dc0e631d4b28031a48ecd2cabe8f52c07b1f42750450a262c693723ba810b237a15231f8422301ded807f1ba5e9e217336b78169ce0f11360bf2c133e749e0fae1b960f8562080ca2a6980c640bd30c63ee900b87d7e60af0143e0a6231590a39af41087421500854d8be06d0ed3a0649c4be062d6bb70350b0fc0183c7bc
  | 7, 1 => 0xc4658e64c3c729e0c2358451c08df127be8979d2bbea86bdbbaad95dba32d5aeb9c319b6b9810f83b7e5836ab65252e8b63adfceb61d8631b4141862b39fddf2aed61aafab5f59b0aa8f4c3ca8e9d731a76f6f2da6b23ae9a53e5009a4c1e843a1333a79a08b3c129e7828a09ca92e719abe3b869a8b7a0b9a6ed6ea9a54b4299878b05a9679e0109452730992cc950e922816778fa8ebf48b01ad9d8a3822788928a061873841068596c34a8538b5de84bf332e83db9f6d835e04a8834b10e58160e3c17f3976ba7ef232a27df29e8c7ce52fad7c9aa77f7b1a95657b0e6eec7a4f19fe7a45e98278f038d376c8cbcc71399c1b7024d30c6eee93076ded173d
  | 7, 2 => 0xffa63170fd887d0afc1f7dccf9a3d6b2f7df29f3f69a2bdcf15e293df14dca8cf0cd2b50ef4074d7eeda6496ee3a0dc5edf84320ed1907d0ecf58e13eaea7a13e930de0fe793db96dfe232acdfa37c5bdd85c7f5dc13210fdbed3bd2da0d8518d9c5cecbd834293cd7b8c769d5fede92d58f3acdd4369f1ad3f513bcd3e12a2cd19f504ad19a2a79d129852fd124f02bcf7fb46ecf72bd72cd66cc6bcb7dc698ca328ef0c96e5373c6fa24c0c5ee96e7
  | 8, 0 => 0xe9a78c85e789d81fd4369f1ac9e38dc1c5ee96e7c3c729e0be37fa2fb433ea05ae66e979aa8f4c3c8ec3435879aa470971399c1b57ee72523bd8c2aa37e8d8272dbe91350b87d7e6009e3c06
  | 9, 0 => 0xbe37fa2f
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
  | 4, 0 => 0xbf2dea84
  | 5, 0 => 0xbf09eb63cb7e13a6c716fdea8d942c274d8c825bf7ab192cb9ada8242d725b847892dfbd594165cd6db1916b7edc1501d6d99242c12ea84e9b1e5d56e9a824b7edd33249775ba6a092dfb74d40c5
  | 5, 1 => 0xd56db280eb0e13632096fdead04cadf84e8c925bf6db190ebbadb6501d6fd784d8f2ea84e9b195bee9b1e16b6e13662a1613a6ca00ae4b709b165bd5a0a804b7ef5658a1613a504812db6ca03825
  | 5, 2 => 0xaf09b2804b7edc26c6d6fc3846492eab709b2b5c96e12c24ae9b2816096fdba70502c27ad94025bf7a5c150b92dc2324961c2504812dfb6a09075c96e13658baa13a50496fd784c942e4b6d8f0b5
  | 5, 3 => 0xbf79b2814b7ebc250496f36501412dfb74d4165b709b2846baadd36aa1725b6c645adf74a090b5bd2db2804b7ab2824096fd784d8caeab7095925bf09ea824b7dd36322d6f566c6412df84f5b195
  | 5, 4 => 0xbf7aab650baa119240d6128240c0aeab721b195bf7a5a824baadc86ca16dd382a012dfb74d6285bf79b190ab09b1906056119240c12dfbd2db195c96d41216b7ef5632496fdba664b2e984f5b285
  | 5, 5 => 0xc76e9b650aa090b06096db6501c32dfbd21b195cd6e12f50ad8c8b06096fc26ca022dfaf09b245df5e13650b7ef486ca16fc282841adf84e5b285d56e9c150b7e13650356fdba704caeeb74e0a85
  | 5, 6 => 0x5e84649025d56e9b632b09d363c096dd36ca00aeeb74db195b74d41204b9adc232496f99242c1adf84f541e5b70a0a104b6e11924056dd36ca002dba6d8c825
  | 6, 0 => 0xcf7eda8242dadc26ca06026017ef4232496fdb84d940a6bf6e1284e49805f84e9b1e5bf6e1305059afde85054126bf6d419242dadc26ca02826a109b280609adc26ca10826bf094121e0db55b84d93996d56e13560a1add084d8f026
  | 6, 1 => 0xbf6eb4d6ca1b2df84d8c836bf0a0a83c0db55b84a13926bf6e0b6322d805b50485825bf6dc36502dafdb84c0c966bf6e5c26c65afc384d941e6b709b192409afdba6d94076d56e1364479afdbad08c926bf6e12f5049afdb8b09b286
  | 6, 2 => 0xb709b282405adc250488026bf6e5c250498066b6d940b5bf6e1366665afdb84d8c8560192dc26c796fd084d8c836bf6dc36322dafdb84d8c926bf09b28100dafdb8488f126bf6e1366865afdb58a090b6b709b281e09afdb84d8f086
  | 6, 3 => 0xbf6e1365aa1afdb84d14126bf6e8423c49b55b84d8c926bed9412160db2df84a09036017ed99242d6dc278d94026bf6e8426c99afdb8b094126bf6db192e2db2dfb708f126bf6e0a8242dadc282c14026bf6e13058a1b55b84d940c6
  | 6, 4 => 0xbf6e1192431afdb84d91166b709b223209804274d94025bf6e1192441af426ca09026bf6e1365a65adc250487826bf6e2426ca1b55b84d940f6c17edc23249b55b84fdb286bf6eac26ca1afd084a09036bf6e1284249b35b84d94126
  | 6, 5 => 0xb709b281009a13650781826b70a0a83c09afdb9109b286bf6e13652a1afdba6d94126bf7a13668a1b55b84f1b286d56e14160a1a14174d94026bf7ab365079afdb84a12926cb7ef426c79b55b84a09106bf6e13c6c65afdb85058196
  | 6, 6 => 0xb6d94121609afc384d94196d56e1364465806a84e9b285bf6e8426c71afdb6c88f0b6d56e128243d805f84e9b195bf6e4426c65adc26ca11016bf7a1363249b2dfb709b1c6b7094222409add084d8c826bf6e119243dafde84d940c6
  | 6, 7 => 0xbf6e1295049b2df6ca05836bf6e9c282a1afde96d941e6017edb6501d6fc26c78c836c17ef425049b2dfb6d8f0b6bf6e6c26c79add084a09026d56e1365061b3df8709b286d50a0ba6ca1afc282d940e6bf7a136503dafdb84d96226
  | 6, 8 => 0xcd6e8426ca1afdb8d094126d56e1284449b55b84d8c9860192dc26c6575426ca0f036010e13650096fdb6cd140b6017ef5682a16fdb84f9b286d56e1365069afdb8488c926017e13a504976dbad09b286c96e1416ca1b55b850541e6
  | 6, 9 => 0xbf7a128243dafd984d94036bf6e12c4449afdba108c926bf6e1282421b55b84f9b286bf0941e240dafdb6c6490b6b709b303209b2dfb708c926bf09b284c0dafca84d94036bf6e1305ea1b45b8505b286bf6db28182db55f84d8c836
  | 6, 10 => 0xbf6d412202dafdba741b286cb7edc25849b55cb709b286b7098282409afdb84a94126bf09b35500dafc282d8f036c17eda8242db2dfb74db286d57e128240d805f8709b195bf6db281e2dafc38505b2860192dc250496fca84d8c836
  | 6, 11 => 0xc96eb426ca1a13650641826b7361365009b5426cd54036b709b1e3209805f87094125d56e1365075b55b84d98196bf7ab365065afdb78d940b6cb7ef426c65afde850541e6bf6e0b0502dafdba1096126b709b305005adb650885826
  | 6, 12 => 0xb70941e2409b55b84c14126bf09b192c0dadca84d94026bf6db22322d805f74d940b5bf09b28380db2dfbd094126bf0a0bd6ca1afdb84c0c926bf6d4121e2d805eacd94025b74e1365009afdb84c140c6bf09b282c0d805f84f5b285
  | 6, 13 => 0xbf6e9c26c65afb650785836dd6e9c26ca1afdb84edb1e6017ebc26ca172dfb6d8c8b6bf6e6c26c65afdb82a0f0b6bf6e5426c59adca84d8c826bf6e7426ca1adc26ca0f016b7661365009afdba6d94206bf05d36502dafdb84d94136
  | 6, 14 => 0x8505b280609afc26cb14036d56e136504dafd6850540360192db6502d6dc282d8f026bf5e1416ca1afdb84a0f126cd6e1365079b5426ca0c836cf7e136320dafdb8f096286bf6d422242d805fbd59b195d56e1363c65b55b84d93a26
  | 6, 15 => 0xcf7e128240d805fbd594125c96e1365049b55b84a0f126bf1e136500dafdba7094126bf09419240daf426ca0f026bf6e3c282a1adb660a05826cb7eda8242dafdb9b094126bf6e11e3249b55bb509b1960109b19060970df84d8c836
  | 6, 16 => 0xb709b283809afdba3094126bf0a0b6320db55bb5094126010941206096fdba6d941e6bf6e1366a65afc270d94036bf6e1284c49afdb95094126017ef4b6ca1755fb708c926bf6ec536ca1adc26ca0b026bf6e1365051afdbad094166
  | 6, 17 => 0xbf6ea426ca1b55fb74db286bf7a1363c65806a84d8c835bf6db30322dafc270d8c836cb7edc26c85afdb9508c926017ef3650156fc258a09036d50a0b6500dadc26c64b026dd7edd36ca180426ca01815d56e1416c79afdbad08c966
  | 6, 18 => 0xad09b280609adc26cb14026b75a1415009afdbad096286bf7a1365099b55b84d94166017e119240d6fc282a09036cf7edc25ea1adc276d94026b6d941e1609afdb84d54126bf1e128240dafdb84d94156d56e1366a65afc384d94126
  | 6, 19 => 0xbf6e1283849afde8505b1e6bf6db1e322dadc26ca0c816b71e1365009afdb84a0b126bf6e1365025adc250649026017edd382a1755b84d8c966d56e1355049b55b84d941c6c37edc26c59afde84a0f12601aa128240d6fdb60a090b6
  | 6, 20 => 0xd96e6c26ca1afdb8470c926c96e8426ca1b5dba109b286bf5a136320dafc26cbd4036b70a0b63209b3df6ca05836bf6e1283249b35b84d94196d56e13b6ca1afdbad0a0996b709c365009afdb8464b126bf09b284e0dafb650645836
  | 6, 21 => 0xbf7ab365085b3dfb708c926bf7a1365059b5426ca13836bf6e13b5049afdb8f09b196bd09b283209afdb507890b6d10a0ba6ca1afdb84e1b166bf6e1416c718036502c1825b709c363209afdb6ca130b6b7096282409b55b84d96286
  | 6, 22 => 0xbf2e136500dadc282d94016bf7a1363259a13650481826016e119240970dfb708c926bf6e5c282a1afdb84b14106cb7e1c26ca1afd684a09036b709b192e09afde84d941c6b70a0a82409afdb84b14126b71e1282409b55b84a0c926
  | 6, 23 => 0x17edc232494066b709b195d56e12c5049afc26cd14036bf421363c0db35b8505b286017db19160d73dfb74db286bf6e12c3249b55b8505b196cb7e1363c0dafc16ca05836016e1363205755b84e1b286bf6e0b63c2dafdba6d94196
  | 6, 24 => 0xbf09b19240dafdb6ca0b0b6016e12824056f4282d94026b6d94191609afde84d96286bf6e1413249afc26ca06036bf6e3c23249afdb84b140f6cf7ef426c65afdb84d94076016e9b650096fc26ca02836bf09b28420db55b84e1b196
  | 6, 25 => 0x19adc250496fde84a0c926bf6db28382dafc274d941e6d509b28240d806ab708c925b75a1363209adc26cbd4026017d412160d6fdb84e0c926bf6e1283e49b55b84d94116d56e136325db55b85054126017a136320970dfbd09b196
  | 6, 26 => 0xbf7a1386ca1adc26c88f026d57e13a6ca1afdb84ddb196bf6e4c26c65b05f84a09036bf6e1192e49805fb74db19501badd36ca173dfbd094126bf6e1365ca1afdba705b286d576dc26ca1afc26ca07836bf6db192c2dafdb9f09b286
  | 6, 27 => 0xd56e1282445afdb6cb140b6bf7a1386c65adcb84d94026bf6e1365e65afde84b14126cf7edb6322db2dfbd59b286bf6ddb6502d805fb70a0a15b75a1282409afdb84d58286bf7a1416c65805e84a09025d56e1406ca1806ab74db285
  | 6, 28 => 0x335bad09b286016db19160970dfb6d8c8b6017edd350496dc16ca05826
  | 7, 0 => 0x17edc26ca0635fb71e1365049c05fb709b280ac02fd084d94036017edc26ca10b00bf6e1365049afdb84d98283ce02fdb84d9a286017edd084d8f300cb7e136500d8000bf6db1916b7edc26cb141270196fdb84d8f300bf6e0b6502d805fb72e13650c02dc26ca09026
  | 7, 1 => 0xbf6e1416ca11380b7421365009805fb7094121edaafdb84d941e7cf7edd084d94380bf6e13c6ca1805fb70a0b050c02dc26ca11026017edc250488300c17edc25049b3dfb709b2844e02fdb84d940f601aadc26ca09300017eda8242d755fb709b3050e02fdb84d8c926
  | 7, 2 => 0x1aafc26ca01b67bf6e13660a1c000c96e13650b7edc26cc14197017edc250889300bf6e8426c65805fb709b2810c02fc26ca0f0360196fdb84d8cb00bf6e1415079805f8505d3650c0355b84d94226bf6eb426ca10b80bf6e13644658000bf09d3650a02fde84d94126
  | 7, 3 => 0x16e1365078136abf6e1365065c06ab709b3050d96fdbad09b287cf7edc26ca0f380cb7ef426ca1b15fb709b283ce02fdb84d98196bf6e1416cc143dfb75a1365089c000bf0e13650b82fdb84d94127017edd084a09300bf6db28242d805b84d982804c032dfb7094126
  | 7, 4 => 0x1aafdb84d8cb6abf6e1416ca1c067bf09b2806c0005fbd59b28501aadc26ca0f300bf6e9c26ca1805f84d941906d7edc26ca111270196fdb6ca05b00bf6e6c26ca1805fb709b1e32d7edc282d941e7017edc26ca0f300bf6db28442dafdba109b2f50e02fdb84c14126
  | 7, 5 => 0xbf6e14174d94380017e136320d405f8505b2806c02fdb84d9aa86017edc282d8f300d57edc25049805fb72a13632c02fdbb309b286bf6e8426ca09380bf6e1283c49806ab76a13650d96fdb84d941270002136500c1280bf6e1365099afdbad09b3050e02fdb9509b286
  | 7, 6 => 0xbf6e84c84d943dfb7421365089c05fb709b2832c02fdb84d8c966cb7edc26ca11380bf6e1365071afdb84d982824e0005f84a09035017edc26ca0b300b709b283209806ab709b3550d7edd684d941e7cf7edc26ca0cb80bf7a13650798000d509b2806a02fdb6cc140b6
  | 7, 7 => 0x19efdb84a09300bf6e1416ca1805fb71e13650c02fdb84a0c926bf6e13650789380016e13632094061bf6e13632c02fd684d94036016e1416ca01300bf6e13658a1805fb75a14150d7edcb84d941e701aadc26ca0cb00cf7edc26c65805fb709db650c02fdb6ca0f0b6
  | 7, 8 => 0xbf6e8426cc14380017edc250494000cd6e13650a02fde84d94196cb7edc26cc1438001aadc26c654000bed940b06a02fdb84e1b196017edc258a09300d56e1416ca18000b709b2802a02fdb8505b1960002dc250481280bf6e1386ca1b55fb709b2824e0005fb709b195
  | 7, 9 => 0x17edc26ca13b00bf7a1416ca1805fb6d941916d96fdb84d941e7d57edc26ca11380017edd36ca14000d56e12824a02dd684d940260002f426ca01280bf09b28240d8000bf6e11924a02fdb84d8c976017edc282a09300bf6e3c250498067bf7a13650d7edd684d94197
  | 7, 10 => 0x17edd684a09300017ef425049405fb709b223cc0355b84d94276bf6e13650649380016db281609405fb75a13632c02fdb84d97a86019efdb6ca05b00017ef426c656fdba109b283cf7edd6a509b287
  | 8, 0 => 0x1aadc26ca1405fb709b195bf6e1416ca1805fb709b285016e136500973dfb709b286bf6e1365065805f84d94035d57edc26ca1afdb84d941e6bf6e13660a1afdba109b286cb7edc26ca1afdb84d94226bf6e1365049805fb6d940b5
  | 8, 1 => 0x2fdbad09b286017ef426ca1405fb7094125
  | 9, 0 => 0x5fb709b285
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x222222220000000011ff11ff00000000111f111f0000000011111111000000000f0f0f0f000000000707070700000000050f050f000000000505050500000000030f030f00000000030f0000000000000303030300000000010f010f0000000000ff00ff000000000000ffff0000000000000f0f000000000000030f00000000
  | 1 => 0xa2a2a2a200000000888888880000000088888080000000007777777700000000666666660000000055555f5f0000000055555555000000005555505000000000550055000000000044444444000000003737373700000000333377770000000033333f3f00000000333333330000000033333030000000003300330000000000
  | 2 => 0xc8c8c8c800000000c8c0c8c000000000c4c4c4c400000000bbbbbbbb00000000bbbbbaba00000000bbaabbaa00000000bb33bb3300000000aaaaaaaa00000000aaaaa0a000000000aaaa888800000000aaaa222200000000aaa0aaa000000000aa00af0f00000000aa00aa0000000000a8a8a8a800000000a8a0a8a000000000
  | 3 => 0xeeeeeaea00000000eeeee0e000000000eee0eee000000000eecceecc00000000eeaaeeaa00000000ee00ee0000000000e0eee0ee00000000dddddddd00000000ddccddcc00000000cccccccc00000000ccccc0c000000000cccc888800000000cccc444400000000ccc0ccc000000000cc00cf0f00000000cc00cc0000000000
  | 4 => 0xfafaf8f800000000fafac8c800000000faf0faf000000000fa00fa0000000000f8f8f8f800000000f5f5f5f500000000f5f0f5f000000000f4f4f4f400000000f3f3f3f300000000f3f0f3f000000000f2f2f2f200000000f1f1f1f100000000f0fff0ff00000000f0f0f0f000000000eeeeeeee00000000eeeeecec00000000
  | 5 => 0xffff000000000000fff0fff000000000ffccfccc00000000ffaafaaa00000000ff00ff0000000000ff00f00000000000fefefefe00000000fefafefa00000000fef0fef000000000fcfcfcfc00000000fcfcf8f800000000fcfca8a800000000fcf0fcf000000000fc00fc0000000000fbfbfbfb00000000fafafafa00000000
  | 6 => 0xfffffef000000000fffffcf000000000fffffc0000000000fffffaf000000000fffffa0000000000fffff0f000000000ffffeee000000000ffffee0000000000ffffcccc00000000ffffcc0000000000ffffaaaa00000000ffffaa0000000000ffffa8a000000000ffff888800000000ffff555500000000ffff333300000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x21000102280514047082040404111001ffffeb0410d6ee77effefffff990bfffdeffe80000c26872af7cfffff000bfff46dbe80000c0487207647bf93000af329c3ee081832a210aa819fda7e24a7aed941ee000000020022000fda7e0003aad9c3ee00000022002a818fda7e0003aed941ee000000020020000f9a3e0002aac9c3ee00000022002a818fda7e0003aed00000000000000000000000000000000041ae0000000000220007da520003a219c3ee00000022002a818fda7e0003aedbbffa3041056ae15eb9abddef99010ffff7fe448005ba7aaf87fffbfe1237bef9c3ee000000a210aa819fda7e0027aed9c3ee00000022002a818fda7e0003aed
  | 1 => 0x2100177e7c159685708204040db51001082016fdd73a8389881900000bee4040000016fdd7308281000000000bec0000f7dfe90228c57c7677e6fffff411bfbfb10401022805340470828406c411108ddeffe80000ca697aaf7dfffff002ffffd6dfe80000c068720764fbfbf000afbe42c1080000c0487007640258100085124400480000804062046442210000af00900400000000200000008002c000008cf7dfe90228c57c7677e6fffff411bfbff7dfe90228c57c7677e6fffff411bfbfffffe90228cf7d7efffffffff413ffff67dbe90228c55c7677e67ffd3411bf3363c1090228c55c7457e60258141185124400480228815062146442210401af00
  | 2 => 0x82016fdd73a8389881900000bee4040000016fdd7388389000100000bee40009004167c5410a28100008002c9a4008c6ffbffffffffdfffffff7ffd3fffff736be11fffffffdffdffff065c1fffd5536d205fffffbfd7effcff46250fffff4167dbfdfbefed5dfe77e77ffd367fff33292017ffff3f978df89b04040fff5041210017ffff359685508200000ffd0000082017ffff3e938d889900000ffe4040210013b7ff251405708204040edd1001210017ffff3d978d508300000fff40009c3ef4fbef2b318ab819fda7e66f7aed000014fbef29118810010000066f4000292017ffff3f978dd89b00000fff4040210017ffff3d978d508300000fff4000
  | 3 => 0x292017ffff3f978df89b04040fff5041210017ffff359685508200000ffd0000210017ffff3d978d508300000fff4000982416ffff3bb38998198002cfef40cc292017ffff3f978df89b04040fff5041000014fbef29118810010000066f4000b924177e7c17b685f89a8406cdb510cddefffefdd7faebfb8f7dfbfbfbeeeffedc245efdd7bae3eb8c7dc223cbeeefcc982416fdd73aa38988198002cbee40cc000016fdd7308281000000000bec0000082016fdd73a8389881900000bee4040900412b5d720200100008002cacc008c000016fdd7388389000100000bee40009c3ef4f9c72a218aa819fda7e26e7aed000014f9c728018800010000026e4000
  | 4 => 0x6be11fffffffdffddfff02581fffc55208a01fffffbedbdd8f9900401ffec45063c11ffffffddffd57e702581fffc51240001cfbefa951e814650200066fc5006be11fffffffdffddfff02581fffc552f7dfff7e7cd5fef757e6fbfbfdb5afbe67c15f7e7cd5def757e642791db5af12f3c51f7e7cd5fef557e6825addb5859e67dbff7e7cd5def777e67ffd3db5bf3367c15f7e7cd5def757e642791db5af1263c11f7e7cd5def577e6065c1db5951367dbff7e7cd5def757e67bf93db5af32fbffbf7e7cd7fef5fffebfdefdb595ff63c11f7e7cd5def557e602581db58512b92417ffff3fb78df89b8406cfff50cdb92417ffff3fb78dd89b8002cfff40cc
  | 5 => 0x801bb7ffa45855078000401edc841067c15ffffffddfff57e742791fffef12d8241effffbbf3e99c7d8202cfefc5cc69201fffffbfd7edfcff06040fffd54144005cfbefa951ea14654221066fef0040001cfbefa150e014640200066d8500fbe51ffffffffffdffff865edfffd5df6be11fffffffdffdffff065c1fffd55363c11ffffffddffd57e702581fffc512fbe51ffffffffffddfff825adfffc5de6be11fffffffdffddfff02581fffc55229a01fffffbfdfdddf9b00401fffc45063c11ffffffddffd57e702581fffc51240001cfbefa951e814650200066fc5006ffbffffffffdfffffff7ffd3fffff736be11fffffffdffdffff065c1fffd553
  | 6 => 0x63c11ffffffddffd57e702581fffc51263c11ffffffddffd57e702581fffc51240801fffffad59fd17e502401effc51063c11ffffffddffd57e702581fffc51240801fffffad59fd17e502401effc51063c11ffffff5def557e602581ffd851221801fffffbddfdd578300401fffc41000801fffffad59dd178100401effc41098a41fffffbefbdd8f998042dffec4dc00801fffffac59dd078100401efec41029a01fffffbfdfddff9b04441fffd45100801fffffad59dd178100401effc41021801fffffbddfdd578300401fffc41008a01fffffbedbdd8f9900401ffec450d6dffbb7ffe4787707e4fbfbfedcafbe67dbfbb7ffe55c7777e67ffd3eddbf33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1400808a35870d204008102424517001cf921be69a52ac1e2ff2258a799888f7878219869a522c1a21d02502381888658200090088402002214001001000882097c2bd8fffdf6d3ae1dcbd273e5bfa6d9640ad8fffcf6d32e15cb9253653fa2d87c23d87da5a6c1aa1d4ad033a1a8a6d82402d05ca486012a154a90112028a2c9782998ebfd72d3a61d835263c59f865878299869ed72d1a21d025263c5888659600898abdc72d22614811243451f821878219869a522c1a21d02502381888654d921be61252ac1e2eb2248a799800f73068065921000260da2f58908123738a1040040921000020c00c18000003720810000008210000204008100000017000
  | 1 => 0x1400808a35870d2040081024245170010182100000100008008004020808004001821000001000080080040208080040fe7defffffeffff7ff7ffbfdf7f7ffbf7c7de6ff77afdff5de3ffafde7f7779ffa7d6f7deb68f2f7ff7ffbd9d3a7ffbeea7d6f75ca68f2d7bf77ebd9d3a68fbeea3d6b74ca68f2d73f73e3d9d3a48db6a26d6411c82852c19145cb5182268f08687d66754228d2d59e37ead9c3a6079e9640ad8fffcf6d32e15cb9253653fa2db6688fdbbdc72f62fb6f59b4b573fbab96408d8bbdc72d22e14c19243453fa299600898abdc72d22614811243451f821860089829cc72d02214001243450882192008008ad850120414811240441f800
  | 2 => 0x69bf5270003092cd1ea346dac9ac05d2683d4270002092c51e2342d8c1a40592687d66754228d2d59e37ead9c3a6079e9782998abdd72d2a61c815263c59f8619782998abdd72d2a61c815263c59f8619782908abd970d2841c815262c59f8419600898abdc72d22614811243451f8211582908a35970d28408814262c5970410582908214970d08008004262c5800410582908214970d08008004262c5800411582908a35970d28408814262c597041100080082585012040081024044170001040840925850120c00c182404437208100080082585012040081024044170000182100000100008008004020808004000000000000000000000000000000000
  | 3 => 0x7dbff2fe77bfdffd5ebbf6ffeffd75d76dbff2f656bfdfdd1eb3e6ffeffc05d7787de67965add3e5de2fdafdc7e7779a79fff67d67bdd3fddebffeffcfef77de35eff49b75bf5fe9d08dde77ae7f7749306de41965ad53e1d00dda75866777086dbf52f612329edd1eb366dae9bc05d7ebff7f75ca78f2dfbff7efdbdbae8ffeebff7675ca38d2dd9ff7efdbcbae8fde69ff76754238d2dd9eb7eedbcbae07de69bf72744238d2dd1eb3e6dbcbac05d6499770244238d09d0490a64b4a8c045469ff76754238d2dd9eb7eedbcbae07de687d66714028d2c59e27cad9c3a6079a306d6419612852e1d00dda5182277708206d6411402852c19005ca5182260708
  | 4 => 0x6dbfd2f214b79fcd1ea346feedfc05d36dbfd2f214b79fcd1ea346feedfc05d3783dc27825a593e55e2b52fcc5e57592302dc01825a513e1500952748465750069bf5270003092cd1ea346dac9ac05d2ea7d6f75ca68f2d7bf77ebd9d3a68fbeea7d6671c828d2c59f67cbd9c3a68f9a687d66754228d2d59e37ead9c3a6079efe3dcbfabde7bfe77f6b53fcf5f5fdb3fa3dc278ada593e55f6b53fcc5e5fd927c3dc2fa35a79fe55e2b52fce5f57593ea3d4b708860b2c73f6343d8d1a48db26dbf5bf61272bedf3eb366daf9bc05f7683d4270002092c51e2342d8c1a405927dfff6ff77bfdffddebffeffefff77df6dfff6f756bfdfdd9eb7eeffeffe07df
  | 5 => 0xcf97f9a6defffd9f25d0a76f7edc8c75fa7de679edadd3e5df6fdbfdc7e7ff9aebfff675cebdd3dd9ff7efffcfee8fdeb7aff09afdbf5fe951c9d777ae7dfd41b26de419edad53e1d14ddb758667ff08a22de010ccad53c11141c37586648d007dfff6ff77bfdffddebffeffefff77df7dfff6fb75bfdfeddeafdeffefff77db787de67965add3e5de2fdafdc7e7779a69ff76754238d2dd9eb7eedbcbae07de69bf72744238d2dd1eb3e6dbcbac05d6499770244238d09d0490a64b4a8c0454687d66714028d2c59e27cad9c3a6079a206d6411402852c19005ca5182260708ffbfdbfabdf7bfef7feb57fefdfdfdf37dbfd2fa35b79fed5eab56feedfd75d3
  | 6 => 0xffffffffffffffffffffffffffffffffeffffff7deffffdfbff7effffffe8fffeffffdb7deffffdfb5d5ef7ffefe8f7dffbffbfeffffffff7ffbf7fffffdfdf7ffbff9beffffffff75d9f77ffefdfd75efbffbf6deffffdf3ff3e7fffffc8df7fffffffffffffffffffffffffffffffffffffdbffffffffff5ddff7ffeffff7deffffff7deffffdfbff7effffffe8fffeffffdb7deffffdfb5d5ef7ffefe8f7ddf97f9aefffffdbf65d8b76f7eddfc75df97f9aefffffdbf65d8b76f7eddfc75cf97f9a6defffd9f25d0a76f7edc8c75cf97f9a6defffd9f25d0a76f7edc8c75effffff7deffffdfbff7effffffe8fffdf97f9aefffffdbf65d8b76f7eddfc75
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4103000000210800000021070000002106000000210500000021040000002103000000000800000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x6108000000610700000061060000006105000000610400000061030000005108000000510600000051050000005104000000510300000041080000004107000000410600000041050000004104
  | 2 => 0xc108000000c106000000c103000000a108000000a107000000a106000000a105000000a104000000a1030000009108000000910600000091050000008108000000810600000081040000008103
  | 3 => 0x49102000004810800000481060000048103000001210800000111080000010108000000e108000000e107000000e106000000e105000000e104000000e103000000d108000000d105000000d103
  | 4 => 0x8d107000008d106000008d105000008d104000008c10300000511080000050108000004d108000004d105000004d103000004c108000004c106000004c103000004910800000491060000049105
  | 5 => 0x280620800028062060002806205000280620300028022080002802206000280220500028022030002006203000180220800018022060001802205000180220300014042030000091108000008d108
  | 6 => 0x380a205000380a2030003808203000380620800038062060003806205000380620300038022080003802206000380220500038022030003449205000340a205000340620500034042050003402205
  | 7 => 0x488d208000488d20500048492050004848203000480e208000480a208000480620800048022080004406204000408d207000408d203000404920300038492050003848203000380a208000380a206
  | 8 => 0x234022060023402205001408d207001408d203001400920300140022040013449205001340a20500134062050013402205001240620500124052050012402205001200820300120022030005891208
  | 9 => 0x2440e208002440e20600244062080024404206002440420500244022080024006203002400520300240022030023449208002344920600234492050023406208002340620600234062050023402208
  | 10 => 0x9401404303004544c208004540c2080035448208003500520800344492050034448203003440820300344052050034005206002544c208002540e208002444c206002444c205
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 112 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 112 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 112 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 112 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 112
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
  | 4 => 9
  | 5 => 372
  | 6 => 1674
  | 7 => 481
  | 8 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1121600d8f912f2d125c66ac0ab3de87d72cda87d57d8e2615466c85d6b894c490691be
  | 5, 0 => 0x286965bc27a2a684279348fe26e45e7125cdc3c825cbb32d25bbab07240c804b2344332c20d01d121f530e101f32fb7a1ed3b5bd1e9619cf1e8f79a11e8b725a1e537da91e1727101e0134301c914d181c6d6ad41a9e342e1a2d258119d08b4e189c563e187ee878183ea8491783aafa16e9808e169ce0f116934a44141316e613f80225134596971285800e10eaad54108bad8a0fcf1edd0fa090aa0f502b630f4662f50cd0c5780cb74f460c3d79bd0b42e0ca0aa16e020854d8be07e72da906e1a95c066a21c5063bf61305882dc00579f2ac054d7f51053f19c204fd8e6403d1e663038c4412026f9f9a01ee541401acc3b201824f4c0158887700fada82
  | 5, 1 => 0x510bdc8c505e2c2c503b367a4ddacd2c4d1044bc4c93c71f4c9109f04c778c684b6f9eb74b6a71d94b2e13594a968ca24a304da04998d9b4497a238e4953a9ae489c1316486b1cfe484b789547a55b9946fba8754642ba6d45faf5d845cd896345bf4e4f41e821d6411c8d5e40e5765e40d2d22740a843b13fabb3bb3d7218d63d4ed21c3d2796843bfc7f643be8456d3bc322533bbb389a38a90259386771f73810a0b036e1663435eaaeb735db513135995b243570f9cc33cb84c133628400330268e1324ed5693226eec231ff4bbb3105d4a4302bca6c2f625fef2d7b03ad2d7247bf2d0ad2182cde22022c493c632b6ce9a22acc2a7c2a2d988b29ff113b
  | 5, 2 => 0x861a16f8856549c0850fd12a84bf332e840f327583bf1aae83b184808382cf35834bb8358216220b81d1c56f816fdb26809651fe7df29e8c7dd5be177d8cd0c07d29face7ac8059579a07b94799e480f78f005cf77d73ba37723463576d6040b76c7c8f7764340a5756a473b747e415a73d8d88f7364c8f57327d2f3724e49cb72046dcc71a759fc717e673c6f6b1ba56f2baf846d3a2fbd6c18519f6aa7fd9c6a97ad1366749f8e65d818b9659cc0c6651b57296500cb2f64c69ec46242ee1d6217feb660939ce95eccdb335c20fb2e5baab6d05a25c9e059b27a0c596c76ba58b0d94f58a7ffd9576059aa5745cd52572cc2c857189cca56e41b4953cfab9e
  | 5, 3 => 0xb9b8f349b9b532f6b6ec5d8ab5bbd47db5b0bb41b46bdeb6b464107cb3e4a913b20c5a08b118d12aafaab414af8f542baf62cb9caf4a8d5bae1b1495acfdeeeaacd7ae66ac7884fbac36f99dac271d7aab2da6d6aa427eefa9c37709a5645f5da4c1e843a2f025ffa299c581a28be237a162abe1a1503a329d9f8a0b9b7b6ed69a6ed6ea9a6b25839a0d778e98f61b299817872797fbe480978913fe96a3b7159679e0109480f66f9467612b9451bd4e93afb81993ad51f3930831ff930686a592573aa89236a0d38fae500f8fa7feff8eed1a5d8dc1b59d8d21eb208b4fe9ed8a2de51689b3dc4d88b078a1885d84d78804294f87a46b95869b724a865d1ba4
  | 5, 4 => 0xdf53cc2ddf23b06bded7a52cdd85c7f5dd3606d8dc280f31dbed3bd2db8f8dddd9d45927d95ecac2d93c3214d88ee412d87b8dc1d735fd69d62b13f5d625248ed499ed38d46e93cbd43c3f43d4369f1ad4178d3bd3f513bcd1e92ba8d19a2a79d129852fd11b863fce1dc9aacd909e82cd66cc6bcd4785aacd17c757cb8c50f4ca6d49c8ca328ef0c802d856c7dfe2a4c7bbfdc4c6268b98c61aa4f9c5ee96e7c5cf8508c47c63e2c463816cc3d5b43cc3cab851c3c706eac36958f5c2df4056c2d37e0cc13cf3a9c0e8935bc014eedfbfd5c177bf781382bec1b636be37fa2fbe18e850bcf84decbcc0cbbfbc255a1cbbea86bdbb7e23ebba7f01d0ba21efad
  | 5, 5 => 0xff886361fef5da70fe88bd45fe6f4713fe456eacfe1471fbfd887d0afd18acbefc86db23fc6ab5bffc36dbaffc01c8d0f7a4e35ff6ec7fe9f69a2bdcf62dc90af6013020f5443bdff2d3bdacf09eb8c2ef9ddb95ef5d6fadef50ae28ef4074d7eeecca59eee2c6e2ee3d98ddedb9c09deda18644ed81e13eecd948b2ec3eb058eaa76c55e979e4e4e95cdb2ce9248459e807a7ebe7e5c0d7e79b0bbae798cf64e793db96e6fb141fe6e69ebce6bcdf5de4ab840fe48bb579e2e1f56be0de6811e058576bdfe232acdfd28ebddf9fba5b
  | 6, 0 => 0x982d60f096c61790969b9a509611614095644720934109c08f55a4b08dd009708da380708da21f508d510d208b692ae088ccd6f086e90780854d8be08188225081629d507e3aaba07c0153b0775c2dc0748049506e70f9d06dc1620066ec5e906656068064bfe8e0649c4be06408bf60632d885062d6bb70626c0890600771605ac5937055d1d3704ec6bd504e98d33049bc628048b280d0446120003cc752003cb1e61038c44120377600e035f63080350b0fc0323c98a02eb815e02b1d164023db49b023a6f2001f8e3c20186072c0183c7bc0171221501524d4801319b2900fff5f600efce6a009e3c06005e212f002abea5002256370006ab4700057b64
  | 6, 1 => 0x13758f3c137071a3135e702a135382a213036dec12e9275d12e678f312c11b5312b81a2c1219e7b81213269411f5585011d8ff49115f61a6113c19fd10e5b98610becacb1097ff671085bcce10800ba51036bb9f102ec8320ffff5c80ffd37da0fcd0e420fae1b960f890ced0f76b1f30f74e2910f6d38720f42b7790f0aa3a90efc448e0ef413c60ec1811e0e77fbbd0e4eb37a0e32f4250e0bfb4b0de602b20dda7f9c0d993a4d0d7b70380d300eca0cfa8ab70cde078c0ca5baa20c63ee900c41c4c50c359d8e0bff0b180be391220b87d7e60b84ac820b51c5020b3cfb6f0a627e900a5d49040a39af410a27cf5f0a2130f509f56df009f10bd809857d45
  | 6, 2 => 0x1ab0072d1a9fc4151a9fa87c1a9d15ab1a9a6b131a8f36eb1a89ccf81a7a122a1a48419a1a456a891a1f094019c9c34c192703ca19206814190ec98418fd317d18ebc810187c0be7184e3a2a180f9f65180f822217ed585717a916af179039eb177c5ec21779c0401765252b1764b84e174a2110173fa9a517336b78172b7f491723d52a16fe9ae116f5902a16df7d1716d4d5a216bd0f83169ce0f1165965c4164a977816476c03160dc4eb15eca43015e542d31597ab9c1596fcd815900cc815801206153c135015328dd815320cf0153110d714dc10bd14bd2a3714a2609114889429147ae0b81462264014487f49141fb4e2141a8b4814006c5013b9fa49
  | 6, 3 => 0x25665f992559994d25191d0c249dfbe2249a405124279f7923e6d65423d8f5d323b547aa237a152323715626236e4de82365540f2364a787235c869a233cdc2522f5b4a222aa2e7322a14b83227563ba22487483224069b0223059322209be3221c84bd921a1ec7f219e86b42182f45f2170c2762143b9cf20ec735220e1a95620c5663c2032a89f1fef93231fec09cc1fdcac461f89ab4d1f8422301f7f75471f1c05351eb537991e75ab511e3d79eb1e1727101dd847131db173d31d2c5c0f1cf39b2e1cf2b0081ce92a901ce3a3991ce2aa2a1ccfafe41c17f5e61bee67311bd179c11ba5e9e21b6e9e941b37ef831b270e5b1b17b9951b0a1f5a1b028f57
  | 6, 4 => 0x2f5da9772f1e83072f1c4cf22f196e502f061eb42eb2db122ea20c0c2e9e44e12e7bbffa2e7ab0d22de709742de68fdb2dde1ec22ddbecc42dc5c1592dbe91352d9470a22d5268ec2d3fdda72d1cfc512d1b627b2cbb9e072cb8ab422ca28eec2c49e3cd2b924b772b4d17ff2b3ab83b2b3132c32b2fb5c22adb14f62ad42d3c2a959d852a5ffe192a5bd75d2a4ce32429911345296f168e294ae6cd294a966228f80f6028bfc03e289e439a2894be22287b4376282d9e50282418d827fe4fc227f8c248277434622731420a2701a07f26f346c0267b299626567b952635608a262f927b262c693725fbdcc525bc93af25b2a65325acc081259fe91625715bbc
  | 6, 5 => 0x37273d8e3714462f36ea358236e64bcd36dcc65536bcbb6c3658a8c43643631c3633f52435f4848835ee3d9935b744b335b5cc8035a660a3359b64b53593a2b535752ded3570f9cc354fd38a354c24b83549a8b23541d4f3353b4ef3353178a334f7890734d9b5d634d030963485ec7634772a163431a8b53429c42f34254f0d33c46b1433bed37533b40c6333a9e354338b8d313361253f3361178f3343b30c3339d71232f154f332e7cf7b32e7517c32d75b35329eda5232574f0d324e49e1322ede873216a05c31b6561b31a6b6ae31a48ecd31981c9a3183f37031355234312dbfde30adaeec305e84f7303058332f8bc2022f7f49a72f70907d2f6c20b5
  | 6, 6 => 0x4079c174406e0a5c404eae234031800840231e3a400b19dc4005d11a3feebee13f9f74df3f7793003ef9fa133ea0d23a3e97f4b73e8e6f3f3e7ac3803e7860663e34f0f03e1d2e393db428e83da866043da759893d72d94d3d4ee9f53d2c3b933d2904653cf49bef3cf1ebab3cc3c82d3cb04e1a3c554bdc3c3c892e3c2626f53c0a18893be982c43bd8c2aa3bcac7893b7e7ba13b583e383b1b2caa3b184e8f3b093d093b00b3753b00297d3add7cde3ac7e0843ab1b2463a91ec003a334d9f3a00d73939ceb81b396227a338ec7fe138ebeeec38df7535385d6f123859ce0a3843f370383a79603835923337fc8f5337ec496e37e8d82737c71eb63792ef00
  | 6, 7 => 0x49c0a78f49bd786049b9617e49a6a3a3497b828b4926cee048e97ace48c04c7a489ce1b748988b6f484ceecc47fb775d47c52eb847b8e1e9474fe6b44733f71f472e2fb846a71081468826c546448df8463b088046316038461f9251461f675545bf48c445b6f2d3455c4e624504c39f45025efc44fa51fa44f483f444dfa11d44c3384144a0b0f74458b94743e36ce843dbaae843c0921843bd362043b3d521438f5f6243816441437baac2433f913a431cbbae4315b5a542defb0742ba42f242b6c63542b4eb8a42932feb42684efe42463bc9420c734741c4e54441c3a6dc416bb9a040e6e28540e5765e40e27da440b01c35409611ed40854968407bc428
  | 6, 8 => 0x528122a9526f2d28525c42675252a4135244b442520e067351d7679551abfd7c51ab039e5117361b5107e1f450fece6850fcf3bd50db381e50ca843450b0573150a222fa501701324fe1b20f4fae62e94f884a9e4f7e47274f3af2f44f08e86f4efe62244eca4daa4eca30674e9138264e6afafc4e53ec7a4e434b444e260e6e4e0971c64dee19bd4de77d124dc5c3a14db8cedc4da5f1b44d35cf254d25f0a84d12eb1a4d0c5efb4ccbf3134cbb60574cb8fbb44cac7fec4c9ff1184c37f9774bebbf1c4bd100354baa4b8c4b4b26ad4b4b08714b35e9244b234d004b1cd4854b0794e64ad132ab4a8491614a4e546a4a147aec4a07abab49f2c6d549eaa733
  | 6, 9 => 0x5dc3d3a35d82fb275d5ae60a5d14362d5cddf9e25cc49dea5cbc750f5cb3032f5ca5b56c5c986f9e5c37023f5c2c40ee5bf3e7265bf35eee5bef224b5b2690705b059c215b0103e75ae24dbe5abf78895aa9f5b65a575e325999ad4f599310a4597bdb7d5964dcb85964626e596125235921fdcd58bf9da4589e4abe58990f0f58648f465862001b585c831f57f5a27657ee7252576a5e8b5736a5ed572ab9ae571a729c56e17cb656c7a88556b4fedc56220c73560e722b55d6b37a55685fdc551e0b6654d35977548c962b548310b3547cc44154676f88544aa76a54313138541bd324540dfdb953fb037353d8113353bb475f533c8c27532d0d945301c365
  | 6, 10 => 0x6a326a0e6a1bc5d469d6b61e69c95ff4698e5cd1696842306959889768c36aaf688dc3e1687ea9206859136d685148fe680cab5e67ebc9a867358bf16723921d66dfdbb466ac977966305118662f6a7f6605544c6592be0165078d5a64fd070f64c0be0a63fa8bec63db916e638e365063737a81632306d962f160e462d51f9b62bc02b762b7a09f625605ec62430ba662369e6261ea1c6961b1a57861b1459e618e695e614a6d4060e576b160e08c2260aac30960a276b5608724f56022daba600e995c5ff872515fec58325fb806695fab0bae5fa697055fa50f0a5f85d3145f58f1df5f4f6c675f4761155ece84655ec70bdd5ea2248a5e615ed15e1df307
  | 6, 11 => 0x7243a21e7220028c721f0fbe71dbe4aa71c3eb4e71b31f3371a8a02471a588c47166f7b67141a6e271399c1b71124852705cc7bd7055cdd3704b09d47026dcc46fa72e266f1f67536f112c3f6f10c8df6f0808a76e9cefa96e7721f16e5e40636e56a18f6e218dd66e1b06eb6e16845c6df727216dee9f386ded173d6de6edd06de607376ddceecb6dd107596dc7ee0a6dab8bdf6da0fa126d97749a6d8554ae6d73437a6d293be76d0f14106cf885716ce649a96ce13d526ccb9e116cbfc7176c739ffa6c5a16166c4e0a476be995a26be50d776bb140056b71363b6b5af81c6b4e0f9e6b3d515a6b2e67a26b2602156b1bd2056adffd526ab5fde86a97ad13
  | 6, 12 => 0x7c56cc2c7c2f5f037c2ef6037c087df67bd0669e7bc427aa7ba0130c7b9964d17b840cd67b5fe4637b4bc81b7b458d2e7b2945857b1a95657acdffa47a870eaf79f9483879d78f4379d69f4479aa470979411ce27930e840790da04878f038d378de24d1785ba7d8785a210b7850401477a190ca775cd3977746438f773ff7ad773c401877068bae76ec2e4d76c6b15376a11ba076951a6d767b6aec7661917a765d99e875ebd94c75d4fab575d1a3a375cfbb9575cea2f675a93ef175a8160d759644ab756228977557a23a750992fd74f031ce74ee227874631449744d5c7f743af45773cd701e73c31e55739c6d84739baa2f730b060472a4027f72a02393
  | 6, 13 => 0x86403e97860e52ff85fcba0985f5a13985f17d1485e2137a85a4dbca8594fe0d856cf994853ea28584fdf98984e4226b84c4200b84c3731f84b933da849f618b847f85ce83f5835083aa30ca83a6d1ec8381ce3d83634d06834b10e58323c47283086bc3830264d382fc53c482ca42fc82c0d78382b55fa882851fcc827ddf348255293c8215fc9b81fd3f9581afe4f081a1cc708197ada78160e3c18151cf1f814cb489814a53b9810335cc80e82bc680d06c94808baa51807b5db77fff711a7ffb27667fc804df7fb27c3c7fa429137f7903b07ef627427e8251847e2f512b7dd6ff707daead087d42d50a7d1081907ce52fad7ccef7a97cbf2a247c5895bd
  | 6, 14 => 0x8f8732ff8f6c02418f6760968f20ea038ef6a4778ec343588ebda2d88ea8b7a88e58c5f68df7d1928db6bd5e8d5684b48d4c813d8d003a108cf5e74b8cebe3d48cb496418ca148a88c9bd2098c9b20968c7512ed8c6d700c8c6b8d758c127c2d8bbfad5b8ba0f7c58b923c258b72e58f8b7269bc8b5e84b68b5195478b32e0538b14bbc78b01ad9d8a9ed45f8a9dc6348a5d49018a3822788a2034558a1be60689f454a589cc150989c065f489b58461891a01f48900f07188f6ecfa88e5707f88d9194588c884e488874a168887094c88463b1187c2903987aaf9368789d17987674de1875843e08744174a87338d5986f8564686eaee9886e71b3386ae3f9d
  | 6, 15 => 0x9a359c309a06a60b9a00732a99ddc60599ba71ef99ac0f2999447e5b992232129921fac39905cc46989b7d19980d529c980a8b2997f35ff797cf400a97c8ffe197ac4a589749d0419748f8a4973ef52d96ad412f9679e0109652580195fa2e4a95e3b60a958cb2609577a89b95058bb995031df59481b15c94527309943da96c93c4d21e93872b099367cdce9357947d932c2a9e92fe964492e980a992e8315892b488cb92a5a0af92a3e9d89296822a9289ef149249d6729228167791eebf3091c2e8ce91ab55399182b1c1915e894e914f2f8e91445bf79124aa4c9108725490f530ea90e437f3908fb5fd905e04ce902628208fe9d4a38fa8ebf48fa116e2
  | 6, 16 => 0xa4d3da2ba4ca19c9a4c97d4fa4c1e843a4b0a83da4805ce5a44a303ba3f6f1a0a3eb1aa6a3d4ba93a3a0f7eea39ff7d8a39ef389a397c772a35811f9a34b2628a308b88ca300ae2aa2fe767fa2a45556a269bdf3a1fb674aa19f9cb0a1333a79a12a0b89a0d8cecaa0bc6ec8a0b7d4f7a08f4113a08b3c12a036c7639fef79859f90c28a9f62e7109ed7be309ea512f79e95143b9e93c4ea9e8944a79e7828a09e5653549e259df09e10f69e9dfa2e229df56a049d98fb309d6568d49d5ba4a79d3975359d1f4e0e9d16f19d9d006a249cfc0fd99c4054e89be0b8659b4e21109b4842439b1c9d509b06e4fd9aa01d619a9ece109a8ca8da9a8b7a0b9a5c3d67
  | 6, 17 => 0xae1781dcadf204e2adbaea36ad4bb647ad1c4b2cacf9f685accf8118acc6c9a6ac9ceed5ac832aabac62c452ac355605ac197607abccb5c9aba3acdaab62217cab07d472aaf53b68aaca1f9baac4fd79aac07ef2aab2c1b1aa98ce41aa8f4c3caa805647aa537ea5aa47f052a9a91c4ea98ad456a97181d1a94eed30a9073839a8e9d731a8e82594a8e6d643a8730b80a85db8c8a8487b5da826bb62a819e1aca7ebe87aa78c868ea778104ca72a1149a71d9e2ba716f0c1a7047a4ea6b23ae9a670a01fa660e524a63f1e51a63b682aa6370d9da6110814a6044d7ea60047bba5ec856fa5cb7724a57f7f00a56faea9a56401b6a542cf4ba5227ab0a4f790d2
  | 6, 18 => 0xb69d5129b69b47c3b68d72d4b683dac8b66c1284b661a3f7b645c2fdb63adfceb61d8631b6179338b5e97888b58fb760b55aa4bab545e555b50252ffb4f648e0b4f2d5b5b49d12f1b49190b0b4538b8db433ea05b3f43ca5b3d7d2a3b3c78733b3c02ce2b3a51f76b39fddf2b38a0068b389e01eb36a82e3b369adc8b35a4992b359b6c2b33a6c27b31df2f9b311c247b3118582b2f8b070b2b00de0b2990009b2771baab23ef9d3b23322d9b2025691b1f560b2b1e6fbbcb1a6c933b163a17bb1466518b05c3bcfb03c9f32b011cdb6afa7fbb1af21d7c4af20f0c0aee8a13aaecd8d79aebb1706aeb9f453ae908075ae68d7a1ae66e979ae49e673ae4060fb
  | 6, 19 => 0xbf4b7184bf3f6c1cbf00e956bea44402be6feee0be5ee0e8be37fa2fbe22af3cbe18e850be12f225be09a7f5be099ef9bdea8d65bdb06dc8bd1595acbd031f39bcfc820dbcd40a4ebcc5a1babcac2b59bca22635bc9a2a8cbc6f450abc5f8a0fbc3a0f48bc1e72febc106a32bbea86bdbbcab51abbaad95dbb9bb462bb6ad4f7bb4a7542bb41feb8bb1ce154bafc0d82baf1235ebaccd391baaefa75ba79210bba617e3ab9f5968bb9c319b6b9abfd6ab99e9cc3b998a4a6b9810f83b90d05acb8fac9e4b8f749d9b8c66b45b8a2fa41b89bca1ab82bd7ebb81f24bfb81e3fe6b7e5836ab7e267d0b74f406cb727f398b719226cb706714bb6b0929db6a77335
  | 6, 20 => 0xc7a4256ac7566cefc7059f12c6fba318c6f608d4c6ad8297c695b7a0c673e01ec64c3d92c64be975c63761c1c63254c0c6296a46c622288bc6220edbc5ee96e7c5de6940c5d70d1cc5b152bcc59232d8c590e8f2c4e34ff6c4d0947cc4cc3264c492a0d0c4658e64c4475dacc425ffd7c4240306c3e6f42ec3d76b7dc3d5b43cc3cc9c37c3c729e0c3c72598c3bd0373c3a2acedc39116fcc37a22c0c34a5b32c33fe7d7c2ca7b6fc2c2aac6c2b3d820c27ce8d6c27cb53cc268c593c25306c7c2358451c221b4d5c1ff2f2ec1c919c3c195966cc1453de7c137ac3bc0bf23ddc0557bcfc0415b66bfcb4b8dbf9fd037bf8ec97dbf8e6d4bbf8bc171bf702c47
  | 6, 21 => 0xd1491a2dd124f02bd0e60c87d0c4f109d0b17355d089ed1ed07f1957d072d228d04b933cd03c577fd01121f6cfde84fecf8d461acf72bd72cf2771efcf25b652cf23a5d5cf1d808dceeb1f72cee6338fce9537bdce2edeeece2a7cd6cde117e3cdb4b73fcd67ef74cd2581d9cce35080ccaac6f5cca6e91bcca47783cc9fcad2cc9e644fcc89b31ccc5d4af5cc493d88cba50230cb991c44cb7dc698cb448a40cb427c43cb12610cca811827ca39e814ca347257ca328ef0ca05c197c9f2e190c9f0b72ec9e38dc1c9d7965bc9b5cbe6c9927d75c96e5373c950f217c92f6fcfc8db57b8c8c1293ec875c095c852d836c825de8bc813f1d7c7fd0521c7ca0690
  | 6, 22 => 0xdc91a019dc13210fdbf8620bdbc8f99adbb9671ddb90d7c3db473ea2db33a2eadb144d65dae09d7ddaa1e575da9afbf4da77d84ada6f89dfda3eb7ceda10c66eda0d8518d9e4f134d9d11c9ad9c5cecbd8c9205ad8a0283ed881f047d834293cd8022ff4d6f5e5f2d6a887add69d9437d632af75d5ec2d9dd5d06686d58e6ca4d58d6e68d57aef49d54fc280d54e732fd53e1107d532d6e5d4f6b7add4f58acad4ed3235d4e695cdd4db0361d4d88b98d4b01849d49445c5d45b143bd456678ad4369f1ad4125ce2d3e12a2cd394946bd35c562cd334cb10d2cdaaedd256e860d21f73b0d214a46ad20f2dcbd2066056d19a2a79d185f86fd175a613d167153f
  | 6, 23 => 0xe7ee09aee7a7b673e79a9c5fe7986a41e789d81fe736f196e6d96b5de6c91b26e6bfe0f7e6ba02cce686545be61a5e4ce60323e5e574a298e56c2416e555698de531083ae51c2578e519f5cce4fd896ee3f432f6e3dfbccee3933c0ee37696c3e3645afbe321c221e3211475e30a49ffe2fddb5ae2c42e57e2c245c5e2836677e2541b3fe237ba0be20708b1e1a63e74e1a45e5fe1745bd7e137615ae0de6a77e0c204c8e0a9ea5de02f241fe01fa122dfe232acdfce00a2df8cbdbedf79226edf75c672df6cf85edf180998dea696bfde5f2465de2ed5e8de0f082dde027bf2ddc8ba8ddd65f652dd461a95dd1d24b1dcf1bbe2dcefb9f1dcd518c1dccd0dee
  | 6, 24 => 0xf463d9a5f45dc950f445ca34f4055e4cf3f266edf3e419a7f3df6e63f3c532b3f3c36184f3afc167f361a2fef33c575ef31cced8f22f6b27f1da4e04f172f00bf169ca54f1696a93f15e293df14dca8cf14d4765f14aece2f133cf50f1052001f0767d35f06e2ecaf00a49d9eff536acefd64cf0efb1f81eef4074d7ee3cf113ee08e88aed8d9f27ed7df931ed793592ed7473b9ed2d82c4ed1907d0ecf58e13ece7a4f2eca8f852eca72c98ec265cd6ec1b9541eb876241eb229c51eb18bfffeb151621eb0f7b3eeaf1297fea23b14cea186640ea0ab7f7ea06d679e9ee56c3e9e3e0c7e9a78c85e9767e3fe96abc25e9538f5de869ff34e8558d4be84dbac7
  | 6, 25 => 0xfe8726aefe701126fe663f7cfd887d0afd52ba90fd46f1acfd3ca44ffd27155cfd09bccffd087670fcf95e1efc991785fc45b494fc1f7dccfc1481a9fbc60164fbbcb229fbbc7becfbb2700afb8b42c1fb6a9c71fb0e3c3ffaec0869fa94f864fa922fd4fa9219c2fa4bc541f9d837adf9a3d6b2f9a1ebbff8d65ec1f8c49b62f8c2d342f8c0f03bf8a121a5f8940dedf85ec00bf848cc09f8365ef6f7e75dc7f7e6d8a9f7db8e33f7bcc4e6f7ac272cf76ba7bef7506c6bf6d2208df6b8aa5bf6b7b260f6a715b7f65a7e7cf642c082f5fe09cdf5cf44def5b29f58f5b131a1f5aedfd8f58d57b3f5443bdff5335c60f51b5773f51449e0f4a53baaf469c931
  | 6, 26 => 0xffd11d4fffa63170ff9dfa7fff963ecbff954f98ff7bd783ff51321aff2f924ffecad7edfeb28284
  | 7, 0 => 0x1f3caa081f350dfe1d7245271d6280541cf2b0081ce92a901c30399c1bb7b1301b5d70c11acb43011ac1bd891a9ad4001a89ccf81a15e342198d1d17187c0be717ab5c8b16fe9ae116fc453916f4128c16aae97d169d87c716511fa215632871153d4b47153c135015328dd81461592e13a418a1137071a31345d06a12f96a75111707971036bb9f0f6b99520f55e5e70ddd8bba0d7b70380cab89880c49cf980c41c4c50bfab46a0b93fc150a1a57be09eda13709857d4508b692ae07d8eaf307b6b395068f25a7056b029a05617d22052b9ef5048b280d03cb1e61023a6f200193655d0189dfe5011478a900fff5f600e3b64100d630b7009e3c060074abd6
  | 7, 1 => 0x3d7807d83d3de73c3c7356053bd8c2aa3afe4ed23adc93333ab1b24639b6c7fa398ba7ec389fd28d381238ee37e8d82736f76a3c36bcbb6c355d7c92353b4ef335314e4634954e653485ec7631fcd2723159b109313552343134a1052ffaba632fc0a3d92f5da9772f5b80122f061eb42ea20c0c2e1603ae2de4c7fd2ddd05fd2dbe91352d44b6822d40ec4f2c6f884c2c0dce5c2b3ab83b2b3132c32ae83d9a2a26192b29f33b6229f019f62879bb7b283014b72817c77127b583fd26f346c026c523422627820a25020e8a24cbd9b924b7b93c2493471524402a342324783e231a6f9021944a1520e7a6e220de216a20c7ceb91ffbd2391f6cf0271f4b03c7
  | 7, 2 => 0x64cf1ebe63faa34d6376dd1f6365354d628bf10762893d9b62826b8f61a2ebdf60c80c6860a276b55e4eb7945d90ee285bc2613b5b0103e75acb4def5a75b10a5a1892ad59b3dcd559a400d5586c585f5857fca457effa4d57ee725257a255275798cfaf57106f2555a4495255275d2a548d91d55429929751db05c4511754c950adf28e5051f55a4efe62244e4fd3ad4e3ee1e84dca90854d4a50ad4cb8fbb44c5761014c4466bb4baf10194aac3c5e4a918ead4a2bb35648a6a9db4784563c46b45e44455c4e624556976c4504c39f45025efc43946bb9436637cd433e652b425dde344167f25b40cd68e440aba5a640a2202e3e8df1403e846bc83e68ca9d
  | 7, 3 => 0x8d8a8c868d4c813d8ba0f7c589cc150988d919458802a2ed85f2425885d3f73985499d5884c2aa5684b924de84130f5183bbcd048278c5bc822bf08881fc59fc814a53b981405042806bb2897ea0be717e3f04817e3c06057d2d85b37cad872e7c94154c7c55fc6b7bacb04e7b45b70c7ab0d3ee7a5f5fe379f9483879eb2fb879aa470977b3f91174a02f747411bf13740a8eb773cd701e7200ec8770868cfc7071f1526fa636df6fa262f26f0625646ec4ce346e02d2d36dab8bdf6c8c87bf6be7880d6bb140056ae986db6a8d056669fc827b69dc92b069d936536989d2fe68f5c7996748550066c0853966957a766630511865eca82d652aa09a650c9e9d
  | 7, 4 => 0xa660e524a63b682aa54359cda519d95fa462d94fa3c2c7d4a30e60c1a2fc24f9a1509b81a0a42a7da04b8eb29feb2a979fd860029f3d6c219f139a559e8cb5ba9e41a0309dd2f74c9dc8e2489d8b3b339d6bddf89d5ba4a79d2553389d12e0979cfa0b859cdd72839ccc8d409c4054e89c347dee9be856d19b3437a09b0348cf9ab66e1998ed88009877610997f35ff797d906239745e00b9717d0ff96d6dc1095cbf2f095a507ef936e42ce93504845933dfb0f92e980a992e8315892dcdbcb92d3565392523cb39249d6729230178f918de1a3916b5e0b903cc33f901263298fc752298f7109be8f6a35a38eecf1488ee36bd08ec343588ec3410e8dd615a8
  | 7, 5 => 0xbfed88b2bf3f6c1cbef6e5dfbeb33cf4beae3a6dbe95a0dabe37fa2fbd1595acbc7242d0bc20cec5bc15ff7fbc1088e0bc0666bbbbac5595bb4a7542bac64c1eba127d0bb98ea12fb92500eab923083bb8f3222bb82bd7ebb78cc9f9b6a84430b6046ae4b5c5a580b5a7b4ceb589a0a2b545e555b488f602b433ea05b40197e2b3f6192ab3f43ca5b393d88ab2c28453b2771baab23ef9d3b232840ab1e4753ab14a8104b0753b33b01e7bedaef28b73aee905fbaee4ab0baecd8d79ae66e979ae50a886ada40802ad4bb647aca6e72faca62072ac93a9ffaba3acdaaac07ef2aa42b67ba98fc860a96a8ffaa8b6fcaca8a59f17a7ae170fa716f0c1a7047a4e
  | 7, 6 => 0xed8d9f27ed574803ed25249fecb32c79ec3bca35ea786b8eea23b14ce9cc8088e9a78c85e996aaade990329fe97d3298e86bd3b6e789d81fe5c75c79e5bdd701e2f4e5a6e237ba0be207c0a0e19b6bc8e0c03321df1cb288df036ae0deb8d71fde5f2465ddab8145dd8ca0f6dc6ab97fdbe4cd89db6b2569daaef6e2d9d67bcfd8931c42d6a887add5167136d4930b56d3813a53d2868317d256e860d23e4bf4d0ae602ad0a4dab2ce19c9cecba5b974cb7dadd3c9e38dc1c9cf5bb7c9927d75c8bc96d7c83db53cc8342fc4c7a41044c7750958c673e01ec672138fc56ee521c2ffd9bac2ca7b6fc2a32777c2834b5cc11d4dd5c1149a45c038802dbffd74e7
  | 7, 7 => 0xffc35a45ff9167ddfe89ef3efe7c3bcdfe49da5efdc518eafdb11b70fc1481a9fbb6c730fa8717e3f8500e8ff80400e8f7e75dc7f79a9562f74b0f84f6fbe5ccf5860797f5532017f4ba1757f466ce78f3f266edf35b2501f3579f87f3356bb1f2de5bacf2db931cf2db7d0af1caf9e6f12ee540f0e27a1af0dd7135ef36bc36ee476d15
  | 8, 0 => 0xec3bca35b393d88ab0753b33a716f0c195a507ef903cc33f63faa34d45025efc2f061eb41f3caa08153c135015328dd8048b280d00fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7677a58a828d77a58a
  | 5, 0 => 0x28650d855369052b0666525a1e657d53531a603c577d0302833fa865a15fa76954871a530d091ba41069698b55065b3f731a2885644c53861069844d52970a4c
  | 5, 1 => 0xa610169b3c274c981b0c0484850028770a730653aa641799ab02980454a70061ad0a2783036a29520334691e40a901981a06a6988a1a7d5e0b166962a4277353
  | 5, 2 => 0x2a0c627b8309a89828983c1a1c96984c98401a9b5c984d54604d7d35027d090b33a198623f029b58056e3c986a0ba42b02350428a1831d31630584a27d161b00
  | 5, 3 => 0x66171a3f0633109873335c7c7d007329215486053c836a3c6c9b1a40585c9c669f81a7073f1b0486681c8409891d588e8510a66e4798914d740a72a694276e84
  | 5, 4 => 0x40847d7f0585561e1b048c9453136e3f831aa81f6bac559a711a858c800d1a0a947910163c09a80e679828049483a8730983742a83a840086e04897378548734
  | 5, 5 => 0x3a06565a8339304036d031b1e407a5c52655c75341b0390a8a7130a3c0404351a040d7d7058a153a304883f6158851d6e9d9ba8
  | 6, 0 => 0x13505021c1a331c1c5d070b094e09031a040698580487201530128e0c150b0b240505291a236a020c1d340b0f1a471c651c471a1d01270748022c12061a0902
  | 6, 1 => 0x3053505400b050327061d1315400d40104d692a037e1a0433010c0c0b061c240f2700341a272891401d1c0c6a981d0f09293f0c1f1e1a271c350f06a44d541d
  | 6, 2 => 0x90b0f0b1a351a07a70646554c33293312111a270f0940352a3144012d0c1a0b0c1c11331a471a15310907040f40045c1d49390a07042844911d8e1c37000933
  | 6, 3 => 0x4e350b6f004c0b33951c060c153500352d911a201a5307330103042a020c4e33590a473307271d004d5435171a7e35a6070c0c0036370b09060002030b040b01
  | 6, 4 => 0x50205293e272731091b3c100b072e2f31024d8f4705650f0b20041d1d1e090b071c4020181c0b271a1a0c0c377070053506340c0b40011a36171b3527020211
  | 6, 5 => 0x1c0b051d1d095901051a07310f200c090b04170b1d291c010b1a4d3530404c4d09070f4d0f1c4d88355555244f0c03021c001d0902001120366f2d0b1e15050b
  | 6, 6 => 0x1a030f360700431a0c00170ba1a12a1c33041c4d021d02070705551a3540671c2d162601046aa6274d69011d4d031c012a036f4d0a031034071605312b3a1d1c
  | 6, 7 => 0xc1e040f20054d614e40021c07011c1b0007068f8f5a1a091c0f1c1a50330b0da75d271d1a031c060901471c03064f1c01660c09061a1104051d042a29091a4d
  | 6, 8 => 0x140000735051a00063c91026a1d111a170328051617091a03270f010b33091a4c1a1d1d3707064054351c5309050f1c2b273d010d04335933246b090b1b3f16
  | 6, 9 => 0x1e1a0c2e094d351c1e47126e982b9533031a2847035c1a1e315d3735060b0202093c1b44451c4e07404c04094d00291a063c92923c1a33331b0c0d04051c3101
  | 6, 10 => 0x291b33070b5a0529580c1e1c03121e031a270609051a1a332936043605273720541d1e1c40052a05106e021306000709341e1b000d0b055a5a4ca70b03362a
  | 6, 11 => 0x9041a27290a340635331407200f2a17291c314d11020b401a3f0327271e1c580c01020f475e5e3704051c3130093636271d0609000c03130603331a0b294305
  | 6, 12 => 0xa035c0320980402090527351a0b36301d120a5140372d00004c05035e0c341a3513705c1d27094325050709056e4e4c460a07200036291a3303310400070158
  | 6, 13 => 0x135010920031d0d6d05090d281a2d1737051b103f0a09032258096b022740a1136004550a1509271d40075c001a07401b690729034e053737062a1c0f001c40
  | 6, 14 => 0x705072709382a041c4703a1330b4c3c09362703a431a4a6993300470d01270907091b3747150b054e1a4017070a0b34333d31003c5d0733724c44272d430104
  | 6, 15 => 0xf100d031e270907810c05172a09000b00001b1c090b0727150c1a0b8f02171a353333651e3117063c042d4303180201051c531c061a061627110d62011b1a4d
  | 6, 16 => 0x3302661c0d47090c0c1d301d092017922a00050606076901520d3310120c02120c001e364c060443054704040727160903033c3505061a0a1c200c0a0c3c0f0a
  | 6, 17 => 0x5a5309120665033c093328470c041aa70346400b03090b0e0204308404311d09011b1d650b1e022e061a0307093205001c33981a0f1c033c3c290b570f010904
  | 6, 18 => 0x310ba60403a67e090c3c33330d310d27330f33093b0c0f1c00150f151a1a0653032e1a016a1e4d40091d1d35051a0c3c650d1d283601354b0b0b4d05004a9e9e
  | 6, 19 => 0xf033c1e030908093628090d1d271c1c0a47632033031c5e4e43400c010c4f33096903401707278e1d55180b1d3c011c1a07341d070b400615071a4e03280104
  | 6, 20 => 0x90d479e09094b1c0930984740042b0e2717094e071c4d54031d070447138e040c19090b1d15071e123c33060920034c1a01000d1709011a151d350703690131
  | 6, 21 => 0x53000d1a01070040042a1e071a1504071c030606334d541a4e090940111a353615313f095203011b3f6e0a0b0f1d3c1e055106001a00a7072791533436274b43
  | 6, 22 => 0xd1c2009169205a405020020020197370b0c40021b011c1a0a4f054f3c1a0c241a4d282a1a43951a952707042b1a66671f03094e0a07010b911d1a12090b0373
  | 6, 23 => 0x1335170250012d2a4d16063104290f1a011a0509221a0147468333000b1a11094d3507071b071543274127331a1c096f31020f2a0b04024c01174f400f3c2758
  | 6, 24 => 0x554351c0b091107022740a4181109368536090f0b29594602022b11362b090c0533674067091509012a1c400a1a051c5c200203378e006600420629351a1b1d
  | 6, 25 => 0x4d367d1a04470d07099e0f271211066b056b1a297e0b090b0b5915092d0433151a0009864d176a27021746284e27333317062b0566030602006e0c071d9b5e0b
  | 6, 26 => 0x3c1a8e101c5d0c1c4d66
  | 7, 0 => 0x54604050c0c0506091818011a000704401c12460705040401060605120503030203063003044d0309070c1530070b010717060620030c1c0c0c20051a030303
  | 7, 1 => 0x1050703350603251c0702060209071d471536050b04030305053c032924060305300540031d1d06313c03050106050c03053318240501032005060631050606
  | 7, 2 => 0x70611051d4d1d2a27060300051c020311003c070307052a2a05060315061a03030c031c07043c0b0607034117050f03051c071a0307290f04010541414e4e03
  | 7, 3 => 0x14e331a07040546052e2e0707070309040546240330071c091a040331311d04030204200703300503060003032e041d4d0c2703042406180203050f27310304
  | 7, 4 => 0x2a1a33030646050303470009311147203c07050303090f3507250b0606031524050618090147090415030b0607040625251c0740033c03050120410606050506
  | 7, 5 => 0x30303310103081c4d4d06030503090307030515050b0f0317000201040506110207034d091d04041d05014444050b064d07070317171a0306330730074d0505
  | 7, 6 => 0x60b03050503030403051d290c0336361a350f25000603050b061a47404006020b0527442e400412060606040003051a3c121241051c11030b0403051a030103
  | 7, 7 => 0x20274d06051c4406023303114d0603350703461c0b060503050529174709470235
  | 8, 0 => 0x503050503030605030606060305
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 5 s ws hint
  | 1 => checkCutEntry dom_277 roots_277 5 s ws hint
  | 2 => checkCutEntry dom_454 roots_454 5 s ws hint
  | 3 => checkCutEntry dom_508 roots_508 7 s ws hint
  | 4 => checkCutEntry dom_590 roots_590 6 s ws hint
  | 5 => checkCutEntry dom_622 roots_622 7 s ws hint
  | 6 => checkCutEntry dom_633 roots_633 7 s ws hint
  | 7 => checkCutEntry dom_649 roots_649 6 s ws hint
  | 8 => checkCutEntry dom_658 roots_658 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_659 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_277 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_454 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_508 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_622 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_633 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_658 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_659 goalM u ys) : RunD dom_659 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_659 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 109 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 109 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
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
private theorem z6_408 : ∀ i, 408 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 453 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 453 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192)))) (range_split (range_split (range_split z6_216 z6_240) (range_split z6_264 (range_split z6_288 z6_312))) (range_split (range_split z6_336 z6_360) (range_split z6_384 (range_split z6_408 z6_432)))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 172 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 168 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 172 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72)) (range_split (range_split z7_96 z7_120) (range_split z7_144 z7_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 19 0 = true)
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
def RootG (s : Nat) := ((roots_659.map (· &&& dom_659)).sublists.all
  (rootCheck dom_659 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_659 roots_659 goal_659 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_659

theorem low_659 : Lower dom_659 roots_659 goal_659 10 := S_659.noCircuit

def dom_660 : Nat := 0xffffffffffffffff
def goal_660 : Nat := 0x474f4640474f0200
def roots_660 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_660 : Lower dom_660 roots_660 goal_660 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_659

def target (x : Fin 6 → Bool) : Bool := (5138402941741236736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_660.testBit r.val = true →
    roots_660.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_660.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_660, Avail mask256 roots_660 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_660 hfan 0 roots_660 roots_660 rfl hsup0
  set out := (execN C.gates roots_660).getD C.output 0
  have hout : out &&& dom_660 = goal_660 &&& dom_660 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_660.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_660 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_660 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_660).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_660)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_660).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_660 &&& mask256 = dom_660 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_660 = goal_660 &&& dom_660 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_660, hd63, hout]
  have hncT : ¬ IsConst dom_660 goal_660 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_660 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_660 roots_660 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_660, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_660 roots_660 0 roots_660 from rfl) hwsD
  have hL := low_660 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127252__k11_aux

theorem PEqualNP.Outside.V_meta_127252__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5138402941741236736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5138402941741236736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127252__k11_aux.upper, PEqualNP.Outside.V_meta_127252__k11_aux.lower⟩
