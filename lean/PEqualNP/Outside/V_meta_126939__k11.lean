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
namespace PEqualNP.Outside.V_meta_126939__k11_aux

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

def dom_27 : Nat := 0x44004400440044
def goal_27 : Nat := 0x44004000040000
def roots_27 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_27
def pairsG : List (Nat × Nat) := [(2, 18), (34, 50), (34, 38), (22, 54), (6, 38), (22, 18), (34, 54), (2, 50), (2, 38), (6, 54), (34, 18), (22, 50), (6, 18), (22, 38), (2, 54), (6, 50)]
def r1sG : List Nat := [0x2, 0x22, 0x22, 0x16, 0x6, 0x16, 0x22, 0x2, 0x2, 0x6, 0x22, 0x16, 0x6, 0x16, 0x2, 0x6]
def r2sG : List Nat := [0x12, 0x32, 0x26, 0x36, 0x26, 0x12, 0x36, 0x32, 0x26, 0x36, 0x12, 0x32, 0x12, 0x26, 0x36, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x161616121212]
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc8a405933408bea6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880000000110000001100002000200020002004000400040004
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4462828ba3845c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebdedeeb635c9ca3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_27.map (· &&& dom_27)).sublists.all
  (rootCheck dom_27 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_27 roots_27 goal_27 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 4 := S_27.noCircuit

def dom_56 : Nat := 0x5000500050005
def goal_56 : Nat := 0x5000100040000
def roots_56 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_56
def pairsG : List (Nat × Nat) := [(0, 32), (2, 18), (34, 50), (16, 48), (16, 18), (34, 32), (0, 18), (2, 50), (0, 48), (16, 50), (34, 18), (2, 32), (34, 48), (16, 32), (0, 50), (2, 48)]
def r1sG : List Nat := [0x0, 0x2, 0x22, 0x10, 0x10, 0x22, 0x0, 0x2, 0x0, 0x10, 0x22, 0x2, 0x22, 0x10, 0x0, 0x2]
def r2sG : List Nat := [0x20, 0x12, 0x32, 0x30, 0x12, 0x20, 0x12, 0x32, 0x30, 0x32, 0x12, 0x20, 0x30, 0x20, 0x32, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020]
def goalM : Nat := goal_56 &&& dom_56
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_56.map (· &&& dom_56)).sublists.all
  (rootCheck dom_56 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_56 roots_56 goal_56 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

def dom_86 : Nat := 0x55005500550055
def goal_86 : Nat := 0x55005100040000
def roots_86 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_86 : Lower dom_86 roots_86 goal_86 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 16, 18)] (by decide +kernel) (by decide +kernel) low_27

def dom_101 : Nat := 0x55005500550055
def goal_101 : Nat := 0x55005100040000
def roots_101 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_101
def pairsG : List (Nat × Nat) := [(0, 32), (2, 18), (34, 50), (16, 48), (34, 38), (4, 36), (22, 54), (6, 38), (16, 18), (20, 52), (34, 32), (22, 18), (0, 18), (0, 36), (4, 38), (34, 54), (2, 50), (2, 38), (16, 52), (20, 54), (0, 48), (6, 54), (16, 50), (4, 52), (34, 36), (34, 18), (2, 32), (22, 52), (4, 32), (20, 36), (20, 18), (22, 50), (34, 48), (6, 18), (6, 36), (16, 32), (20, 48), (22, 38), (0, 50), (2, 54), (0, 38), (4, 54), (0, 52), (16, 54), (20, 38), (6, 52), (2, 36), (20, 50), (4, 18), (34, 52), (2, 48), (6, 50), (4, 48), (16, 36), (22, 48), (20, 32), (6, 32), (22, 36), (0, 54), (4, 50), (16, 38), (2, 52), (6, 48), (22, 32)]
def r1sG : List Nat := [0x0, 0x2, 0x22, 0x10, 0x22, 0x4, 0x16, 0x6, 0x10, 0x14, 0x22, 0x16, 0x0, 0x0, 0x4, 0x22, 0x2, 0x2, 0x10, 0x14, 0x0, 0x6, 0x10, 0x4, 0x22, 0x22, 0x2, 0x16, 0x4, 0x14, 0x14, 0x16, 0x22, 0x6, 0x6, 0x10, 0x14, 0x16, 0x0, 0x2, 0x0, 0x4, 0x0, 0x10, 0x14, 0x6, 0x2, 0x14, 0x4, 0x22, 0x2, 0x6, 0x4, 0x10, 0x16, 0x14, 0x6, 0x16, 0x0, 0x4, 0x10, 0x2, 0x6, 0x16]
def r2sG : List Nat := [0x20, 0x12, 0x32, 0x30, 0x26, 0x24, 0x36, 0x26, 0x12, 0x34, 0x20, 0x12, 0x12, 0x24, 0x26, 0x36, 0x32, 0x26, 0x34, 0x36, 0x30, 0x36, 0x32, 0x34, 0x24, 0x12, 0x20, 0x34, 0x20, 0x24, 0x12, 0x32, 0x30, 0x12, 0x24, 0x20, 0x30, 0x26, 0x32, 0x36, 0x26, 0x36, 0x34, 0x36, 0x26, 0x34, 0x24, 0x32, 0x12, 0x34, 0x30, 0x32, 0x30, 0x24, 0x30, 0x20, 0x20, 0x24, 0x36, 0x32, 0x26, 0x34, 0x30, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x161616121212, 0x222222202020]
def goalM : Nat := goal_101 &&& dom_101
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd19745bb0ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xad148d04
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2a802a8000000055000000550000a000a000a000a1100110011001100002a8000002a80000000550055
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x200010300841492e09838e84c0b48cbd9b236f8a84ae0e34e60a78f238cd66d1f67c717b3f4b7fffdfffefcff7beb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffefffdbdffe6fd6c5faed3cafd9b4e36227fa429aee2f01c099be2c26bd9d693a0512c350264b10001000242001902
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x91f20b2f
  | 4, 0 => 0xf5222b96de134d33bebfe8f086e9c2f83e52eb7d359d7af405db203b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x1090
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 4 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_86 roots_86 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_101 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_101 goalM u ys) : RunD dom_101 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_101 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_101.map (· &&& dom_101)).sublists.all
  (rootCheck dom_101 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_101 roots_101 goal_101 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_101

theorem low_101 : Lower dom_101 roots_101 goal_101 6 := S_101.noCircuit

def dom_234 : Nat := 0x3000000030000
def goal_234 : Nat := 0x1000000020000
def roots_234 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_234
def pairsG : List (Nat × Nat) := [(16, 17), (16, 48), (49, 17), (49, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x31, 0x31]
def r2sG : List Nat := [0x11, 0x30, 0x11, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x313131111111, 0x313131303030]
def goalM : Nat := goal_234 &&& dom_234
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf339237ef2a03e152c271d2f
  | 3, 0 => 0xf339237ee0ed30b62c271d2f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000020000000200004000000040000000000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 50 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_234 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_234 == dom_234) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_234 goalM u ys) : RunD dom_234 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_234 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_234.map (· &&& dom_234)).sublists.all
  (rootCheck dom_234 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_234 roots_234 goal_234 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_234

theorem low_234 : Lower dom_234 roots_234 goal_234 4 := S_234.noCircuit

def dom_235 : Nat := 0x3000300030003
def goal_235 : Nat := 0x1000100020000
def roots_235 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_235 : Lower dom_235 roots_235 goal_235 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000000030000, 1, 17)] (by decide +kernel) (by decide +kernel) low_234

def dom_279 : Nat := 0x30000000300000
def goal_279 : Nat := 0x10000000200000
def roots_279 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_279
def pairsG : List (Nat × Nat) := [(20, 21), (20, 52), (53, 21), (53, 52)]
def r1sG : List Nat := [0x14, 0x14, 0x35, 0x35]
def r2sG : List Nat := [0x15, 0x34, 0x15, 0x34]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x353535151515, 0x353535343434]
def goalM : Nat := goal_279 &&& dom_279
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa3f37c7b714a25f24751f3ef
  | 3, 0 => 0x714a25f24751f3ef295a57f5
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
  | 0 => 0xc00000000000020000000200000400000004000000000000300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_279 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_279 == dom_279) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_279 goalM u ys) : RunD dom_279 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_279 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_279.map (· &&& dom_279)).sublists.all
  (rootCheck dom_279 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_279 roots_279 goal_279 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_279

theorem low_279 : Lower dom_279 roots_279 goal_279 4 := S_279.noCircuit

def dom_321 : Nat := 0x33000000330000
def goal_321 : Nat := 0x11000000220000
def roots_321 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_321
def pairsG : List (Nat × Nat) := [(16, 17), (16, 48), (20, 21), (20, 52), (49, 17), (49, 48), (53, 21), (53, 52), (16, 21), (16, 52), (49, 21), (49, 52), (20, 17), (20, 48), (53, 17), (53, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x14, 0x14, 0x31, 0x31, 0x35, 0x35, 0x10, 0x10, 0x31, 0x31, 0x14, 0x14, 0x35, 0x35]
def r2sG : List Nat := [0x11, 0x30, 0x15, 0x34, 0x11, 0x30, 0x15, 0x34, 0x15, 0x34, 0x15, 0x34, 0x11, 0x30, 0x11, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x313131111111, 0x353535111111, 0x353535151515]
def goalM : Nat := goal_321 &&& dom_321
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x71086b2c
  | 3, 0 => 0x3a8ceadd2fe6f371
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000022000000220000440000004400000000000330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xccf0ccf0330f330f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xaaaa5555aaaa5555
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
  | 2, 0 => 0x36b33fc0
  | 3, 0 => 0x7f9f54c936b33fc0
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
  | 0 => checkCutEntry dom_234 roots_234 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_321 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_234 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_321 == dom_321) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_321 goalM u ys) : RunD dom_321 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_321 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_321.map (· &&& dom_321)).sublists.all
  (rootCheck dom_321 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_321 roots_321 goal_321 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_321

theorem low_321 : Lower dom_321 roots_321 goal_321 4 := S_321.noCircuit

def dom_322 : Nat := 0x33003300330033
def goal_322 : Nat := 0x11001100220000
def roots_322 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_322 : Lower dom_322 roots_322 goal_322 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000330000, 1, 17)] (by decide +kernel) (by decide +kernel) low_321

def dom_389 : Nat := 0xc0000000c00000
def goal_389 : Nat := 0x40000000800000
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_389
def pairsG : List (Nat × Nat) := [(22, 54), (22, 23), (55, 54), (55, 23)]
def r1sG : List Nat := [0x16, 0x16, 0x37, 0x37]
def r2sG : List Nat := [0x36, 0x17, 0x36, 0x17]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x373737171717, 0x373737363636]
def goalM : Nat := goal_389 &&& dom_389
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe4f9f100c9d4b8c12182ed50
  | 3, 0 => 0xc9d4b8c19494de502182ed50
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000000800000008000004000000040000000000000c00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_389 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_389 == dom_389) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_389 goalM u ys) : RunD dom_389 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_389 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_389.map (· &&& dom_389)).sublists.all
  (rootCheck dom_389 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_389 roots_389 goal_389 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_389

theorem low_389 : Lower dom_389 roots_389 goal_389 4 := S_389.noCircuit

def dom_390 : Nat := 0xc000c000c000c0
def goal_390 : Nat := 0x40004000800000
def roots_390 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_390 : Lower dom_390 roots_390 goal_390 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_389

def dom_434 : Nat := 0xcc000000cc0000
def goal_434 : Nat := 0x440000008c0000
def roots_434 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_434 : Lower dom_434 roots_434 goal_434 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c00000, 18, 22)] (by decide +kernel) (by decide +kernel) low_389

def dom_438 : Nat := 0xcc000000cc0000
def goal_438 : Nat := 0x440000008c0000
def roots_438 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_438
def pairsG : List (Nat × Nat) := [(22, 54), (22, 23), (51, 50), (51, 19), (22, 18), (55, 54), (55, 23), (51, 54), (51, 23), (22, 50), (22, 19), (51, 18), (55, 50), (55, 19), (55, 18)]
def r1sG : List Nat := [0x16, 0x16, 0x33, 0x33, 0x16, 0x37, 0x37, 0x33, 0x33, 0x16, 0x16, 0x33, 0x37, 0x37, 0x37]
def r2sG : List Nat := [0x36, 0x17, 0x32, 0x13, 0x12, 0x36, 0x17, 0x36, 0x17, 0x32, 0x13, 0x12, 0x32, 0x13, 0x12]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x161616121212, 0x333333121212, 0x373737121212]
def goalM : Nat := goal_438 &&& dom_438
def NN : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdfb919cd70d24c6b608bfe0a35d309802b8e3372
  | 4, 0 => 0xb3a9d3c8b32f42db8ec0360b6610cfd827dc2ece
  | 5, 0 => 0xada99462
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x7313641361038623a753
  | 4, 0 => 0x9873487614a87648765407613
  | 5, 0 => 0x8763
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000880000cc000000440000cc000000000000c0000000c00000880000008800008800000000000080000000c00000440000004400004000000040000000000000cc000000000000c00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1e7b3ffff9ecece7e7b3cf676730c26184c3098613
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdfbed5a92a503c695280000142b56a02876ad0142
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 11 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 0 = true)
def wireS (i : Nat) := if i < 11 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 11
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 4 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 4 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x6a9ffc8c
  | 3, 0 => 0xee92d886e9363177b75a322eada99462a6776e01347059122f024665
  | 4, 0 => 0xcf37ee15ada994627c936e1370352b443d2797c20ea3c466
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3
  | 3, 0 => 0x36a
  | 4, 0 => 0x100
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_389 roots_389 4 s ws hint
  | 1 => checkCutEntry dom_434 roots_434 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_438 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_434 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_438 == dom_438) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_438 goalM u ys) : RunD dom_438 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_438 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
def RootG (s : Nat) := ((roots_438.map (· &&& dom_438)).sublists.all
  (rootCheck dom_438 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_438 roots_438 goal_438 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_438

theorem low_438 : Lower dom_438 roots_438 goal_438 6 := S_438.noCircuit

def dom_439 : Nat := 0xcc00cc00cc00cc
def goal_439 : Nat := 0x440040008c0000
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_439 : Lower dom_439 roots_439 goal_439 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_438

def dom_445 : Nat := 0xcc00cc00cc00cc
def goal_445 : Nat := 0x440040008c0000
def roots_445 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_445
def pairsG : List (Nat × Nat) := [(2, 18), (34, 50), (3, 19), (34, 38), (22, 54), (22, 23), (7, 23), (6, 38), (51, 50), (51, 19), (22, 18), (55, 54), (55, 23), (39, 38), (2, 19), (34, 54), (2, 50), (3, 23), (2, 38), (6, 23), (6, 54), (35, 19), (34, 18), (35, 50), (51, 54), (51, 23), (35, 38), (3, 18), (22, 50), (22, 19), (39, 23), (7, 38), (6, 18), (39, 54), (22, 38), (7, 19), (51, 18), (55, 50), (55, 19), (55, 38), (2, 23), (2, 54), (35, 23), (34, 19), (3, 38), (35, 54), (3, 50), (6, 19), (6, 50), (7, 54), (35, 18), (51, 38), (39, 19), (39, 50), (7, 18), (55, 18), (34, 23), (3, 54), (7, 50), (39, 18)]
def r1sG : List Nat := [0x2, 0x22, 0x3, 0x22, 0x16, 0x16, 0x7, 0x6, 0x33, 0x33, 0x16, 0x37, 0x37, 0x27, 0x2, 0x22, 0x2, 0x3, 0x2, 0x6, 0x6, 0x23, 0x22, 0x23, 0x33, 0x33, 0x23, 0x3, 0x16, 0x16, 0x27, 0x7, 0x6, 0x27, 0x16, 0x7, 0x33, 0x37, 0x37, 0x37, 0x2, 0x2, 0x23, 0x22, 0x3, 0x23, 0x3, 0x6, 0x6, 0x7, 0x23, 0x33, 0x27, 0x27, 0x7, 0x37, 0x22, 0x3, 0x7, 0x27]
def r2sG : List Nat := [0x12, 0x32, 0x13, 0x26, 0x36, 0x17, 0x17, 0x26, 0x32, 0x13, 0x12, 0x36, 0x17, 0x26, 0x13, 0x36, 0x32, 0x17, 0x26, 0x17, 0x36, 0x13, 0x12, 0x32, 0x36, 0x17, 0x26, 0x12, 0x32, 0x13, 0x17, 0x26, 0x12, 0x36, 0x26, 0x13, 0x12, 0x32, 0x13, 0x26, 0x17, 0x36, 0x17, 0x13, 0x26, 0x36, 0x32, 0x13, 0x32, 0x36, 0x12, 0x26, 0x13, 0x32, 0x12, 0x12, 0x17, 0x36, 0x32, 0x12]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x161616121212, 0x333333121212, 0x373737121212]
def goalM : Nat := goal_445 &&& dom_445
def NN : Nat → Nat
  | 4 => 18
  | 5 => 44
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea5216bdd78d70cbd5d0e0dfcb565a54bd4e190bb8f9eb85a07bfe1e8a4002d1881fd32780e887d07e8be8017568429673f7baac686a9a6963efce445cea552f3d56dee10de24494
  | 5, 0 => 0xfd74811aed8af330e5ba16bae3814e4fd5cdb3a9c52678a8bd4fc642bb9f461dac555ecca92de6e0a028d1a99edf984b9d0bc0d793d771658e77310e8adad57e8728467c830386f07ee01ac7796b781e71c2156a6fa1e5c06d10fc3168eabf6168676d3364ce661f6449c3e163efce445a68d3ca4e4ea5a44b71e0dd3ea67aa03535e5903315b5e62bde6a8f1fe7e9651dc7b9bb18109ad713607d28103fbe610e1f8eb70ccae74705de7ea8055eb689
  | 6, 0 => 0xb7c0ca0690aff97987aae4424b1eb4684801a39635d0b83d2df969af26288d391cb7f8291a97c87f135d4ff2
  | 7, 0 => 0x32a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xeed484eee494eee2e4dc9634dc9c34dacc34de9634dad034eee4d4eca0b4ef24b4db9034eee4b4eca0e4ec1684eee4a4
  | 4, 1 => 0xed5c54ec9644
  | 5, 0 => 0xdd5ee1affbbaad41ddc9c9ddd56350776b3203bbd2d01ddad09feedc65ff77a72f76e69941ddb909ddb8c35eef4e1aeeae60d7bbcd5cbddd5ee5
  | 5, 1 => 0xde2ab1af7757217bbab84bfdd5c35dd5c30aeeae68d7bbbd56bddd5c0506dc61a037a70d3bbab8ebfeeead5dd5cb1afbbbab97bbad1ca0eee4b4
  | 5, 2 => 0xeedcb32eeb37357759b86bbab8625eeeab52f7725a17bbab94bdc55645eeeab42f7759ad41baac69dddaab5
  | 6, 0 => 0x77757317bbacdca0dd5c34077755a7778aad7fddd5cbddd5cd5eeeae1a83bb71901dde9c9ddd5cb5
  | 7, 0 => 0xeeeae4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800cc00cc880088008800888800880000000080008000800080440044004400444400440000000044000000440000400040004000400c000c00cc00cc0c000c000c000c0c000000cc00000000cc000000cc00000000cc00cc00000000c000c00000000088008800000000440044
  | 1 => 0xcc00cc00880088cc00cc00800080cc00cc00000000cc004000cc0040cc000000cc0000c800c800c800c8c800c800880088c400c400c400c4c400c400000000c4000000c40000c000c000c000c0c000c000800080c000c0000000008c008c008c008c8c008c000c000c8c0000008c0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefff7ffffbf7ff5efe74facfa23b448bc24f247a03b00cf200eac00038401018b05305dc4bb10008000040800a0000004300004300018005301804b074fff1dbfffc7ff30c7f100fe7c30f008001433000730f77ff0bccffe0cf643d30db81f44f5443800db01804f06425008880200440018305301d44b1
  | 1 => 0xffe7cfacfe2bb4edfe2cfac7e0bb4a9bc2cf247e0bb0a08980f533181fb008800f433001f30efff4ffffba3ff4efe74facfa23b44df38beff05dfcfb9b008e24040b80a08000e430001c30cf380eff0183cf0cf200eac00038408b000e240003800ffe7ffacfe7fb4fbbc7ff24fe7fb0f08800f003001b00
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9d48d596a6a56651108d48622a52640000000000000001000500420a1060eef72b79dd5ad9b62b72a69595a99aee7623319d18d1320a32868514a898df5cd797aeb5767cf5c87938e14707df5cd797aeb57670081084840420889d48d596a6a56651000500420a10601108d48622a52648c4001108400401
  | 1 => 0x73bffeef7bffbfe72b77a6d79fb9fa62b72a69595a99afffffffffffffffff7ef7b7bfbdf7731abfcee73efafc31abfcee73efafcfef77b7dfdfbdfb62b72a69595a99afe767335bdb9d7330a3786c71eb8f830a3786c71eb8f820a32868514a898df5cd797aeb5767cf5c87938e14707df5cd797aeb5767
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28408000a1010002440800081020001840c00061020001440c00051020001040800021030000840800021010000000c0000002000000040000000
  | 1 => 0xd001480d40022034c00880848052031101880c404d2030d01880828062020a014808280220206008808140220200120408000e103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
def wireS (i : Nat) := if i < 32 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 32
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
  | 4 => 40
  | 5 => 116
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd05e156fc31098fe55fb7f1e33f8847db680ba0ce561ae4c94e1c33c40c6933c079b17cbf0f8364b38fd759b1a23e7fa8d38817a7fbc415a6b3586d9f7c0d169344f69f87aae44286fe1faf807a66e3800577fe790536a45c3c634d5b26a0d04b71e0dd4b1eb468467a844c42a8b36940f3d2ef3be656f732a0c7012eff554c2bde6a8f236869901fb033731cb7f8291a97c87f13c6743013796f5513607d28
  | 5, 0 => 0xa1d7fb2ea1970c369fb7cb849d2eec6699c62fc09341c96992abb1f49141c4d590559ab08e356b068d3092bb8d1a595387bb2f9586faf2797ff075437fc8587e7d85648f7ac72aa17ac3dc02790be3d278a6faf76804d65e67fc797c67e776c166d3247d6541788461f325c557f02437529fd44f508e29794aa527934801a39646b6150c467757163e4651dc39e9e8e03826757a32a0c701321e293b3218d4be2f83b62f2b9e382d2b78a6842b5e6c8d2b34197d28c159bd279de08b26288d392566f5eb2562c64e22a6235319bb3a9517f10e4417f0480d15f06b2d15a87a4d13b768aa135d4ff212fdf84f1069b9d00a29e5320732460c067a2273044d9c00
  | 5, 1 => 0xfe7852c1fd11ea45fb545170fb4886c9faf1ba9bf851258ff7a1c593f70039acf600f827f52c5de3f4e00a02f41d0619f23909a7f018d9fdeeed61dced990d72ec665ca7eb080277eadad12ae5fa655add69f1fcdd2f0abbdbc328f3db64de6ad9f5380bd9a2f949d671c875d54ddab9d03eb76dcd212b5cca6b20cac8e28b5ac87bc509c2e62accc02f9debbebc56efb6000642b5acd9cdb4fcf012b38caa23acfe222baaddf281a96e5ac4a80b0c36a7fbc415a7b1b084a726ec4ea5eadc8ca35f5457a347084ea27f8efca2495b8f
  | 6, 0 => 0xf1abf7cbc4b11d54c2e6f103bdf3db0ea63e69889d2eec669b0ebcbc4e55371638103c1232a0c70112fab91d0ce90884
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x73ad5de1ca25c8e9ea5bdc364e85e5c980226c6fe6cab4d2fc
  | 5, 0 => 0xb02b79401521ee09427884a40bc212c5e1110247815178c04094a720030289af7bc01699e128831
  | 5, 1 => 0x2a80f4382a61d00738480300251545120ac020002080509044521aa0802878411
  | 6, 0 => 0x108421042208c42
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 4 s ws hint
  | 1 => checkCutEntry dom_390 roots_390 5 s ws hint
  | 2 => checkCutEntry dom_438 roots_438 6 s ws hint
  | 3 => checkCutEntry dom_439 roots_439 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_445 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_390 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_438 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_445 goalM u ys) : RunD dom_445 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_445 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) := ((roots_445.map (· &&& dom_445)).sublists.all
  (rootCheck dom_445 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_445 roots_445 goal_445 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_445

theorem low_445 : Lower dom_445 roots_445 goal_445 8 := S_445.noCircuit

def dom_495 : Nat := 0xf000f000f000f
def goal_495 : Nat := 0x50001000e0000
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_495 : Lower dom_495 roots_495 goal_495 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 16, 18)] (by decide +kernel) (by decide +kernel) low_235

def dom_502 : Nat := 0xf0000000f0000
def goal_502 : Nat := 0x50000000e0000
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_502 : Lower dom_502 roots_502 goal_502 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_234

def dom_509 : Nat := 0xf000f00000000
def goal_509 : Nat := 0x5000100000000
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_509
def pairsG : List (Nat × Nat) := [(34, 50), (51, 50), (34, 32), (49, 48), (33, 32), (35, 50), (33, 48), (34, 48), (49, 50), (35, 32), (51, 48), (49, 32), (33, 50), (35, 48), (51, 32)]
def r1sG : List Nat := [0x22, 0x33, 0x22, 0x31, 0x21, 0x23, 0x21, 0x22, 0x31, 0x23, 0x33, 0x31, 0x21, 0x23, 0x33]
def r2sG : List Nat := [0x32, 0x32, 0x20, 0x30, 0x20, 0x32, 0x30, 0x30, 0x32, 0x20, 0x30, 0x20, 0x32, 0x30, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121202020, 0x222222202020, 0x232323202020]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1d06f24
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000c000c00000000a000a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1342b353ff7a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7ac8918000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_509 roots_509 goal_509 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 4 := S_509.noCircuit

def dom_510 : Nat := 0xf000f000f000f
def goal_510 : Nat := 0x50001000e0000
def roots_510 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_510
def pairsG : List (Nat × Nat) := [(0, 32), (16, 17), (2, 18), (34, 50), (16, 48), (3, 19), (1, 17), (16, 18), (51, 50), (51, 19), (49, 17), (34, 32), (49, 48), (33, 32), (0, 18), (2, 19), (2, 50), (1, 19), (0, 48), (0, 17), (16, 19), (16, 50), (35, 19), (34, 18), (2, 32), (35, 50), (33, 17), (1, 32), (33, 48), (3, 18), (3, 17), (34, 48), (49, 50), (16, 32), (49, 19), (35, 32), (51, 18), (51, 48), (49, 32), (51, 17), (0, 50), (0, 19), (1, 18), (34, 19), (3, 50), (2, 48), (1, 48), (33, 19), (33, 50), (2, 17), (35, 18), (3, 32), (35, 48), (49, 18), (35, 17), (51, 32), (1, 50), (34, 17), (3, 48), (33, 18)]
def r1sG : List Nat := [0x0, 0x10, 0x2, 0x22, 0x10, 0x3, 0x1, 0x10, 0x33, 0x33, 0x31, 0x22, 0x31, 0x21, 0x0, 0x2, 0x2, 0x1, 0x0, 0x0, 0x10, 0x10, 0x23, 0x22, 0x2, 0x23, 0x21, 0x1, 0x21, 0x3, 0x3, 0x22, 0x31, 0x10, 0x31, 0x23, 0x33, 0x33, 0x31, 0x33, 0x0, 0x0, 0x1, 0x22, 0x3, 0x2, 0x1, 0x21, 0x21, 0x2, 0x23, 0x3, 0x23, 0x31, 0x23, 0x33, 0x1, 0x22, 0x3, 0x21]
def r2sG : List Nat := [0x20, 0x11, 0x12, 0x32, 0x30, 0x13, 0x11, 0x12, 0x32, 0x13, 0x11, 0x20, 0x30, 0x20, 0x12, 0x13, 0x32, 0x13, 0x30, 0x11, 0x13, 0x32, 0x13, 0x12, 0x20, 0x32, 0x11, 0x20, 0x30, 0x12, 0x11, 0x30, 0x32, 0x20, 0x13, 0x20, 0x12, 0x30, 0x20, 0x11, 0x32, 0x13, 0x12, 0x13, 0x32, 0x30, 0x30, 0x13, 0x32, 0x11, 0x12, 0x20, 0x30, 0x12, 0x11, 0x20, 0x32, 0x11, 0x30, 0x12]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x313131111111, 0x333333111111, 0x333333121212]
def goalM : Nat := goal_510 &&& dom_510
def NN : Nat → Nat
  | 2 => 2
  | 3 => 11
  | 4 => 189
  | 5 => 349
  | 6 => 69
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x92e4fe294af5cbc9
  | 3, 0 => 0xea58da5fc3628bf7a96a260aa535e2639624381a8d25dcbb6af45ba227bdfde5230529421fced58e13800af6
  | 4, 0 => 0x64a59c4762e717a76167146d60cd67f65fe6540d5f776fe85de520b65c38a9225bc6fb6d5b15905d5a15859d59fdd45459e99f30595e8010591f143c57dcf495578797ef5300f74952ceb2e852bc70845123135f507e8e9d4fedf7e94eb4fdf44e0f5c954dc586a04c95969f4c5ee7bd4767fdd9465aecb03f81d1533ab2f41a3822225437eff05b376f93f1346cb8ae34079cdf33cc3f1732a994a2319267942afd37d629a4607127d9ed0a25551b962346d7aa2231d772217c64431fd41f251ef792cf1b8269c2194392bf1524e0fb14da381614afd607124be7b10f54128b0d4492ec0c77f9ad093a58b2074a986b04c1fa9f02dccfeb00ed0fa400b992c1
  | 4, 1 => 0xb96115b4b94fd75db897202fb558b072b2130b35b1690bdab089d339ae076a8da7fe90eba59b5d8ca22700eaa1a10824a112823ba0e39df49ff3a1f39f3dd4c59dcb3c949d1a98199d0aad439b7e655c976db3cd9686aa239668df7295872ca59530b2159520dc9594abf12592c9b15a92adae3a929cf01d9173b94c8f1a71de8f0a8bd68e446c518c6c28938b34cd898b163085896a59d48822c6d0879b64e3869b5a2386456cd585456215830cd10d824ed8cc817983837e91e0037d7c26807d3c029d79db3aed78dd6d9e7834573c778775907363938c726388cc71c1e1af714065dc6fce9f556dace3b66c34d7a56b6458e86a77d2d16971168e6643dcd4
  | 4, 2 => 0xffcd5b5efd8cb46dfc719d4afb1c4134fa6269b5fa37078df9c2b8d2f8c2a4c0f7de3307f404e0eef2651bf9f0753309f0528d4aeefc953cee34127eed945849ea17aa42e9f50483e89f0c75e7cc933ae4243613e2ce3e05e16f0a73df20f5e9de2d4aa2dd9f7293db9e3c03db31c3d5d9532881d7a34bbbd6beb780d5bd332cd3bbffd5d0699d26d01764b7cfca7853cf13a518ceafa255cd5e770ecce40cefcc1b8481cb4acb8dc9b9dbf0c99081c9c8a8cbfcc852198ec83a89bbc75a60ddc6f9f27ec6c65b5cc5df4773c5bdfbbac58f6cebc4c1a490c3e90d80c35f02a9c26837d8c24b4335bf31e424bc31cbcfba9dd28e
  | 5, 0 => 0x318817e33134309131319b932f2ce4c72ebd0aca2d5354432cf37a212ad412cc2a15c1992a0574aa27fd556226fa0cb126c3c7322631a7ec25fc220b241dd6472368236322c1c8b6222c86f22194425f209c83ea20663e6b1fd41f251f9e99441dc04d801d29f7eb1c643fef1badbed11b36b9981b17f89e1af8bc111a6586781949df2618ef89d018e62d6218cde52618c8634b186ee2df16dee1981627f86115e919051550360a1407fdb11389eeb61288a49b12705c5f11f56f02110e13280cea7e230cb7d62b0b97e63b0b4af4d20ab08a610a22ecb40798d2a8068cf55c0648b05205c717cb04dbf4bc03c563ed0397bdca03322e5402e8b6690020dfb0
  | 5, 1 => 0x5cd05c305cc923925b15905d5affedf45ae0b2af5a15859d59d686f1598abaa157ff988057809c2656a62267564b80b055dc6ad0549d841a548329e8546044ba5378fe2a532d31da5310b6c551a20fb95123135f50d0dc994fedf7e94f7ee2094ea060354e8f764a4e3ffb534d592d344c728c044c5799184ae809214ac056814a7353d249d849ad496f37a346a8e158459d040c456c01e84524b63a44825901441609da43bb71ab437ac0e641107ce1404b58913fb195513eb18a913bb626923ab2f41a3a69141f396b41ce39540c8a3918f5ca385401ca381749973706671b36c08eca351a93913447937033833e1a335102e83282c71431f8fca931b9c0d0
  | 5, 2 => 0x9170732d90cf9b3090bfcd51905187628ffe68108f23feec8e2c82558db7450b8c45e6ba8b64e1ef8b6454898a62448a89dedcd089a0df498961080e87a59ec48759bc4485ddecf88507592884ef0c2b81a6b23780b42e2e7ea19f7f7e19ebd77b4929707b04e4667a6fa49e788198017863cdea784416b877bc631076cc6eaf745a5e2a7190d9a1711e384f701fa3976ff3b6746fd4c3a16f05525e6ef425966e414d676dfcd5636c9d13216c4d749f6a00d59d69a355fc6980d60a68981611678dfe8d67421e036643dcd465e23de9641efe0a6326ac5962c747a16289a26161714f93613075c65fe6540d5f84b5225f0c8ce35e426eb15dc175435d448045
  | 5, 3 => 0xbb6dfca6bb5d5172bb5abc74bb4a5133ba7da7ffba593820b9dfeedbb959fb96b95605a8b79e618db6e75c00b6a7f02cb5aed00cb51073dfb4fd33adb48541f8b4201f38b414d97ab3e0312cb341214eb18011e3b0e0fc87b089d339b03ff33eaeabef4fae2ae0e9ae27b931abf665d1abaf8a33ab22891cab1cae2daa8373c0a598dd0aa552016ca541197fa3e3c8a0a34d4bcaa2d713c1a1811bb3a0cdd0c39f8132fc9f39d7829ed5b8d59e7730b39d9eca649d0aad439cefc3039cd102099bf50f6f9b6e60229a7047fc99f4b56698dc4ebb983bd00a9741419d972d23f7971ef49396af102996a1d1ba94ac8ee8948a0b1c93972c9f92a36f81921e31b3
  | 5, 4 => 0xe95dff93e89f0c75e838b165e7af3c54e76da126e7637004e6fd72ffe6f5176ee6cc19e7e6648648e48ad369e4243613e30076cce2ce3e05e2334bffe228b961e1b850e3defd89b0de8d5b89de89659bde3d0a1ede2d4aa2dce5803fdc1abbf3dbcb309ada0b0f3dd9b8a1ebd948396dd8b8972bd627a3a2d5bd332cd35b1924d0e28186d0d20239cfec64bccfd39a9bcfca1adbcfc624edce910977ce5e6748cd656d02cd577b45cc3cd03acc387dc0caf5613dca84f8bfca747972ca746339ca1e57b0c99886d8c800de81c707e43bc6f9f27ec5df4773c5a3b5c2c4af0dbac497d876c416da72c3ccb8c4c2500651c1f87b21c1a7d9fabd6f2ffdbbb138c4
  | 5, 5 => 0xfd3a3503fce89614fcd4a58dfc61d2d8fb541884fb09cac1f68b0d4df67a5edef5b9da2df4f68fbdf3dd938bf3cc76ddf3b2cd6ff391c73bf2218ce3f1178445f0528d4af01cd617ef5c5166eefc953cee77d52fed800ac4ed5544a8ed52a035ed343e74ecc20f0fec9367c6ea38e03ce9f50483
  | 6, 0 => 0xd5eca9dad5049d06cea7143fcc3cd03ac5df4773c3ccb8c4c3998ea4c329607dbde43e61bd6f2ffdba593820b7f71e18b79e618db5097816b226600aaeabef4fabc8d743a6a066f0a20b34f19e9958d19e7bf3cf9c3a6681983bd00a97f1f00f97dd264295dcddba81a6b237818bc7f7816d06fd7edf20c87b4929707881980177ee626876513f3b7190d9a15ce01bac548fbb68515552cd44f67d1644864eef448259014213af593fb195513f412cd33c12418b3bb6269239540c8a3641731b2e5ade292d4f00dd29c5ac2a27fd5562272162c8236823631fd8e241193a14b418e62d6218e3986416dee1981695019d12860f9d09463f3002e8b66902c9f56f
  | 6, 1 => 0xf9ec3afef724a98ff033eb2fe49a92e5de3d0a1e
  | 7, 0 => 0xa20b34f129c5ac2a23682363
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
  | 3, 0 => 0xd32138f40141087301a641e301c283330159a8d301a68333015a835301a64363ad4120f4012e424301a67203
  | 4, 0 => 0x1a6b271c8034c862350056789c3a00d32138d401ceb505a8035be4e2d00566e9c3a00d32170d401a652716802b505a1d0069acc4b200d2c468b401a6b503e8034d64e5900694e345a00acf53874
  | 4, 1 => 0x1a71a7168034d662890069ad393a00d35931940159f280e802b3e4e190069b09cc200d3593a2401a6b361a8034be72c5006995218a00d35988e401a5f394e8034a73a2d006995213a00d38eb274
  | 4, 2 => 0x15a6a70e801398161d00567c9c4a00d3598884015939a0e802b50641d006990f93a00ad4148740159f27388034be62450069a0c05a00d359388401a5f2722802b50561d0056a0803a00ac9cc074
  | 4, 3 => 0x1c283016802b27340d0069c09cc200d3424304015a8270e8034d6603500569ac43a00d35a82a4015a82f0e8034d6a0910056a0b83a00d355f27401a643b4e801898161d0056749c3a00d3628274
  | 4, 4 => 0x1a6c2e1a8034d66cc50070a1218200a09c587401c2b301a8034d0482d00505c2c3a00d2f99b1401a6b504680189a161d0069acd97200ad46824401a5f334e802b5060050027342c3a00ad418874
  | 4, 5 => 0x181f270e8035e5ac9d0050909c3a00d39ab274015938d0e8034d8623500696e9c5a00d3424244014242e0e8034d6483500565c343a00d36138d401a682d168034d6a0790050622c3a00d34138a4
  | 4, 6 => 0x15a5310e802b27361d0069ad410200d36ab314015a5270e8034d090b5006bad413a00d341a2e401a6b2d1a8034daac9d0069ad350200a121887401a6b272e8034d69491005662343a00d2f138b4
  | 4, 7 => 0x1a65c85c8034d6a0bd0069ac98d200d34100b401cab50608034d64e5100694e605a00d35a832400f98a10e8034d686c50069ac98c2007c9d087401b6b3e4a8034d69e9d006b4e685a00d35a1a74
  | 4, 8 => 0x1a6b27208034d640350069ad413200d29cd0b401a643e60802b3e4e1d003e729c3a00d32e431401a6427308034e7acb9006999218a69ad4138f5018eb270e8034cb909d0069a0ac5a00e9a68204
  | 4, 9 => 0x159f2706802b50601d0069a09c5a00d33588b401a6848568034e7acc500567c983a00d35958d401a6b31208034cd4e2d0069ad412a007ce588740159fa70e8034e7ac9d0069a1210200c7598874
  | 4, 10 => 0x1a6b311a8034d5a0b9006990f92200d392b27401a68484e8034d64e350069a0c48a00d34242e401a6b2e1a8034d04e450073ad4182007c9c587401c25c8628034d05c450069909cd200ac9ce1a4
  | 4, 11 => 0xd35a8364015a8240e8035dbac9d00695c345a00d356831401a6ca730802e564e6100487cc43a00ad425a4401a6ad04e80243e4e1d0069c9598a00d3424314
  | 5, 0 => 0xd3598a034bc34d6a0b974d6a3413af3d359f275d35972730bc34d6626974d6a0f902e9ac9d01a5d7598a734ba6b51a0b974d67cd13af0d35939a5d35a5be62ba6b51626974d67c9c3ae9ad05f275
  | 5, 1 => 0xd36eb2734ba6b3e48817869ad418ae9ad11f315c35a8310eba60be4e2d74d6629cc2f0d359f245acf938708ba6b504e816b517c9c3aeed359f275e1a6b504eba6b447c9d74d6a3418ae9acc57185
  | 5, 2 => 0x1a6b3e4e9a6b547cc574d6a0f972e97cc45875d35a3a730ba6b527c9d4069c7593a69ad35f275acf93a00eba5f344e2d74d6a8f93ae9ad418a05d2f938b0eba5f27302d78567c9c3ad6a2f98875
  | 5, 3 => 0xd2f939a16bc34d0622d74be62c05ae9629cc0b5acf99270ea034d67c992b3e529c3ae97cc138b5af59f270ebc2b51a0c574d6a0f93ae9ad1d8985d35a93e62a034e3acc534d69af98ad67cc50075
  | 5, 4 => 0x1593980e959f3b4e1d75e9acf93ae9acf93a45acf938702b59f2e4e1d74d684f98ae9ad418815d9a6b3e4eb59f32621d4069ad418269acf97245acf98a90eba6f56a0c574d6a0ed3ae9ad09f275
  | 5, 5 => 0xad45f2748bb74d6626174d68ef922e9a0f988b5d2c539a16bc34d090c574dd7ce13ad67cc53875e1a6b311aba71567c9d76e9ac9cc280acc4c074d341f2716ba6b3e62916b3e62b83a80d2f938b4
  | 5, 6 => 0xd35a43e4eba6b3e4e357969ac9cc2e97c9d20b5015939a0e95a8be6291406990f93a69acf93a35d359f270aba68315c2d6b477c9c3af1d359f275e5b6b3e4ea03856a0c134d6a7418ae9c3593985
  | 5, 7 => 0x7cc538b0eba6fd67c9d4069ad412269acf93935d34243e62a02b505c1d34d690f98ae9acf988d5d2f98a416a02b31341d3569acf93a80d321f314d359f3146b5a3be621d74d090f93ae9a0c538b5
  | 5, 8 => 0xd386b3134ba6b314e354056a0c43a69ad29f315ad01f310eba6fd67cc574d090c572f4d2f9c275d3598ae1aba70d64e694056a09c3a69ad29f275d3593982aa034d67a9d2b407c9c3ae97ce138b5
  | 5, 9 => 0xd38eb5162ba6b517c9d76d67c9c3af2d396b275d386b504ea034d66e9d2b3e4e1c12ead2f938b5dfa6b505cba71d6a29d74d6a1258aedd359f24501a6b505a9a5f2c4e2d7969ac9cd2e9a1218a75
  | 5, 10 => 0xd35982730ba6b27304974d68af93a80b959f274d359f3140bcab3e4e1d7969ad418ae9acc4c075d359f2740baeb3e629d77e9ad418af0d359f275c359f270ebcb4d6a09d74d64e603a80d359e274
  | 5, 11 => 0xd35a84b5cbc34be4e2d74e3acf98af2acf98275e15a8be62bd34d17c9d74d64e683ae9acc58185d359f324eba6b457cc574d68ef902e9c759f275d345f2716bc2b517c9d7869ad418280d75939a4
  | 5, 12 => 0xd376b2730ba6b5098c574be569c5ae97cc500b5e9a5f2740a034d64e6134d6a12d3af0d2f988b5d35a82e0ebcab3e62c174d67c9c0ae9cb593985d35989a0eba5f27402d74d67cc98ae9bd59f275
  | 5, 13 => 0xd359f274cbcf4d6a09d6b3e4e603a80d35a82b4d35a8310eba70d090c574e1acc46ae97cc558b5e7a6b505cbd34be628174d6a0f982e9c7598a75d35a84b62a034d6a08134d6a09c3ae9ad413985
  | 5, 14 => 0xd35a33e4eba6b27302d74be70b93ae9ad4139a5d359f314aba6b537cc540694e605a697ced38b501a6b27349a5f2e4e2d74d64e90c2e9acf98a65e7a6b5062ba6b3e4e9574e5ac9cd2e9ad4df275
  | 5, 15 => 0x1a6b4d629c2b50621d6b3e62c03ae9ad01f275d35a33e62ba5f314e2d74e5ad413af4d3593985acc53980ea034d6a0b9006962605a00d359d274e15a84b62a034d69a9d2b3e609c3ae9acc52185
  | 5, 16 => 0xd359f2700b76b3e4e1d74d64e606ae9acf938c501a539a16802b3e4e1d34d6a0f922ebd35939a5d3593a434ba63be4e2d4069ad418a65acf93875d372b3e4eba6b407cc54069ad413a567c9cd075
  | 5, 17 => 0xd35989a16b5a83e621d4069a0b85a69ac9cc135e9a6b2734b598a7341d74c87cc53ae9acc4c0d5d359f3118a034b1342d00567cc43a69ad25f275d3598a434ba6b27342d6b507c9c3ae98ef988b5
  | 5, 18 => 0xacf938b0eba6b50709d7a69ad413ad6a0c53875e5a6b3e4ea01f27161d34d67ac53a80d34188b4acf93a40ebbf4d67c9d74d6a0c522e9ad4138b5ad418ae0ebd34d662694069a09c5a69ad413a45
  | 5, 19 => 0xd359f313ea034d64e353969aced3ae9ad4242e5acf9c270eba6b505c357a567c9c3aedd2f938b5d386b5060ba6b514e61403e622c3a00d34242e4d359f273ea034d65c3534e8ad413ad67cc52075
  | 5, 20 => 0xd35a8311aba6b3e60816b3e4e1c2a80d3424314d3593a030bcab517c9d4069acc46a69acdd8a75d35a8484ebc34d64e6176e97cc45ae9ad4138d5d35a8b130a034e07c9d34d67c9caa80d3424274
  | 5, 21 => 0x69ad2df275e5a5f3116ba6b514e69406bacf93a00d35a5314d35a63e4ebcb4be4e2d74d66280c2f2ad45f31501a6b4a4e9a6b5090c56b3e589c3af0d3598985
  | 6, 0 => 0x1a6b507cc54069acc539a500034d67cc50069ad41f27501a6ed67c9d4000d359f27401a72d67c9d4069acf939a501c34d6a0c54069acf98b0501a6b314e6174d67ced8a7601a6b3e609d4069acf9887501a6b3e4e1d4069acf93985
  | 6, 1 => 0x1a6b517cc54069c35a831501a6b517c9d7969acf98a76d386b3e629d8069acf9627501a6b3e709d4074d359f2750159f314e1d4000d2f988b401a6b3e62914069acf938b501a6b50629d4000d2f938b401a6b3e4e914069ad418ae5
  | 6, 2 => 0x1a6b477c9d74d6a0f98a7601a6b3e629d4000d3598984d396b3e629d8069acf98ae500034d64e610069acf9da75d359f314e698069acf9727501a6b3e628174d67cc53876d359f314e618070d359f31501a6b3e4e814070d359f275
  | 6, 3 => 0x1a70d67c9d406dd359f31501b74d67c9d4000acf988740002b3e4e1d0000d35a8314d359f38629dba69acf98a76d359f314e2d8000d35a827401a5f314e2d74d67cc53a4600034d6a0b90000d35989a401a6b477cc54000d35939a4
  | 6, 4 => 0x34d67cc53a06e1a6b3e629db4d6a2f98a7601cb4d67cc54072d359f275
  | 7, 0 => 0x1a6b3e629d4069acf98a00d359f274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x10001000f000f100010003000310001000100010000f000f000f0000f0000000f0000e0000000e0000a000f000f000030003000300000000f000f00000000f000500000000f000000000000c000c00000000b000b00000000a000a00000000500050000000030003
  | 1 => 0x50000000000004000e0004000e4000c0004000c40004000f000f40004000c000c4000400040004400040004000030003000300033000300030000300030001000130003000000003000100030001300000003000020002000200021000f0001000f1000300010003
  | 2 => 0xa0000000f000fa0000000a0000a00000000000080008000800085000f0005000f5000f0000000050005000f000f50005000d000d50005000500055000500050000500050004000450005000000005000400050004500040004000450000000f00005000000050000
  | 3 => 0xc000c000e000ec000c000c000cc000c000c0000c000c00040004c000c00000000c0004000c0004c0000000f0000c0000000c0000b000b000b000bb0001000b0001b000100000000a000f000a000fa000f0000000fa000a000f000fa000a000a000aa000a00000000
  | 4 => 0xe000e000e000ae000e000e0000e000e000c000ce000e000a000ae000e00000000e000c000e000ce000a000e000ae0000000e0000d000d000d000dd000d000c000cd000d00000000d000c000d000cd000c000c000cd0000000d0000c000f000c000fc000c000f000f
  | 5 => 0xf000a000a000af000a00000000f0005000f0005f000500000000f0004000f0004f000400040004f0003000f0000f0001000f0001f0000000f000ff0000000f0000f0000000e0000f0000000c0000f0000000a0000f000000050000f000000000000e000e000e000e
  | 6 => 0xf000f000a0000f000f00080008f000f00050005f000f00050000f000f00040004f000f0000000ff000f00000000f000e000f000ef000e000e000ef000e000c000cf000c000f000cf000c000e000cf000c000c000cf000c00000000f000a000f000af000a000f0000
  | 7 => 0xf000f000f0000f000f000e000ef000f000c000cf000f000c0000f000f000a000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x50a7702693fc0f71004702083e40d30000302003c4093f5fff0affffe8fff5fff08ffcfe86df5ffc08ffc3a86cd5ff70a7f7fe0f7901c7021c3e60d350a7702693fc0f70022302013dc09700000020030009240a3000610180245085702683e40f35085400680200600022302013dc0971004702083e40d3
  | 1 => 0xf5ffc08ffc3a86c65e3808e3c1882c70a7f02e9bfc8ff60a3800e181882c20228008181880c200080080800808921c7471c3e74d38218047143034928218347143c74938218045140034000200347003c5493020004700301492921c4451c023440f5fff0affffe8ff901c7021c3e60d3
  | 2 => 0x5aa77f7693fd7f70a000f5000017000a000f5000017004dc10b862400320f5fff0affffe8ffa55880896c0280870a7f02e9bfc8ff60a3b02e1bdc8bf2022b0281bdc89f200080280b0089a20228008181880c200080080800808202280281b1889e20228008181880c000000200300092000000200300092
  | 3 => 0x7de7cb8ebc38b6c6de38b8e3c18b2c2d408b882c00b082d628b883c18b0c2d408b882c00b0828228b081818b0c08000b20030039208000b000000300dfdd7ff7e7e77f30a003f7003c57930a000f500001700ffffffdffcfff6dffffffdffcfff6ddfff7ff7f7ff7f7dfdd4fd7e4237608f580fd16403700
  | 4 => 0xffddcfdfec23f68af588fd96c03f08effb8fdf7c1bf2cffddcfdfec23f68af588fd96c03f086fe38fde3c19f2cdfdd4fd7e4237600a000f5000017006de3bbae3fdcbbf6de38b8e3c18b2c2d408b882c00b086de38bae3f18bbe6de38b8e3c18b2c08000b200300392fdfffb8ffcfeb6d7de7fbaebffcbff
  | 5 => 0xdfdd4fd7e4237608f580fd164037002a22bf781bddf9f2a008f580801f082a228f781b19f9e2a228f581819f0c8a180f7143037920a003f7003c57935aa77f7693fd7f70a000f7003017920a000f5000017000a000f5000017000a000f5000017000a000f7003017920a000f500001700ffffcfdffc3bf6c
  | 6 => 0xaf588fd96c03f08efd98fdf6c03f28af7abff97fdff9faf588ff96f03f9aaf7a8fd97c1bf0cffffffdffcfff6daf588fd96c03f08ffffcfffff3bffeffffcfdffc3bf6ceffb8fdf7c1bf2c6fe38ffe3f19fbe6fe38fde3c19f2c6fe38fde3c19f2c2f408fd82c01f08dfdd4ff7e7237f28f580ff16703792
  | 7 => 0xaf588ff96f03f9affffcfdffc3bf6ceffb8fdf7c1bf2caf588fd96c03f08ffddcfdfec23f68
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xefeeefefddefef76da60eadd0c3c53498606a99043811aee8ede6ddaeee7088004a09002801000000000000000a668e9464dac6e62ca00ca4d082c43a668e9464dac6e6a668e9464dac6e6a668e9464dac6e68248e1420d2c2a42428a84445a86622428a84445a8662824041020804084242008044080442
  | 1 => 0x511712192251118925151122a1418c925151122a1418cb679f9566fbc7ee9259f1522f3c3ac925151122a1418c925151122a1418c6da60eadd0c3c536da60eadd0c3c53498606a99043811498606a990438116da60eadd0c3c5365260a0d40c1452242008044080442498606a99043811498606a99043811
  | 2 => 0xa668e9464dac6e62428a84445a86620000000000000000008a0400528220dbd757bbba5799d599716b9b253919fffffffffffffffdbdff7fbbf7fbbddbd757bbba5799ddbd757bbba5799ddbd757bbba5799d599716b9b253919d357531b2a5519cd357531b2a5519cf77ffb5f6ffd7fed357531b2a5519c
  | 3 => 0xb679f9566fbc7ee9259f1522f3c3ac9259f1522f3c3ac925151122a1418c1011101022101089259f1522f3c3acb679f9566fbc7ee9259f1522f3c3ac6daeaeedd5ebe736daeaeedd5ebe73498606a990438112ca8ace4d5aae63088004a09002801a668e9464dac6e62428a84445a8662000000000000000
  | 4 => 0xb679f9566fbc7eeb679f9566fbc7ee9259f1522f3c3ac3439b85467b876a101110102210108b679f9566fbc7eeb679f9566fbc7eeb679f9566fbc7eedbdff7fbbf7fbbddbdff7fbbf7fbbd599716b9b253919d35ff35b2f7d3bcd35ff35b2f7d3bcd35ff35b2f7d3bc9ad9f5f2bf3ebadb679f9566fbc7ee
  | 5 => 0x753fba5d67f977a511712192251118fffffffffffffff599716b9b253919f77ffb5f6ffd7fed357531b2a5519cfffffffffffffffffffffffffffffff77ffb5f6ffd7fef77ffb5f6ffd7fef77ffb5f6ffd7fed35ff35b2f7d3bc753fba5d67f977ad357531b2a5519c511712192251118b679f9566fbc7ee
  | 6 => 0x7dbfbefdf7fbf7b599fb6f9b77bb39dbd757bbba5799ddbd757bbba5799ddbd757bbba5799d599716b9b253919599716b9b253919f77ffb5f6ffd7fef77ffb5f6ffd7fed35ff35b2f7d3bcf77ffb5f6ffd7fef77ffb5f6ffd7fed35ff35b2f7d3bc511712192251118f77ffb5f6ffd7fef77ffb5f6ffd7fe
  | 7 => 0xffffffffffffffffffffffffffffffdbdff7fbbf7fbbddbdff7fbbf7fbbd7dbfbefdf7fbf7b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14204284043081861020c2021440c28810410104206084081080800040000600008000080000
  | 1 => 0x12440c70810a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
  | 4, 0 => 0x7d29f77677d733b277ab581076cc6eaf769071e076324c6871357f7f6fd4c3a16bcef3306a184b8e6a00d59d67c49d3467816d0d662b74ff649ff778648a8971604727f75e426eb15e3a7d5c5967ef1057809c26564b80b053499bb6520c26254fc61e244de7f9894c57991848ce731645a1577244622fac4213af5941a082df41107ce13eeb7bbe3e7fab1b3e729b8b3bb626923afb988739071d693447937030df10952d5354432a8187ce2a27858f29c5ac2a29236c18288f603927544951269d788f2631a7ec2368236322c5e351208eaf611a31269a18a970781582dd7b13a21bb31032d8170e080de60d2a0da10bf4615907ad194703ee002f02bf5b9f
  | 4, 1 => 0xfb541884f839c86cf64f3f5ff4f68fbdf3c4fcc7f2f0f08dec9a649eec9367c6e9d2a2ade48ad369e39a5281e37519e6e18f4c9cdfb0b148df36c0e5df0f53c8dd72bc97dc1abbf3db9e72eed5a1b4ffd04c131acfec64bccef5f35bcd577b45cc3cd03acc2ee50ccb1f2d57c44ddf8cc43370c2c3ccb8c4bdd5e7fbbd6f2ffdbd0578f3bb6dfca6ba87d195b79e618db6e75c00b51073dfb5097816af3fa56faeabef4fade11054ac3dd9e4a6512abaa3e3c8a0a37820e09e9958d19d3d0f5a995e46fa983bd00a9577faa59568149d8e804f978e03278b8cf7fd278b4c94f2882a3ae587a59ec485635ae684f38efa84ef0c2b83d9af478210db457e960633
  | 4, 2 => 0xfda1b109fd72d7d3fcacc826fc61d2d8fc246cd9
  | 5, 0 => 0x3ddc35b33d6a2bf63d1e17913c12418b3b9141d33afb9887385685703826e57037e5a0aa370ca32f3641731b3533b90c30f39e0c30734a602fe3ea542e5ade292d7eeb8f2d4f00dd2a96154529c5ac2a299344c229553fcd2868e8522819c8d7277e326d272162c826366b0823a32dd4238780b22335bbfb22a13ab62286da2e220b5f8b21758165215644d821509458213615912120a9a61ff98fe71fd8e2411fa767ed1f979d7b1ecc6ba61d45a50d1c46a1cc1c1af09b1a2f5e22193a14b418e398641767c918165882f715bd67d413d1d55b12860f9d123b019211a87d99110a40510cc59cb60cb5412d0b397d8309463f3009277e3606bce00e02c9f56f
  | 5, 1 => 0x6e95b5e86dc8d2db6d8181e96c043db96a22e8046a151a6b68ae20d9676b4a146723f9226680790f65a6b4f2656a15aa617fae2a61707de6604868f26022f0485ff660345dd0d20b5d686e0d5cd4521e5c7a357e5c031efe5b22256359eae02b596e3f8c57b2db94570ae546561cacb755a5963755941e74554176a454fde8fc547a45c9544698cd52d014cb515552cd511ddf484f3695ad4ef2245d4ee3eddd4e9cda914e89c82c4e717fcf4c2d6ca44b823f014b5405dd4b33e6b74ae3d7b6483f51ca482c3f65479041c845cfe3dd45cceebe459eb59a457f77b244f67d1644d65df044864eef429e89fd4213af5940c69ce63f767e913f6f65f73f412cd3
  | 5, 2 => 0xab4d4c84aa8be8e0a7898e70a6bc4dc7a5f808d3a589bdeca4efc3bda42e6019a4276450a32e8ad0a2529836a20b34f19e9958d19e4f78d69dc9db899cff5a819c3a66819b2ac55597f1f00f95dcddba958187b394cd3c8e946b4a2293e4648690d9ded8903c65978e9f426a8e0dc15b8e06133a8e03278b8dfc26508c3b75bf8a7c561188df7b5b88c0a66188a84b90887fcd94879e9d898711b6f58281f29482631d9a822244cd81d4eb5b7f609a3d7edf20c87ec156b17d29f7767b77629479cf7dbc78a726fa7833f4f877ee6268777bc116767d2c5e76513f3b76324c687562db257551ae5d7371f4f572499e3371d66c317000dec36fde5ed16f0ba9a0
  | 5, 3 => 0xdc4a32a1dbe02d36dbb15400da62e906da104136d9020779d8bc8d19d86101bbd807ff3fd7dfce02d6d9168fd697d1c9d6312362d61ae2fed5eca9dad507a5b6d5049d06d3776afdd2ebb715d2a47eb2d20378f4d1366992d07be077d03a4902d01bdb6acff60f9fceaa1cefcea7143fcc8e2e4ecb0c9681cafaaaa6cad8e0cbca54b18fc8d09416c8ad8f18c863e8f4c785f829c628ff74c5ef539ac20ec18bc1286f62c03d77a2bfb7845dbf91cad3bd4dcff5ba726241ba612f91ba3db9f3b9ca29bdb99eaa15b8c2b77bb69d7c05b5882720b5097816b48869b0b2eaa4feb2652eb4b226600ab17a36f4ade71737ac8d1c37abd6b4deabc8d743ab9ea246
  | 5, 4 => 0xfa29ffa4f7750d0cf6b38b35f67bf6cef37fcf25f2f0f08df233c429f1c61295f1b9e82ef090664df056026ef01e6e07ef59fb74ee963a2cee3aad09edcb29eded5afbc6ed14a2aeecb63afceb6889ceeb5c5f67ea32dd86e8e3c66fe8a3e72be890d4c6e815d9aae7b81cdbe70f74eae6b719e7e658b235e55b1277e53af351e4eae450e49a92e5e2863da8e23db5fde20edcc7e15a9414e0b1ec23e06dc9fde0689804dfa5c234de3d56c9dda4fc05dc991eb9dc786bc5dc758ff4dc627d8f
  | 6, 0 => 0xdc4a32a1cff8645ba5c474569e4f78d69129212b57b2db944d4a25cd4b5405dd4ae3d7b6459eb59a2d7eeb8f2a6be8d126366b081f979d7b147fef4809277e36
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8145384a50140d41427415437216a29405381e572a47385a009ca810565548c5095c050020014e1
  | 4, 1 => 0x500a000c271c0074382a72808028eb89d001a4e00800a580202800b039870157058543294e13a805
  | 4, 2 => 0x1004a1
  | 5, 0 => 0x28080004275800004001180020940001c231940002c83280a70846770465004053814401403204e5
  | 5, 1 => 0x3802151c00280a1094005142708ca0084a53842429c85694a500ce01846301ce018c0501ca3710e7
  | 5, 2 => 0x18000004e0005a008404184a01942a00d45384610046701c853800724020084632494120ca53ac20
  | 5, 3 => 0x194052854029ce109ce002805004851c00000405396075146e029a7034e82840b38460000200140e
  | 5, 4 => 0x7116338ca0080e7204ee80060000005402301c2050401014e12286128c0a
  | 6, 0 => 0x180010040118c6018401
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_235 roots_235 5 s ws hint
  | 2 => checkCutEntry dom_495 roots_495 6 s ws hint
  | 3 => checkCutEntry dom_502 roots_502 5 s ws hint
  | 4 => checkCutEntry dom_509 roots_509 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_510 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_235 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_495 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_510 goalM u ys) : RunD dom_510 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_510 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_510.map (· &&& dom_510)).sublists.all
  (rootCheck dom_510 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_510 roots_510 goal_510 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_510

theorem low_510 : Lower dom_510 roots_510 goal_510 8 := S_510.noCircuit

def dom_558 : Nat := 0xf0000000f00000
def goal_558 : Nat := 0x50000000a00000
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_558
def pairsG : List (Nat × Nat) := [(22, 54), (22, 23), (20, 21), (20, 52), (55, 54), (55, 23), (53, 21), (53, 52), (20, 54), (20, 23), (22, 21), (22, 52), (53, 54), (53, 23), (55, 21), (55, 52)]
def r1sG : List Nat := [0x16, 0x16, 0x14, 0x14, 0x37, 0x37, 0x35, 0x35, 0x14, 0x14, 0x16, 0x16, 0x35, 0x35, 0x37, 0x37]
def r2sG : List Nat := [0x36, 0x17, 0x15, 0x34, 0x36, 0x17, 0x15, 0x34, 0x36, 0x17, 0x15, 0x34, 0x36, 0x17, 0x15, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x353535151515, 0x373737151515, 0x373737171717]
def goalM : Nat := goal_558 &&& dom_558
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x81d38b60
  | 3, 0 => 0x62c6456453eba24c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000a0000000a000005000000050000000000000f00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf0f0f0f00f0f0f0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9999666699996666
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xa264f3d8
  | 3, 0 => 0xa264f3d834754a2b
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
  | 0 => checkCutEntry dom_279 roots_279 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_558 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_558 == dom_558) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_558 goalM u ys) : RunD dom_558 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_558 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_558.map (· &&& dom_558)).sublists.all
  (rootCheck dom_558 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_558 roots_558 goal_558 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_558

theorem low_558 : Lower dom_558 roots_558 goal_558 4 := S_558.noCircuit

def dom_559 : Nat := 0xf000f000f000f0
def goal_559 : Nat := 0x50005000a00000
def roots_559 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_559 : Lower dom_559 roots_559 goal_559 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00000, 5, 21)] (by decide +kernel) (by decide +kernel) low_558

def dom_594 : Nat := 0xff00ff00ff00ff
def goal_594 : Nat := 0x55005100ae0000
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_594 : Lower dom_594 roots_594 goal_594 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 16, 18)] (by decide +kernel) (by decide +kernel) low_445

def dom_599 : Nat := 0xff00000000
def goal_599 : Nat := 0x5100000000
def roots_599 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_599
def pairsG : List (Nat × Nat) := [(34, 38), (34, 32), (37, 36), (39, 38), (33, 32), (37, 38), (34, 36), (35, 38), (33, 36), (35, 32), (37, 32), (39, 36), (33, 38), (35, 36), (39, 32)]
def r1sG : List Nat := [0x22, 0x22, 0x25, 0x27, 0x21, 0x25, 0x22, 0x23, 0x21, 0x23, 0x25, 0x27, 0x21, 0x23, 0x27]
def r2sG : List Nat := [0x26, 0x20, 0x24, 0x26, 0x20, 0x26, 0x24, 0x26, 0x24, 0x20, 0x20, 0x24, 0x26, 0x24, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121202020, 0x222222202020, 0x232323202020]
def goalM : Nat := goal_599 &&& dom_599
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd942fcfb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000cc00000000aa00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x130b3565ffbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7b48548000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_599 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_599 goalM u ys) : RunD dom_599 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_599 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_599.map (· &&& dom_599)).sublists.all
  (rootCheck dom_599 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_599 roots_599 goal_599 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_599

theorem low_599 : Lower dom_599 roots_599 goal_599 4 := S_599.noCircuit

def dom_600 : Nat := 0xff000000ff
def goal_600 : Nat := 0x5100000000
def roots_600 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_600 : Lower dom_600 roots_600 goal_600 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_599

def dom_604 : Nat := 0xff000000ff0000
def goal_604 : Nat := 0x55000000ae0000
def roots_604 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_604 : Lower dom_604 roots_604 goal_604 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_438

def dom_612 : Nat := 0xff00ff00000000
def goal_612 : Nat := 0x55005100000000
def roots_612 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_612 : Lower dom_612 roots_612 goal_612 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_509

def dom_613 : Nat := 0xff00ff00ff00ff
def goal_613 : Nat := 0x55005100ae0000
def roots_613 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_613
def pairsG : List (Nat × Nat) := [(0, 32), (5, 21), (16, 17), (2, 18), (34, 50), (16, 48), (3, 19), (34, 38), (4, 36), (22, 54), (22, 23), (20, 21), (7, 23), (6, 38), (1, 17), (16, 18), (20, 52), (51, 50), (51, 19), (49, 17), (34, 32), (49, 48), (37, 36), (22, 18), (55, 54), (55, 23), (53, 21), (39, 38), (33, 32), (53, 52), (0, 18), (0, 36), (2, 19), (4, 38), (34, 54), (2, 50), (1, 19), (3, 23), (2, 38), (16, 21), (16, 52), (20, 54), (20, 23), (5, 23), (6, 23), (0, 48), (1, 21), (6, 54), (0, 17), (16, 19), (4, 21), (16, 50), (4, 52), (35, 19), (22, 21), (37, 38), (34, 36), (34, 18), (2, 32), (35, 50), (51, 54), (51, 23), (33, 17), (22, 52), (1, 32), (49, 21), (35, 38), (33, 48), (5, 17), (4, 32), (3, 18), (20, 36), (53, 54), (20, 18), (7, 21), (53, 23), (49, 52), (22, 50), (22, 19), (3, 17), (5, 36), (20, 17), (39, 23), (34, 48), (7, 38), (6, 18), (6, 36), (39, 54), (49, 50), (16, 32), (49, 19), (37, 21), (20, 48), (22, 38), (7, 19), (37, 52), (33, 36), (55, 21), (35, 32), (51, 18), (55, 52), (37, 32), (53, 36), (55, 50), (55, 19), (51, 48), (53, 17), (39, 36), (49, 32), (53, 48), (55, 38), (51, 17), (1, 23), (2, 23), (0, 50), (2, 54), (0, 19), (4, 23), (0, 38), (4, 54), (0, 52), (0, 21), (16, 23), (16, 54), (5, 52), (6, 21), (20, 38), (1, 36)]
def r1sG : List Nat := [0x0, 0x5, 0x10, 0x2, 0x22, 0x10, 0x3, 0x22, 0x4, 0x16, 0x16, 0x14, 0x7, 0x6, 0x1, 0x10, 0x14, 0x33, 0x33, 0x31, 0x22, 0x31, 0x25, 0x16, 0x37, 0x37, 0x35, 0x27, 0x21, 0x35, 0x0, 0x0, 0x2, 0x4, 0x22, 0x2, 0x1, 0x3, 0x2, 0x10, 0x10, 0x14, 0x14, 0x5, 0x6, 0x0, 0x1, 0x6, 0x0, 0x10, 0x4, 0x10, 0x4, 0x23, 0x16, 0x25, 0x22, 0x22, 0x2, 0x23, 0x33, 0x33, 0x21, 0x16, 0x1, 0x31, 0x23, 0x21, 0x5, 0x4, 0x3, 0x14, 0x35, 0x14, 0x7, 0x35, 0x31, 0x16, 0x16, 0x3, 0x5, 0x14, 0x27, 0x22, 0x7, 0x6, 0x6, 0x27, 0x31, 0x10, 0x31, 0x25, 0x14, 0x16, 0x7, 0x25, 0x21, 0x37, 0x23, 0x33, 0x37, 0x25, 0x35, 0x37, 0x37, 0x33, 0x35, 0x27, 0x31, 0x35, 0x37, 0x33, 0x1, 0x2, 0x0, 0x2, 0x0, 0x4, 0x0, 0x4, 0x0, 0x0, 0x10, 0x10, 0x5, 0x6, 0x14, 0x1]
def r2sG : List Nat := [0x20, 0x15, 0x11, 0x12, 0x32, 0x30, 0x13, 0x26, 0x24, 0x36, 0x17, 0x15, 0x17, 0x26, 0x11, 0x12, 0x34, 0x32, 0x13, 0x11, 0x20, 0x30, 0x24, 0x12, 0x36, 0x17, 0x15, 0x26, 0x20, 0x34, 0x12, 0x24, 0x13, 0x26, 0x36, 0x32, 0x13, 0x17, 0x26, 0x15, 0x34, 0x36, 0x17, 0x17, 0x17, 0x30, 0x15, 0x36, 0x11, 0x13, 0x15, 0x32, 0x34, 0x13, 0x15, 0x26, 0x24, 0x12, 0x20, 0x32, 0x36, 0x17, 0x11, 0x34, 0x20, 0x15, 0x26, 0x30, 0x11, 0x20, 0x12, 0x24, 0x36, 0x12, 0x15, 0x17, 0x34, 0x32, 0x13, 0x11, 0x24, 0x11, 0x17, 0x30, 0x26, 0x12, 0x24, 0x36, 0x32, 0x20, 0x13, 0x15, 0x30, 0x26, 0x13, 0x34, 0x24, 0x15, 0x20, 0x12, 0x34, 0x20, 0x24, 0x32, 0x13, 0x30, 0x11, 0x24, 0x20, 0x30, 0x26, 0x11, 0x17, 0x17, 0x32, 0x36, 0x13, 0x17, 0x26, 0x36, 0x34, 0x15, 0x17, 0x36, 0x34, 0x15, 0x26, 0x24]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x313131111111, 0x333333111111, 0x353535111111]
def goalM : Nat := goal_613 &&& dom_613
def NN : Nat → Nat
  | 4 => 10
  | 5 => 60
  | 6 => 144
  | 7 => 58
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf60dbdf8f5755bcff11051b7eb71b1b8db9fb02e4d9092ab4cc26b9b1c66ccf01064dc5007d1951c
  | 5, 0 => 0xfab060c9ee45986deb249a00e621fe35e2861efae21bde1ce086d19fd8faf91cd3835534cef1c86ac4c2d712c0f89b6bbfce1ec7bf308d14be32b6f9bb1effe5bacb82fcb72fa3c1b223729caa78d848a8e5bee4a811b1a6a27ea0cd9aa1453c967f08c292f4cb6592bf0f74911805128e8fc14d8e365cdd879c1e6e7c94e2af7af67c477930f7337905693173afd41b6f4aca036e4437486d0e1ddb675646196744ebbc64a0601b62dfe1a46293d4de60022f725862ff6e4f37ff56400068f82d0c84352b0b5b51256acdcb1bd771441772672c14b156c3137d60000ff09e270f8e2d4f0debb2780928e38808fbf4e0
  | 6, 0 => 0x694f7efd673373f06575864864ffb27863be3b6960b103f75f1f35ef5f18966e5dc946b55b8e33115b7cd8b45b0c97635afd0f5858d42e52575010695725de1954042a07519311dc512503d8508fb7ec508a996d502caa654fec8de84dd094ae4cbff9c048bd02b1476859764752c62743afe0d042edbc0f42a6d289429054863e1a537e38899815349cc1f0341cf894341a53c531a733262d28a1ca2d08c75d29aa82a92999284c28a3bd4526f07dea26bd2f92263c6232250e8fe22286c9671ed7f6631dec7ecc1d816c981d5c41431d57a5c218f7372b14d60b1614a302831352313c11a98151111fb062110fa48e0fd6852e0f663cfe0da0c0250d047cf5
  | 6, 1 => 0xf0e9b9acf0d4265defe934e8ec6f1c45ead901d4e718be02e1ae01bcdf41650fde9b35fdd9c8c88dd9b9180ed9a7bdb1d9252b6cd68de46bd22f0f04d11f6a7ecfaac634cfa5afb1cd62e453cbf24d8ecbb6044ccb45bc1cc93059f7c8586905c71bbd82c6e7e7aec56203b6bf7ec9c3bb106a39b961d5e5b5973638b2c7a6edb2252873b066544eae9fb668ae51b7d9abefefd9a9db5364a8c598ed9b828abf9a025641984032e69673218f93db28ce92ed36059281bf2191a844fd919ad42a917d163990562db18e0b5aac850fd915834a28c382fb3ca0820327037e41818a7e30272d7d9a9c667cbb01fc7be633257781290d7556962d6d02cd6f6ce9b7ad
  | 6, 2 => 0xff24d1c4fd7dfa74fce718a6fca7d0d6fba6b2a3fb955846fabfc7acfaa6640ef9f9d29cf8b95f8cf7304e2ef69c3755f68adcf8f64159f6f4fd1371f225d2e0
  | 7, 0 => 0xfa111822eeae1299de1e2226dd9e58cad32be2dfd31a8882d071de20cf4fe8d5c5933e73c57dab24c0aa4293beadd278bc45387bbb2ae187b437223bac3a71beab33ac5aaa8d91b7a52812d9a516b87ca0b1ae649b87264092cde78091f62c1390aa02728b2f61f280055dc77e36a1b87d4fb6c17c89c1b179d197a079c03d43792c266a78d1490b7824b79976e4448974c71c5274b5c1f56f149ea96eff0b5a6a06ef5d5c490723532044f95246f9234dd5ab314ae1062c40c7ba3f3c031f57378cbae22e91394b2c7c9cd6166b17e310aca41e0effc4170e8112ae0c21f22c0ba228d000d1709f
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67ba2e045455bbd1f43ed5279027b801ee2352f7d623419d790ed4e76f
  | 9, 0 => 0xa5e2e6eb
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
  | 4, 0 => 0xa3219ab491090844a30908a46c84504442545044a3222aa4a32199f4849c50444e305044a3264274
  | 5, 0 => 0x90c939608b219270c1166c8648422d19b2139b5a3219210cb464324e2568c88a9c62c8649c8845a2c939114b465c8688564324e4c22c368845045a32182720b46432569d592e422822bf669c5045
  | 5, 1 => 0x14538c148fd398141168c87ec13abe649c5045a321a2c4eac909714115fb2422822c864bd0845a2c97a114ad139b141168c88a9c2ab44260504590fd09808b464324e7d68bf426052d6a32138c5
  | 5, 2 => 0xa33e43242b2223f421168cb90d13ad190c909f5a311fa114b46748648568c87e9c6ab24e405045a321bb242b4643442215ab24e2822b25e9c5045a33642136a0242718111921382822d190d18a15
  | 5, 3 => 0xa321fa71cb45fb24e3d67c8649c22c47e9c50459d2192708ad19a1141168c17ec93ab464b53845a32a4324eb4643f4e215a21362822d1909c6045
  | 6, 0 => 0xa321a273611a8d07ef59276ad21fbd649da43f649c804690d19284e11a8bf649c80a6a321a324275804878c9384590d19274811a8c868c908b600028c84e3124407ec93846a3364324e99ab5168c930a6a321a213665a6c88ac93846
  | 6, 1 => 0x68c93a61411a8c87ec938b690d19294211ab488ad19216a321a324e1d9a324e282016a321f324e118048649c8045a2d19211411a8c87ec908460145927202968c868c90836a3364324e11a9d190d139b60121ab24e11403f649c5045
  | 6, 2 => 0x90fd9270809805190d1388590d19214011a8c87ef59216a2fd9271411a8c86884d9a690d19274611a8c87ec93836a2d19214029a43464a5104690d19213c1180486884d845a321a32407980516884d8a5a321e324e11a44568c94a76
  | 6, 3 => 0x1467c8649d695190c93906a321fb8649da8c87ee99216a321e3b649d80519d219275a321fb24e51a44568c93a06a321f39649d9a32529c504690fd9294e11a8c8649c8046ad222bf649da43464a53836a321a324201805168c96a75
  | 6, 4 => 0xa321a324e91a43f74c93846a3222bf6485a8c88cd19216a3222b44e6da8cc90d19216a321eb24e41a8b4649c5006a321fb24e01a8cf91159276a746434426da43f7ac93846a2fdeb24e29a8c86884d846a321fb24e49ac5190fd9216
  | 6, 5 => 0xad46748649da44668c93846ad36445649da64868c93846a32233f649da8cc90fd927690d1921080da8c868c9427601464324e456c487ec93846a321d324e41ac517ec938a6a3223bf649da44568c9084601464324e4d68c88af99276
  | 6, 6 => 0xad21a324211a43f649c203601466c864856b5190d19206a3364324e85ab5168c908a6a3223346499ab519b219276a3324346499a8c868c94a26af4643f649da8c88ac93906a9464346485a4457ec938469115a324281a8c868c94a16
  | 6, 7 => 0x90d19273c118048689cd845a33e648649d8051689cd8a5a3222b24e19a44568c93806a3364456485a95190fd9276ad21a324e2da8c88ad109b6a2d19294e29a8c87ec94a7690d19210801805190c93865a321fb24e09a8cd90c93a56
  | 6, 8 => 0x121f324e1168cd99219276b14643d649dab5190c9390600d1921141140487ec908450145f324e296434649d004668c93a11411804d90c938450145fb242296b34649c5046ad21fb24e11a8b4649d00a6a321eba649dab517ec938a6
  | 7, 0 => 0xa3222b4649d338090d1927080d8056a321a3242c02ad190d19276a33244568c93b809115a324e1180519115fb24ec028c88cd19276014664868c93b00b14643f649d80519115a3242d4644568c93a17014643f74c93b5190d19294e11eb519115a324ee028c868c93806
  | 7, 1 => 0xad4644668c93b800121a3242114000a321f324ea02434649d084600028b464845280014643f6485405690d192708c028c868c93a060145a324e84530001466c8649d4056a2d192714c02b5190fd92760146434649cf30001464344e6d68c88ad192708e028c868c94a76
  | 7, 2 => 0x121a324e98235190d19274411c05168c93a614c028c868c938b60121a324e100b00a321a3242118000a32192720b46434649d08470001a324e2822800121fb24e114000a2fd92714a028c87ec9390600028c878c93a80ad464346499804868c93a208c028cd91159276
  | 7, 3 => 0x5190fdeb24ed46434649d30470121a32529c2300ad222b4649d805168c938a08c028c87ec938460146434649c1b00a321a324281805190d19213cc0005190d109b5
  | 8, 0 => 0x146434648568c868c93a16ad46434649da8c88ad19276a321a324e11a8c868c93a660121a324e11405168c938a5014643f649d68c868c93a26
  | 9, 0 => 0x5190d19275
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5000000ff00000400cc000400cc04000400cc00cc040004000400040000ff00ff00ff0000ff000000ff0000fa00fa00fa0000cc00cc00cc0000550055005500000f000f000f00000c000c000c00000000ff00ff00000000ff000000000000fa00fa00000000aa00aa00000000550055
  | 1 => 0x55005000500050550000005500005500000000000050005000500050440044004400444400440000000044000000440000330033003300330f000f000f000f0f000f000500050c000c000c000c0500ff000500ff05000f0005000f05000500ff00ff050005000f000f05000500050005
  | 2 => 0xc800c800c800c8c000c000c000c0aa00ff000000ffaa00ee00ee00eeaa00af00af00afaa00ae00ae00aeaa00aa00ff00ffaa00aa00ff00aaaa00aa00aa00aaaa00aa00000000aa00a000a000a0aa000000ff00ffaa000000ff0000aa000000aa00005500550055005555005500000000
  | 3 => 0xfa00fa00fa00fafa00fa00f000f0fa00fa00000000fa00f000fa00f0fa00f000000000fa000000fa0000fa000000f00000fa000000000000f500f000f000f0f300f300f300f3f000f000fa00faf000f000f000f0ee00ee00ee00eecc00cc00cc00cccc00cc00440000cc00cc00040004
  | 4 => 0xff00fa00fa00faff00f000fa00f0ff00f000f000f0ff00aa00aa00aaff004400440044ff000500050005ff000400040004ff000000ff0000ff000000fa0000ff000000aa0000ff000000000000fe00fe00fe00fefc00fc00fc00fcfb00fb00fb00fbfa00ff000000fffa00fa00ff00ff
  | 5 => 0xff00ff00fa00faff00ff00fa0000ff00ff00aa00aaff00ff00aa0000ff00ff00550000ff00ff00440044ff00ff00050005ff00ff00000000ff00fa00ff0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4c00000032026280804a078000818e24200a080440fc84440f20906d081030d8200a00006078e4408740906d009036d8000a0000000800000700004d00100098ffff0825faffe6fdcfffffffd8d1ffffb3ff0825c8fd847d4fb5f87fd85071dbf0a10825f8f7e6fdc8f4de3218c17f42200a080460fce4448f60906d089036d86ffe0000326a62a0875fb7cfc091afbd8f5f00050208804d4f2b61fdd010c0fd000a0004000880440f20006d001000d8ffff00007273e6f1845ffffbc081ff6f4c00000032026280804a078000818e24f0a100007073e6f18054de3200817f42900100004011845100004830000050426ffe0000326262a0845fb7cbc081af2d
  | 1 => 0x60a00000306262a08054960200812f004c00000032026280804a078000818e240000000000000000000000000000000060a00000306262a08054960200812f00200a0000206860008740904d009026980000000000080000030000040010009000000000200060008040000000800600dff534619f031bbb409f6f92f469c9278f5f920d0708904f7f2b61fdd03ec0fd0f5e920d0708100e7f2b21cdd03e80bd000a820c000880443f20006d001600d8bfff0825cafd847d4fbff9ffd850f1ff8f5f00050208804d4f2b61fdd010c0fdffff0000727be6f1875fffffc091ffff8f5f000002088041070b61fdc010c0fd0f5e000002080000070b21cdc01080bd
  | 2 => 0x2000cb9e60f4e444b86090200b8636402000499260f46400804090000b803600b3ffffffcdfd9d7f7fb5f87fff7e71dbb00bffffedfdfd5fffe0d87d3ffe76da9f5fffffcf9d9d5f7fab69fdff7ed0ff900bffffcd9d9d5f7fa0487d3f7e50dafffffffffff7fffffcfffffbffefff6fdc01ffffff97ffdff8ea4fb03fefde669001ffffcd959d5f78a048303f6e50420000ffff8d84190e78a000003f6e00001000fffacd951d12308008002f6e1002fffff7da7773fff3b45ffffbe7afff6f4c00f7da37027b82b04a078027af8e240000f7da0500190230000000272e00006ffe0000326a62a0875fb7cfc091afbd00000000000800000300000400100090
  | 3 => 0xf0a1fffffdf7fffff8f4de323fef7f4270a0fffffdf77fbef8f49e023fef3f020000ffff8d84190e78a000003f6e000070a0fffafdf77fb2b0d49e022fef3f020000fffa8d841902308000002f6e00004000f7da35027b82b040060027af0e004000f7da35027b82b040060027af0e000000f7da0500190230000000272e000070a06df2f8f76fb080d49e022fc13f02fff57df3fff77fbbc0dfff92ffe9ff27f0a16df2f8f7eff180d4de322fc17f4270a06df2f8f76fb080d49e022fc13f02b00bffffedfdfd5fffe0d87d3ffe76da200acb9e60fce444bf60906d0b9636d80000cb9e208c6004bb6000040b960690000acb9e008c00043f20004d0b160098
  | 4 => 0xf0a1fffffdf7fffff8f4de323fef7f4270a0fffafdf77fb2b0d49e022fef3f0270a0fffafdf77fb2b0d49e022fef3f029001ffffcd959d5f78a048303f6e5042200af7da25687902b740904d27be26980f5ef7da07081902370b21cde73e80bd000af7da050819023700004d273e00984c00f7da37027b82b04a078027af8e244000f7da35027b82b040060027af0e000000f7da0500190230000000272e00000000f7da0500190230000000272e0000f0abfffffdfffffffff4de7f3fff7fda70aaeffef8ffeff4bff49e6f2fd73fdafff5fffffff7fffff8ffffb2ffefff67b3ffffffcdfd9d7f7fb5f87fff7e71dbfffffffffff7fffffcfffffbffefff6f
  | 5 => 0xf0a1fffffdfffffffbf4de363fff7fd24000ffffbd8e7b8efbe006043fff0e909001ffffcd9d9d5f7ba048343f7e50d20000ffff8d8c190e7ba000043f7e00904c00ffffbf8e7b8efbea07843fff8eb4200affffadec790effe0904d3ffe26980f5effff8f8c190e7fab21cdff7e80bd0000ffff8d8c190e7ba000043f7e00904c00ffffbf867b8ef8ea07803fef8e24
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2637a78a5d2eee5a6a6f7cb946aedc7e40444088213022440a88004a4882a0980437018845246a402a2a1c394286945800040088012022400a08000840828018e673dd6f6e77cef767e75cf3dedcfdcfc0405865225100a50580004298502181e673cd436c57cc9661e75cf38e4c7dc64473410864344a4422a21c734a84b4c8c040586d227102e507800042d8d0a1890010952c4622c27146230011509cc04d001001084420424002220011408480482633850a4c26ce5262675cb1468cdc4e2633850a4c26ce5262675cb1468cdc4e263385024c06cc1260675cb1060c5c46263385024c06cc1260675cb1060c5c4600000008002002400200000040808008
  | 1 => 0xd9cc6ad1b1d9318c9998a34ea96323b0198c229891a833489a18a30c61a38238198c2290918831089818a30c21230230d9c84851a0d1118491908346a941238048cc408821b023441a88824e4982a29848cc4080219021041888824e09022290088c008801a023401a08820c41828218b300be779a4b94bbc5556180b47949270014b7ac572ae2794e2b201950bec07d000432ac132822690e08200850b2803900140188452062400a2a001940868058c0447aed337922ed0f88204ad8f2a1b9000432ac132822690e08200850b280392637b7ae5f2eee7b6e6f7cb956bedc7f0014b7ac572ae2794e2b201950bec07d000432ac132822690e08200850b28039
  | 2 => 0x4cfb41006494490430a29e770b0436c04ceb40002094090430809e660b003680c0405865225100a505800042985021816673c50a6c36ce5662e75cf34e8cfcce2633952e4e26ce7366675cb1569cdc4f2633850a4c26ce5262675cb1468cdc4e2633850a4c26ce5262675cb1468cdc4e2633850a4c26ce5262675cb1468cdc4e263385024c06cc1260675cb1060c5c46000000000000000000000000000000002623000208040c0220445ca006001c022633850a4c26ce5262675cb1468cdc4e2633850a4c26ce5262675cb1468cdc4e263385024c06cc1260675cb1060c5c46d9cc7afdb3f933ed9f98a34ef9f3a3b9d9cc7af5b3d931ad9d98a34eb97323b1
  | 3 => 0xfffbcd53ecd7dd96f1f7dff7af4d7fc6ffeb4853a8d51d86b1d4dfe6af413f82d9c84851a0d1118491908346a9412380fffbcd53ecd7dd96f1f7dff7af4d7fc6d9c84851a0d1118491908346a94123803fbb8512cc86dd12f077dfb5270d5e463fab001288841d02b054dfa427011e0219880010808011009010830421010200ffef6ad3b9dd3d8eb9dcffeeaf633fb2ffebfe77badf9dbff5d5ffe6bf797fa7fffbcd53ecd7dd96f1f7dff7af4d7fc6ffeb4853a8d51d86b1d4dfe6af413f826effc58a6db6ef567aefdeff4f8efede4cff418865b46b443aaa9e7f4b86b6d848cc408821b023441a88824e4982a29848cc408821b023441a88824e4982a298
  | 4 => 0xffffefd3fddffd9ef9ffffffaf6f7ff6ffffefd3fddffd9ef9ffffffaf6f7ff6ffef6ad3b9dd3d8eb9dcffeeaf633fb23fbfa792dd8efd1af87fffbd272f5e7659cc6298b1b8334c9a98a34e69a3a2b8198c32bc93a833699e18a30c71b38239198c229891a833489a18a30c61a382383fbfa79addaeff5afa7fffbd67afde7e3fbfa792dd8efd1af87fffbd272f5e763fbfa792dd8efd1af87fffbd272f5e76198c2290918831089818a30c21230230ffffcddbedf7ffd6fbffdfffefcfffdeffff49dbedf57fc6bbfedfffefc7bfdafffbff77fedfddbff5f7fff7bf7d7fe7d9c85875a2d111a595908346b9512381fffbcd5becf7dfd6f3f7dff7efcdffce
  | 5 => 0xfffffff7ffdffdbffdffffffbf7f7ff7fffffff7ffdffdbffdffffffbf7f7ff7fffffff7ffdffdbffdffffffbf7f7ff7fffffff7ffdffdbffdffffffbf7f7ff7d9cc7afdb3f933ed9f98a34ef9f3a3b9d9cc7afdb3f933ed9f98a34ef9f3a3b9d9cc7afdb3f933ed9f98a34ef9f3a3b9d9cc7af5b3d931ad9d98a34eb97323b1ffffefdbfdffffdefbffffffefeffffe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288280000014408000000420e000000210500000010818000000840800000042020000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x688180000034408000001820e000000c1050000006081800000304080000014208000000a1030000005081000000284040000014200000000910700000048828000002040c00000102040000006100
  | 2 => 0x468840000023441c0000118206000008c102000000908280000044414000002020a000000e107000000708280000038410000001c206000000e102000000708080000038400000001a20e000000d105
  | 3 => 0x14061018000a030808000500a404000280220300014011010000900881c0002918404000088c203000044610100002048814000101c40a000080d20200004049028000201480800001a220a00000d0105
  | 4 => 0x1c041010000e014814000700a40400038022070001c011018000e0088080006918406000348c2020001a061038000d03080c000681840400034052020001a011018000c024814000501a406000280d202
  | 5 => 0x22071010001003880c000801c404000400920500020031000000e23080c0007118404000380d2030001c069010000e03080c0007018404000380a2030001c051010000e02481c000701240a0003808203
  | 6 => 0x28091028001223481c0009118406000488c202000240810280012038814000901a406000480d202000240490380012024814000900a40a000480520200022681028001123080c0008918404000440e203
  | 7 => 0xa8011028005123080800288184040014408202000a0071038005000881c002800440600058112050002c0810280016024814000a9a040a00054122050002a0710280015028814000a80c40a00050d1205
  | 8 => 0x1a001101800d0008808004a9a040a00254102050012a0610280094008814004881840e002400e20300120071010009003480c004801a4040024005202001200110180090008808004681c40e0023402207
  | 9 => 0x22a0610280115024814008a80440a004500e205002280690280114030814008a00440a0035412205001a809102800d4044814006a00440a0034409207001a204101800d1020808006880a4040034005202
  | 10 => 0x2a0040518186454028c14320502460a190280e3050c80c0918286406038c14306881260a161448c3020b0a20618105851020c082c0281c604160140a3020a80c0718105406028c082828918604004540e205
  | 11 => 0x4c00409182a6002038c152a6800a60458058093052c0040918296002038c14aa4801a604552300e3022a9180118115410038c08aa0601c604550300a3022a8100718115012230c0ca80901260e540080e303
  | 12 => 0x564d0024c16b2051a060b59018d0305ac80c04982d60d1024c16b0011a260b19030103058c1aa01182c540a030c0e2a05018605150188c3028a80a4618136016040c15328a01a60a9905012305
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 89 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 89 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 89 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 89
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
  | 3 => 1
  | 4 => 22
  | 5 => 236
  | 6 => 918
  | 7 => 360
  | 8 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x39457542
  | 4, 0 => 0xee2cb059e9736b2fe50e6117deec501fda981b75da874607b07c7d6aafc72535af41a03cac177352a7fb4ec2a7b5e2eaa39644aaa350d8d29ef6bc059a91b1ed5b154ac555808eb64ffbce92111fb0620e3bb7c901b81b71
  | 5, 0 => 0x4c5cde334ad2f53e49f304a74752c62747262f7042edbc0f423d77e14208ff723ec5a5df3d9b09923c4697c23c406faa3bec77be3b63d6e539cfedff391277c938a8b2013594ad33345187af33a81cbc33a3ae463257144a31d980c131471133312fa31b2f4365e32ea76267299f14f929267205262633bf260ee8ba24c167ed248a2aa1247953b82136b8011d21a1021aafe535193e6ba9154efe8914d96191137df2d612f3925311c89b3d111779b710e9f47110e1b0461031ee6310262ea00f18e8be0f1855e80e2d2d670d5236c80b83bb5b0b3ec5960b3a542c09c8234f06d9bb7e06d54a140652206e05b1e9b704debac8047df81602ddd6d301ed1656
  | 5, 1 => 0x8c4b591188a79b2c8612138b83f7f9d8838767278348454b81ad097381344319807781ba805295f97f225d0f7ee33b337e36a1b87d86905f7d4fb6c17b8d2fac7a96328f7a11b0e679d197a079c03d43781d707676ffeed876e444897629707774b7999e706364f46eff0b5a6ef5273b6e5e6aed6e32dceb6d1e63cb6c5795566b78d99a6b6fc99d6b21a24d6ad4653a6a1fddf069f960d569cdd2d369a7a535694f7efd68bfa94c679e502c667d2025666f5b2265f1702564a80efe6468f30260f4ddd860e53d66605ae4505f318d105d17351c5c80334e5b39a4ec5afc97e058c3007255a3718e54f5903253fdf556521544b9513e67764fc4aa764ccd42af
  | 5, 2 => 0xcf0f1304cf0322c7ce3d4605cd1f77f8cc60976dcbb07851cb2cbdaccb11b6c0c997ba35c8f21f26c8d58878c6123ee7c57dab24c4dd0ab7c4b17cb5c42b67cac40c5546c30aeea4c2d5718fc1a5c5dcc078009fc04c729dbefcf866bd030fe4b94175feb920f072b8906dcab77c56d2b763dd30b3d80fccb2fed318b27c6cacb18e7e73b0d0b8acb0a435bdb087ccfeafd380a4ada47de3ac6bae94ab6e768cab33ac5aaabc0754aa952fe7aa11f107a9c05820a984fd30a63025cfa5e2e6eba55b4e08a52812d9a516b87ca34be279a33974dfa0b1ae64a059fd189d9ba3ed98b85ad3976950a6945350bb9330d47792cde7809213136e90be23588ecbca5f
  | 5, 3 => 0xfdcff6ccfd57d873fce17882fc62c14afc5f2597fb42874afb182dfcf993c13ef57fc45df42c03b1f0d4265df0a3fc2bf096965ff080f60befb59f3cef62d07fec6f1c45ec3ef213ec318c47eb4948c8e826e4c7e7ef2b0be6bf8fe8e599fd3de4776babe2537c0ce134f325e0010736df2e8b05df160d69de6b22f8de2114e2dab10351da0618e0d5752b4fd4ff1273d4b022a9d48494a7d3db6d6ad3682cdfd30d9839d21a3101d1b61ed6cf1d566c
  | 6, 0 => 0x13a1a21512f1c84f12c3d845128b312f11dbd2fd11d05d1d117d9879115bb97410e9f47110d7a64f10c64bf2103df86b101f50f30faed96d0f8070a30f7964290f54e2a10f51ba1d0f3d146a0f23f76d0efa381c0ed4e76f0ebaee920e53a1840e3447020e1a135d0e08b9000d84ae370d59f8a80c6141da0c107b9b0c0803910b52e2f00ab5c2050a9320ff0a83d3a70a763e0e09b3bf55091fa41f089f72dd08748adf07f14bff07ab71830736b9b6058cd592043cf888042a54d8040f80c703d7f8cc0314b2670267e20a024021a302375896022ec74601b24c2401af335a01885210018699b001732a480138de8100d1709f009faeb9003c102300056c1d
  | 6, 1 => 0x26cbd99226b455882682e91226718eb525e043e4259f071624f68fa22401a65c2352f7d623419d792310a49c22bd7a5522b25769228159f922784ad0225869e92216a29021c533dc1fe6b5b11f1979c31ec15b771eab9a841e2ed5031e01e65b1dfbe5ae1d3134511d29a0d81cb44aaf1c46cc271bdd5d0a1bcd5fb81b53b8ed1ae17c581a8405611a5c81601a3b6450197571e319138eca18dd5ed618cc2a39184f4097183de63a17ea0534179a8c571728e25d1716962516f1cfa016e33fd016dd547816dabe0e16c963b1167c7240166b17e3164b4b1e1641f766161ddf781561ed80154efe89151b5c23150664c41464d7531425acde13cb471613a21e82
  | 6, 2 => 0x3c111c863bd438463bae251a3b44ee173aff7c4b3aa5d27839fecdbb39cf7d0b39a3ef09399e8c80392d86a038dcc86a38d22c6038bc249c38b52617389c43b5389af2723850f6c3379323e63732325736fba1933640c8603613d335358ec22d326207383244541131e48b2131c5221731c166cb3195d8c9315631a5314b90773142d1e9313f26a93128538f30ecf3313091e62c2f0ff4d52efb9da92e91394b2e83a4522dfe65a12d6017ff2d3db0672ce89d512c7c9cd62c59d6092c599ef42c090a342bc028252b5bf8922b49231e2ae7f32a2a9a62c629c4b64e28c014e428780ad12866b074282ea4bd27f4cbf127eb3d1d27b801ee2735642826da74fd
  | 6, 3 => 0x50b6276f50525975504d0adb4f14f9584f098cd14ed642e74dfc22b04de1ef0b4d79b3d74cda2d654cae9f634c12082a4c09e5af4bf6dd5f4b3504574b254edd4ae1062c49db5d4e49cdb59c49b155514985503c494dec404791d347478078ea476c3cb3471d04234713af8846753d42466fd52445a5e620458e524b44849bb64425ecff43fa037643a5bbd0439461734352ce8f431d83034307efb443034f5e42f1f50142dc61b242db24cf42be329c429d4b134287af7d4210332a420bb76e4140dc0840c6885a4057a7ab4024898f3f3d9e983f2f575b3f22e0133edb76553ed527903eca1bf83e3487233e08f9213d5b72113cfffc8a3c2171963c136a30
  | 6, 4 => 0x615b8a636124541b6046c3195fc92a085fbcdf2e5fa151e35f7e13425f5285405f4674845f2af1b05f225b0e5ef32aa95ed6a2bf5ea031945e99e3125e733aaa5e2a114d5e267ab75e18b6f05d5970025d40f2665cf08ee25cab9b445c9607f55c4907235ba866b65b57dc165b3c47cb5b2aed6e5b289d5a5b0e69b55b0c830a5a8e20915a7cc6345a66700e5a5d6efa5a5ce53b59a2f8e3598100db5979957f59536b55591c232b58cd2ab158a92b84586337115769955f567cb6dc5675be6f560165f655f7db2355d25bae55bbd1f4559afae6558f96475589ca225558d2bb54fbd69354cfd6d554bbcf57543d678a541f316a53083dc55246f92351466125
  | 6, 5 => 0x7130524f7111f5d77092f2a770914bbb6f149ea96eff0b5a6ee0844a6ecee1286ec17b5c6eb5a9a06e98fec86e8fa6f96e8a1b9e6e5dadd46dde2ab66db48b046da330a76d8db57c6d66ae636d5554066d2194316d149b556c8104156c7bf11a6c4a227a6bbfe13e6bae22e46af7d1df6ac64e676a7ffb886a509f886a25118669cb380869856226697512a36967c6416962fbe969428e05693b3d836933765e6909d0f968f049ee68c866b268b1ed4a67d0cec26704a05366db0c786690e4a766795c28666845a665c0ab9865398e5c64abcd316491ca6f645bf5f1644ce332643343a363cc237f63c4e23a62feed2a62e99f1f62a250a8628f1b65621f96b5
  | 6, 6 => 0x865379f085a6e87e85a4927c852e19fe8529d4ef84a19f46847d056b83deb7c983cd5d6c835e8a2d8321616682a68ba28287a9fe82494d37821aab5981fc51b9814e565c80f1761f80c4cad7806b06a08059ac43805251cc7ead96b07e5bb52f7e20d1ab7e0d5cb57d9503077c96cf8e7c89c1b17c5eeb5c7c5c37947c4c31b37bed47b47b6546bc7b22a3867a42b52a7a30a62479e36cd479ced60979b8b30f794312f978fbfb0c78d1490b78a0d673784d23697824b79978135d3c77e7279b77bea63b779b477a771f2deb76ed6e11762fc3d774f9d48474f8f865737247e472c56bf1726ea0ab7256e8ae724cd04b722b93f77219951c71be67f071a48d6b
  | 6, 7 => 0x92f2d23f92af9d37928fbc50928aab7392808d3c91cfd76191a8d7d390e3777b90d3ad35909a0ee5901b54478ff3803a8ff305d48fa87d768f5f5a698f5f0abd8f3a898b8eaf62e28e8593b88e5ab8f48e46a0338e36e8ae8e21fa4c8e1cb5098e1b83248db0d2218d7611ee8d5972ec8d27fdf38d1b348f8cbf682a8c6ea31d8c5812648c339dfd8c2c3f258c09c3a48bf123998bb8d29d8b9d3e528b8be3f58b61cc398b2f61f28b07f87c8ae904ec8a3b60988a0bf29689f74d308969aa9389653929891107d688e0a7028843c1e1880dcca587bcca8c87b49ac28797c5db876b92fb8753c8858726d9dd871085f686f9889486ae574f869b8e83866f45aa
  | 6, 8 => 0xa757c55da753a14ba7515702a71f6e0ca71904e9a6401797a6294248a5e2e6eba5bbe7a6a51bafb9a4f3edf6a4b6ada2a496bbefa43e9da3a3a39ea2a33da2d4a33c4e58a32c4877a2ba63f4a1a3eea7a1a00d00a15fa5f6a1059dab9f797d319f785cf89f3e948a9f2d3a2d9ec73e5f9e5d26c49e2c33579d99e2699b8726409b70914b9aac4db49a40ccc199f39371997e9dea9935f85d98afd911989e7eb4988a5738986c0d44982c304c981712699803533a97ec6c14976950a697456303971b7d619705811d96b5bd50967b4bd095a71ac1957b8cbf955b6de1954b9f7894d0ee459499093e9491b8bc941ee1eb93b2085193b0ee009379e3869376079f
  | 6, 9 => 0xba6b54a7ba2e0454b9bca2a3b9ade163b9a10e58b98fb3fbb98d63e7b9853ea7b9733042b971fe5db96fd314b8e470deb7fe2bf0b77c56d2b7261a46b722205bb702b994b6e70999b6d396feb6a7278bb69099a2b6436052b5fcb30cb5cf76cbb4fccbcdb437223bb4196f14b3bf9230b30b15fbb2aa43beb18db02fb14dad36b0aee1d4b066c23fafd21823afc0bdc6afa736b7af71f630af6a0ba6aebdb854ae94b186ae6dc639ade83529ada11da5ad459ff3ad0c653cace8a31eacd748c1ac83b1dcac3a71beac1b7ddbac014a36abdca8cbab689564aa20f1beaa06e166a9fb5007a9ecadc1a9d624d1a986dd8fa9493c55a7c500efa7b2b2cda793e4bc
  | 6, 10 => 0xcd0127e4ccb6212fcca49a52cc3eda8bcba498d4cb99b488cb76d2b3cb5fefc1cb3461bfcb1eb467cb1aa7e8c9c76960c9a42ffbc9583492c94157b6c8bd4504c8ad126cc8810dbfc86b4abcc8511717c83fbcbac7f89a99c73777c2c7322ae2c63a4ff2c5e4f2fec5933e73c57dab24c52dcb86c50e46c3c4e976b6c4934d9fc417d6cec4138443c3d0cb1dc3cb0d2ac38cbe16c2f6d219c251d2ccc1d545dac1b95320c11f9581c0aa4293c0845d42c0732fd6c00e965bbff3b26dbfccab54bf36c286bef1bb84bed05ebfbecc82d8be576b4cbdf68c99bde63789bdac4cf0bda95349bceef260bcae6c45bc33de1ebb49fb73bac4576abac1f4abba700d75
  | 6, 11 => 0xddf40f05dd9e58cadd873e4fdcd219badccb1691dc444255db7670e9db65eb57db4eb082db1b73dfdac4321fda8f85f2da064cb1d9dd29f7d9d34bb3d8f798ded88fcaf0d83f1e57d82dc3fad7f10bded7d31f0fd7abe5d8d7a8dff9d77e5052d71166d1d50c7d2ed4f42e17d4dd58c8d4a533ced42413bad3ce568bd3c8b9e2d3a5c74fd35ddeeed32be2dfd320752fd31a8882d3156f58d2ea5ff5d2c5a08ed2672115d2217684d21c477cd1b004f3d13d6dc1d11262dfd08f23ffd0784eb0d071de20d04d39c8d035b5becfd13db3cfb70a0ecf9518dccf8acb4dcf74cd0bcf4fe8d5cec3db3dce90fc45ce73fb80ce2c7378ce1772e5cda6e55bcd3471ce
  | 6, 12 => 0xec894feaec84af94ec735537ec5dc1e8ec459850ec37944aeba0530beb4f8e0feb2089afeaa6d617ea9d81b5ea750777e9e6352ee9b696bee95f5657e94dcb79e94c874ae93c0693e90fd01be8ff4a37e8395527e8123d99e7d28a32e79fa743e775ce63e76b9298e7469c18e728a23ce679e1e4e641b745e6271d40e5812b16e58026d8e56fd0b9e4ee0802e4dbb9e0e4bbc9a4e4a80522e480dc81e463e96fe4420bfce3d44b0fe3bfb9aae3ad3381e3a3bce3e399d459e3702996e34b2486e293d7ffe22e32fee1fda2c4e0e79b51e0ae13c4e086439be076afc8e065556bdfd6450ddfb58cf1dfa43294df102263de8c6c6fde4ab7d8de3b75c3de1e2226
  | 6, 13 => 0xfb7ad61dfb354d6cfb27efb0fb053b0efab4a6aefa89d059fa75f176fa4dcb08fa488bddfa343c81fa140641f9e8783ff9e00b0ff9ae0a9bf97e5facf804dedaf7fb158bf75bdc30f7570b67f721cf97f6def568f6c309aaf6b66afaf6a13a9df65b8d9bf642e26cf62fff99f5c62c77f5aefc29f5936860f5836e27f5783d95f55ed5b2f4f63e27f4545574f3e23296f3d18cc9f2680daaf25160e2f205c60af1e8444ef1dab918f18808eaf113337df0950fbef08446bff06e19cbf032c8d7f0181ebeeffd3db4efe94cedefb49827ef8b011fee05fbeced2bc113ed2710b8ed20c1a3ecdbf249ecd42ec5ecd03dcaecb00bb1ecad9808ecaa7892ec9ee339
  | 6, 14 => 0xff9177f1ff73b59bff72eeb4ff6fe1b4ff34c77dff326ea2ff24539afead95f5fe7d7af6fe180969fda5bf89fd2bd448fd218f98fd10353bfce0435cfc6bed2dfc6186b5fc5995e8fc4869a4fc0c5c98fbc0e648fbbfe804
  | 7, 0 => 0x2a6e16e52a057987288ab1cb284bd6bb27e3a8ba269ef6b42694e45125dd97ca25cd91e9254a530923415b6d232004d8231ed2f321ce839f21c2b7f9216887d121572d741dfa6d7e1cdefded1c5718541b3fc8261afb6b131af51e6e183709d6180b7bd417a9b9cb176dd3851760dd5a1641f766161751111570480014872d8c146a710a13d1ffbe13c367f913a671bc1376847512c3ee3b12bc9db91249c6e8110cd5c310ab72391065ccb20ffabc5e0efe92320e2d2d670cea776a0ba0f6eb09e3b79a09c8234f09b6c8f20836d7930713c31a066ea6de05c2aad8059b929704d93c4c04c1c6d703de45710354b9ec02faf5b502709e6e0231b28e00c30f67
  | 7, 1 => 0x588af1ec57f475df57e3e8db57227ddb56d895a956baafed566a03545658a8f755bbd1f4550dcfe65496da9853d161ef53a251f4531f131453083dc55245951b51b0349f511544f24f3d47dc4e181c254dbffdd94c5758754c28cb2a4943982c47cf14f8463ad9dc462234f1460f4bda45811861446534ef42c499aa42b854e841ebf2ed416dcc4a40c6c3393f5ab9a13d7dfc4c3cfb43bc3cf767d53ceab78b3c30fd6d3c111c863c01ed723abf37753aa4f8913a2dca3e3974e07038ecd9a837b848e4379e153f379ce35a36a95e29362910ed353a32d33270de8f3262073831e215773135faf830d528bb2f7892332f542f782f28a1762dcbb22c2b16e8f7
  | 7, 2 => 0x804ac9297fb17ead7e049ea67d9ac6b17cd87af27c1bec2b7b3bc76c7b2b9aeb7aa7035f7a847ae57a37419579ebcb457878b005783eeb3e78135d3c77cdffa47625fa8874e14ff773a322927342a81b7325903172c2b7ec71ec330e7185e1086fbbb0286f719c506eca933f6ebff4bb6eb4ab5c6eaf2bbc6ddf7d246c329d1d6c14b6a06b6d9b446b56a6106b4ba6a06adaf0ae6abf77966a6279476a05bd78692e10a768c866b268111a2b676f7f17671b86ab66643a24663d22966560625b6553873964ad2e2f63bdeb6463a6a732633e02d963069edd62457c0660490beb602887c15f12804e5d65a0475acf0d6c5a4275b25a08050059a155e658abad4b
  | 7, 3 => 0xaa84bb06aa8483f1aa817e3aa974081ba912d827a82ef62ba7c72814a72ff670a6a2efcea6919571a5e2e6eba542467ea3c9ec13a1862129a13b8999a1296037a0dd3c66a0c687f2a0a32fcd9f1b11719dbf802e9c14f6c19b5c194e9adf2fac997e9dea996aad2399324fa5992e50c8990c6155970843d3965447d795d4b45e9553c75a941ee1eb93a6e7539379e386936795649224df6791cd037f90494c0c8ffb421a8fa87d768f4bdbac8f028b4c8ef130ef8d251d198c5f2bff8c44f85a8c339dfd8baf93348a68fb878a42b5d38a3b60988936babe88d2dd7286d8d5ca869f6fdc84f7d11f84d010b8826c9fde82112b268202ddc981a621fa8092c707
  | 7, 4 => 0xe23af241e129d227e114841ce0ba0062df866f60df0d205bddcc36e0dd52d087dd1e0fa6db712f9fd90bc9ecd891550bd887ca38d71382f9d6daea31d632c631d3e3ceb0d37d4eead3461684d33cc59fd0c2cf46cf75fef0ce7d3e72ce77efd8cda308ceca21c25cc874e255c7b03539c635aae5c53e9485c4a0223fc3e65e6cc3d0cb1dc391b47ec2f34238c2251f88c224e873c222b1f1c1d0a0cdc1bf4670c16b656abf95a6f1bf4c1bcdbe4f6e8cbde63789bca28e85bc5f6c20bc33de1eb944f33eb8d0b775b86ccb8db843944fb4d44326b3d306b0b2fba125b2d3e0beb19cac3db014fb2caff00714adc9bb53ad529066ab3c078dab07f9e6aaad0c3c
  | 7, 5 => 0xfffa4457ff793b59ff53ef57ff2f633bff286155ff1c5b1cfe7d36c9fe24254afbbfe804fab4a6aefa86fca3fa7716b0f8ca36a9f56c9b62f54a12e8f4397aebf0ed9ce9f0447a19eff69d78ed450fd2ece08e9decb5009bec090fb3ebfa7e6aebea078feb919360eb803903eb33ae96eb082094eafb2af2ea8085d1e9d907e1e9a5e9c5e7d6134fe7aa854de6dcd247e618545ae52f8550e2d6b22ee25e28a0
  | 8, 0 => 0xf150752eede69525d8f9f269d1cd36f1bf98b147bef1a836ba2cd26fb36517d0a5e2e6eba3f876e69661eed3963660d18c58126482092a6e6e21827567d0cec244608fe22932dee32659db28236d2b7b1249c6e811927a610893e0840322b61c003c1023
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x23b0af232316a31609a223b016af4d3d23c423bc0101
  | 5, 0 => 0xb28094bbb9baa81464c59454c37e22b74db02f947e01b2b3af64aeb74d01c33d7b017ecb7cadbfaca5644acabe7d0a0ea4676532b625264e18194aa70479123b
  | 5, 1 => 0xb8b6b5a64b26b401a7b33c1936b18c22155b3533a6b98d81a7a87fb9b0224d01b1c522b5a8af1553cec279b3b479c5b8b7b001b601afc3790122b86e5315c3c7
  | 5, 2 => 0x677bb704b981bd0401520ac97fb0220432c1c57daf150ba8a10a01c8b0b7af060325cd2eab1518aa760ba55bb56ea405b46a66c7c051803aa572a44b8b52b63c
  | 5, 3 => 0x32a6c304048fb3b86424bba54a100e4dbaa43b0e100494b524ccb40eb8b0b094afafb1c3c615a97bb1040eb2
  | 6, 0 => 0x646115736028520b3c534d142d0b4621007c3c90281c0a685028224d143d22920b2207147e003d2e4a001564677d003b240454537e4d0b0b214a0406787d200b
  | 6, 1 => 0x837940444753373d27135579540359077e065d2e7e3e37396d4d144a027d7d22580403248f64253d3b324a67227e006400534d419e798c7c7e4b68854c10084b
  | 6, 2 => 0x98283a528e22613f150d043b2e876d2828443b07790d14796f187a255e22927c8208217a8e0b0396647118878775552402002222571d4b64534d793e7d2b5d6c
  | 6, 3 => 0x5428592824228828888f007a644a4d799f2e5f6459483b324b144c4a07227d821024534d4b83790d0000855f3a0d3b0d1561384c893d7e53294d562232288785
  | 6, 4 => 0x285d3b873d5779798e92644a00243b3d152e007e79288379746034404449217c3b3225244b04280a2508848692037045183c002b3c258221327014031b77972d
  | 6, 5 => 0x48145f91957f06640a4ba0004b54283f1b0e534d670a682208225a8489063c3c5f6d0714003c0d6c0d3d354d315206870d8f900a4a08283d539b7d4a53022234
  | 6, 6 => 0x8e3b000e55020a3c0b8212080a40916454543e170e4d2c69901222823688374a3d7d0402841428047c94995f0a35333b7e084f2c037e93640a14027d90564a7e
  | 6, 7 => 0x4a0d9c4a28647c4a7e140a2d51287e0400917a0a38280d3b0d57144b8e0d3b0f42067e144a534d148d851e9d4a02030440004b790337507a3b3d8e85578464
  | 6, 8 => 0x92690e55144500053b674f030d372453394d3e796c00640d45170e3d044f0476085d85219a4b534d0d0061225e4a724b217d4d045454034f3c54286a15608a32
  | 6, 9 => 0x18304a14534d5a34285314084f00220179870e0d92217900146f54795953224a937d1500397c088739030b0b04023b327c36862112874a627e2100006438590a
  | 6, 10 => 0x83a798800144300390d3e4a7a4b7d6c5d9321005f22034b7c957f3200645f0e487f1e1d8f7e3c5d046b4a00610d79040e254d068798902800065c24225028
  | 6, 11 => 0x8763148e02624b7a4a07821b918260254c534d00070789033c035522242d003d86616a7e668224121a0084792e533e15978379882859796c9900280e55060202
  | 6, 12 => 0x790d000024245f3c48004c084a8906240061007d4a251700537e68220d003a3b00324357877c8e04003b00180d8e002e7e32284b539040442e15007979647c74
  | 6, 13 => 0x210b39850c885f223b7e4b2221012825523c2a377e0658648f8400063c7a152403842e08075f410b48320417284d285415004a4b438254144f2d254428681b83
  | 6, 14 => 0x342117521414904a7c67450e3b3291070c4f7c284b8b
  | 7, 0 => 0x1e1f110a120a072c241a1e07110200170e242d11241b1a2525282d0b000a0b070a180b18111807271e0a1f070a24111e0a170e0a1a0b122c1e0b251a02002d1d
  | 7, 1 => 0x1a0b1b03120d170e2b0d1f24241a0008210217072c1a00240a250a252c0b1e0b1124251f2c030e1a240724112c1a02122d07172511240000252c170a1b1b0a11
  | 7, 2 => 0x80a0a140a07070a1e11070b000b001e141f021e24251a1225242507120e0b0b122d1811071a0224070d0a1d0d0a032c00252100241e0000070b0b24111f0b2c
  | 7, 3 => 0x1a022d001e240008170e0525171b1a2418252c11251b0e0a00240a1d1f032d1e0028000b24110b00071411170e071207000e251a001b241b0a25242c28022418
  | 7, 4 => 0x80a170007001e1a0a0a24030b110b242c1f252d0706072c000a0a2c240d0a00000d0a1a0228170e241e1a0d280d1b002100252c0300252421280306111d242d
  | 7, 5 => 0x1218121b12180e2d000c1e0a0a1e1124251b242c0b0b070028170e0b0b121f2d281f1f0e2c140a17
  | 8, 0 => 0x2030202020302020502030302030207020202030702030307
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_101 roots_101 6 s ws hint
  | 1 => checkCutEntry dom_322 roots_322 5 s ws hint
  | 2 => checkCutEntry dom_445 roots_445 8 s ws hint
  | 3 => checkCutEntry dom_510 roots_510 8 s ws hint
  | 4 => checkCutEntry dom_559 roots_559 5 s ws hint
  | 5 => checkCutEntry dom_594 roots_594 9 s ws hint
  | 6 => checkCutEntry dom_600 roots_600 5 s ws hint
  | 7 => checkCutEntry dom_604 roots_604 7 s ws hint
  | 8 => checkCutEntry dom_612 roots_612 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_613 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_322 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_445 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_510 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_559 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_600 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_604 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_612 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_613 goalM u ys) : RunD dom_613 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_613 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 60 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 144 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 58 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 58 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 10 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 0 = true)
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
def RootG (s : Nat) := ((roots_613.map (· &&& dom_613)).sublists.all
  (rootCheck dom_613 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_613 roots_613 goal_613 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_613

theorem low_613 : Lower dom_613 roots_613 goal_613 10 := S_613.noCircuit

def dom_614 : Nat := 0xffffffffffffffff
def goal_614 : Nat := 0x55555151ffae5100
def roots_614 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_614 : Lower dom_614 roots_614 goal_614 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_613

def target (x : Fin 6 → Bool) : Bool := (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_614.testBit r.val = true →
    roots_614.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_614.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_614, Avail mask256 roots_614 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_614 hfan 0 roots_614 roots_614 rfl hsup0
  set out := (execN C.gates roots_614).getD C.output 0
  have hout : out &&& dom_614 = goal_614 &&& dom_614 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_614.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_614 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_614 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_614).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_614)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_614).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_614 &&& mask256 = dom_614 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_614 = goal_614 &&& dom_614 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_614, hd63, hout]
  have hncT : ¬ IsConst dom_614 goal_614 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_614 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_614 roots_614 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_614, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_614 roots_614 0 roots_614 from rfl) hwsD
  have hL := low_614 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126939__k11_aux

theorem PEqualNP.Outside.V_meta_126939__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126939__k11_aux.upper, PEqualNP.Outside.V_meta_126939__k11_aux.lower⟩
