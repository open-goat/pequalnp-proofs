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
namespace PEqualNP.Outside.V_meta_126581__k11_aux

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

def dom_59 : Nat := 0x444400004444
def goal_59 : Nat := 0x404000004400
def roots_59 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_59
def pairsG : List (Nat × Nat) := [(2, 10), (42, 46), (34, 38), (6, 14), (6, 38), (42, 10), (2, 14), (34, 46), (2, 38), (6, 46), (42, 14), (34, 10), (42, 38), (6, 10), (2, 46), (34, 14)]
def r1sG : List Nat := [0x2, 0x2a, 0x22, 0x6, 0x6, 0x2a, 0x2, 0x22, 0x2, 0x6, 0x2a, 0x22, 0x2a, 0x6, 0x2, 0x22]
def r2sG : List Nat := [0xa, 0x2e, 0x26, 0xe, 0x26, 0xa, 0xe, 0x2e, 0x26, 0x2e, 0xe, 0xa, 0x26, 0xa, 0x2e, 0xe]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a0a0a0a]
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb68a364747859b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000110000001100202000002020040400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9ca614222218dde7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5396eeebd7de2821
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_59.map (· &&& dom_59)).sublists.all
  (rootCheck dom_59 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_59 roots_59 goal_59 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 4 := S_59.noCircuit

def dom_60 : Nat := 0x4444444444444444
def goal_60 : Nat := 0x4444404044444400
def roots_60 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 2, 18)] (by decide +kernel) (by decide +kernel) low_59

def dom_73 : Nat := 0x50005
def goal_73 : Nat := 0x40001
def roots_73 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_73
def pairsG : List (Nat × Nat) := [(2, 18), (16, 18), (2, 0), (16, 0)]
def r1sG : List Nat := [0x2, 0x10, 0x2, 0x10]
def r2sG : List Nat := [0x12, 0x12, 0x0, 0x0]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x20202000000, 0x101010000000]
def goalM : Nat := goal_73 &&& dom_73
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc0c12cc164ec20fb36da842c
  | 3, 0 => 0xc0c12cc164ec20fb2edb7ff8
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000100010800080005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 19 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_73 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_73 == dom_73) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_73 goalM u ys) : RunD dom_73 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_73 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_73.map (· &&& dom_73)).sublists.all
  (rootCheck dom_73 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_73 roots_73 goal_73 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_73

theorem low_73 : Lower dom_73 roots_73 goal_73 4 := S_73.noCircuit

def dom_74 : Nat := 0x5000500050005
def goal_74 : Nat := 0x4000000040001
def roots_74 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_74 : Lower dom_74 roots_74 goal_74 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_73

def dom_90 : Nat := 0x50500000505
def goal_90 : Nat := 0x10000000501
def roots_90 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_90
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (42, 10), (2, 0), (32, 0), (42, 40), (34, 10), (32, 8), (2, 8), (34, 40), (34, 0), (42, 8), (2, 40), (32, 10), (34, 8), (42, 0)]
def r1sG : List Nat := [0x2, 0x20, 0x2a, 0x2, 0x20, 0x2a, 0x22, 0x20, 0x2, 0x22, 0x22, 0x2a, 0x2, 0x20, 0x22, 0x2a]
def r2sG : List Nat := [0xa, 0x28, 0xa, 0x0, 0x0, 0x28, 0xa, 0x8, 0x8, 0x28, 0x0, 0x8, 0x28, 0xa, 0x8, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x202020000000, 0x222222000000]
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 11
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xff4741fc
  | 3, 0 => 0xff4741fce7f04884ad11d0737b08ff9979078da74cf4717d4758da6047202343403b0d674002564a3729f990
  | 4, 0 => 0xe349cab3dd28c9e2bae1d8ae914200ff78ced68a6b0482254758da60472023434002564a368a94c521182d58
  | 5, 0 => 0x47202343
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x9413
  | 3, 0 => 0x9413943140d9630b873c94140ba73097130b973072130b723b9414
  | 4, 0 => 0xb9724db974b9764b9754cb944b9744097130b9730b72397104eb974
  | 5, 0 => 0xb973
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400001402828000020250500000101a0a000000014100000140280000002805000000040080800000809010000000020000000200101000001012020000000001400000014000000028280000000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xeef6ffffeef6eef6ce6488248824df6dce6488242092209277db11091109
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7be73267dfba12227be77be73267204500002045dfba12228418eddd2045
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 43 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 15 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 0 = true)
def wireS (i : Nat) := if i < 15 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 15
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
def RootG (s : Nat) := ((roots_90.map (· &&& dom_90)).sublists.all
  (rootCheck dom_90 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_90 roots_90 goal_90 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 6 := S_90.noCircuit

def dom_91 : Nat := 0x505050505050505
def goal_91 : Nat := 0x504010005040501
def roots_91 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_91 : Lower dom_91 roots_91 goal_91 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050000, 0, 16)] (by decide +kernel) (by decide +kernel) low_90

def dom_97 : Nat := 0x5050505
def goal_97 : Nat := 0x5040501
def roots_97 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_97 : Lower dom_97 roots_97 goal_97 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500, 2, 10)] (by decide +kernel) (by decide +kernel) low_73

def dom_101 : Nat := 0x505050500000000
def goal_101 : Nat := 0x504010000000000
def roots_101 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_101
def pairsG : List (Nat × Nat) := [(32, 40), (34, 50), (48, 56), (48, 50), (42, 58), (42, 40), (48, 58), (32, 56), (32, 50), (34, 58), (42, 50), (48, 40), (42, 56), (34, 40), (32, 58), (34, 56)]
def r1sG : List Nat := [0x20, 0x22, 0x30, 0x30, 0x2a, 0x2a, 0x30, 0x20, 0x20, 0x22, 0x2a, 0x30, 0x2a, 0x22, 0x20, 0x22]
def r2sG : List Nat := [0x28, 0x32, 0x38, 0x32, 0x3a, 0x28, 0x3a, 0x38, 0x32, 0x3a, 0x32, 0x28, 0x38, 0x28, 0x3a, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a282828]
def goalM : Nat := goal_101 &&& dom_101
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x825c4635406823ea
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000000140014000000000202020200000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x84c1430b63249cd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7defaf5475ab8a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_101 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_101 goalM u ys) : RunD dom_101 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_101 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_101.map (· &&& dom_101)).sublists.all
  (rootCheck dom_101 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_101 roots_101 goal_101 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_101

theorem low_101 : Lower dom_101 roots_101 goal_101 4 := S_101.noCircuit

def dom_102 : Nat := 0x505050505050505
def goal_102 : Nat := 0x504010005040501
def roots_102 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_102
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (2, 18), (34, 50), (16, 24), (48, 56), (16, 18), (48, 50), (42, 58), (42, 10), (2, 0), (32, 0), (16, 0), (42, 40), (2, 50), (16, 26), (48, 58), (16, 56), (32, 56), (32, 50), (16, 50), (2, 26), (34, 58), (34, 18), (34, 10), (32, 8), (42, 50), (16, 8), (48, 40), (42, 56), (48, 24), (48, 18), (42, 26), (2, 8), (34, 40), (34, 0), (48, 0), (42, 8), (32, 58), (16, 58), (2, 58), (16, 40), (48, 26), (2, 24), (34, 56), (32, 24), (16, 10), (34, 26), (2, 40), (32, 10), (32, 18), (42, 18), (48, 8), (42, 24), (34, 8), (42, 0), (32, 26), (2, 56), (34, 24), (48, 10)]
def r1sG : List Nat := [0x2, 0x20, 0x2, 0x22, 0x10, 0x30, 0x10, 0x30, 0x2a, 0x2a, 0x2, 0x20, 0x10, 0x2a, 0x2, 0x10, 0x30, 0x10, 0x20, 0x20, 0x10, 0x2, 0x22, 0x22, 0x22, 0x20, 0x2a, 0x10, 0x30, 0x2a, 0x30, 0x30, 0x2a, 0x2, 0x22, 0x22, 0x30, 0x2a, 0x20, 0x10, 0x2, 0x10, 0x30, 0x2, 0x22, 0x20, 0x10, 0x22, 0x2, 0x20, 0x20, 0x2a, 0x30, 0x2a, 0x22, 0x2a, 0x20, 0x2, 0x22, 0x30]
def r2sG : List Nat := [0xa, 0x28, 0x12, 0x32, 0x18, 0x38, 0x12, 0x32, 0x3a, 0xa, 0x0, 0x0, 0x0, 0x28, 0x32, 0x1a, 0x3a, 0x38, 0x38, 0x32, 0x32, 0x1a, 0x3a, 0x12, 0xa, 0x8, 0x32, 0x8, 0x28, 0x38, 0x18, 0x12, 0x1a, 0x8, 0x28, 0x0, 0x0, 0x8, 0x3a, 0x3a, 0x3a, 0x28, 0x1a, 0x18, 0x38, 0x18, 0xa, 0x1a, 0x28, 0xa, 0x12, 0x12, 0x8, 0x18, 0x8, 0x0, 0x1a, 0x38, 0x18, 0xa]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x101010000000, 0x202020000000]
def goalM : Nat := goal_102 &&& dom_102
def NN : Nat → Nat
  | 2 => 2
  | 3 => 9
  | 4 => 101
  | 5 => 423
  | 6 => 167
  | 7 => 16
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4f8474750838df15
  | 3, 0 => 0xf395fcfed584962fb41286bcb1864291af513823a44b76fe8e3900cf7235f26e32092744
  | 4, 0 => 0x903d317e8ef8fd4c8dfd99d4861ce8c1819aa418804f5ad77bb725377a425bc07a38739079961eb87690dc0d765b2e5873477e0172affcde6fe7cc336e6db9166e5452ff6c20e83d6c2042d8691162fb66ce9ad76152b8cc60ee46185d5fea385b290e5a55c323f25535ece650c3bef74cf820064cc40de54782f9d542ff98da41772adc3fa7cf8a3f3a4c253c66d5143a4fd3d23a12a87639edc00b37c4aa7f3786644b355159dd346ce12f33fdcfdf322a337f2ecb390b2c642b55219a01f51ca0e5a41c21cc621b3a39f71966b513176bc81815f0451e14cc1a40131aa4090f18c9c70dd9c71e0cc7ec5107f68417073fd39c06fcb1b906a3502e067f0953
  | 4, 1 => 0xfb8b83a0f0b850aff0207c75edc0930ce33669a4e177735de130f7c5e074d900df67c2d9def84b45dcd17c3fdb72897dda7d4fa1da12c60fd9fbfa3ed93701c9d6d263d5d27854e1d16eb68fd0b8d582cd09e4cacc6587ffcc3fb56ac12911aabea0ded3b80948feb29b0dfbb08d82a6aa7ef5eda2786e9b9f6fa4a59bdeed9b9b8ea4a49853ecdb97c20edf91e4dd23908b23a0
  | 5, 0 => 0x269a3a9026814e5d260e9a2225e84fa1257b509b256fc65f2520e26f251159a62428fbb5221d07222146af73209426381fb01bcb1ee065151ec53dd21dc230991d7655db1c6cb7891b3a39f71ab581d41aad02eb19ebb08b192a97651862cfa11834d3d417a1b67b170acffc16c1413d15ec6578151a7fbe13fdbb8e139e84031274271f11e8834f11a848f41118ae2310c0f8d610a5f23e1093a4811051a07c103c50d80f1a8f180eb36fee0e4caadf0d62f4770cea218e0c5f8b2c0b6140a40b3753ae0a3b6f920a12b738097066f307eabc9307c60dac0603de5205a7da2804ba35090358308b030749f802c263b60226460a01b746f10114fc3400635785
  | 5, 1 => 0x4f4b98ca4dba13d94d2447044c58eb244c482aea4c12fd2e4bf9dc7d4b9b661a4a2d514949d0892e4975f733491ddf704907ac8b4890a86445f92bb043ae1f92439bb686426ef90042243dc54143976f4131d245407d707040634061401249aa3fbab6853ef2f7a43ee36edb3e8968c03e28c6803dfcf2603d4b4db13c1985063bcdb0173bbb05733b7f6bb63acdc70739f68acc38de210e38be9406384fa27e36abd2cb36771fa6360a4df133fef69f336a84343366ba9632058bbd31f69068319758dd3043c2882f1f26122e661dc32e5589b32d63b4092c2ef8bf2c158e4e2ba672632b983f4a2a9ca23629f64c3f28649f65277996242711e0da26f9ffec
  | 5, 2 => 0x74afd89374290721732a230072c682b371983b8a717ddc247131311670e1da3e70a16a70702228056f82be186f5a50c16df9dd2e6dd40baf6dc3db896d1b081c6c0ec8266b9227326a78289b67e23e3366aafb3566a2397f66383af16612986f65a9965564e9b1856420b56b641a4ef863ff667e62e118ad6257bc8b61429ba06108b4a661004eac60ea667260ba818960b81260605b6974603dfbc8601d129f5fda35e15c87d25d5c35ced35c0a2c425bfa9b515bf398fe5bd815d25ab7baf859b170e85929dff2562e7762557aa73e552e0ee65510b832549d52e05426f8ea53d4235853c8a001535ef61452b5a2405187bc6a5184547b50b2e13d50650275
  | 5, 3 => 0xa4135436a3861d2aa221ee1ca0c124eca09b826aa087af2da07f437da033ede09f99f77a9f8ff2349f6312b79ed224529ea1f9919e9f12579b73506d9a99ba209a8f1a65991ac5c397960fbe974a7f0895c33bcd94ebff9294de40f1943a5ae393944f7492e07a899280facf922eb6079122f7da9098e6e48fc0fe278f57f4238f07f45b8e91686c8e0431608d6cf9fa8cb4e2518b6661768a31fb0b8852ec2087ed8787869be7298510a9708457fc7183cab31d8284654580dc084880bfed917fba9b767f84d52f7f1e707b7ed738387e8d12ed7dd4a3677dd145967d2834797cfd730f7cd8523078bff03a77c5e41576af5c46760a0c3b7571714f753798aa
  | 5, 4 => 0xc5a7f144c55905afc5405cbac4941fb2c46a59d0c41a7408c1670bdcc1618a32c1080d35c10656abc07fbf47c04ff58cc01ac2f6bf7d75c1bf27081bbdd68d73bcbe5491bc9ace6bbc32bdc0bbe132a5bb5f7875bb1abd86bacfaaa7ba713deeb96c0cafb7ffff13b7c462bcb792e7efb7522a0eb709052bb6564debb614435fb5100013b4cd6d01b4c367bbb46862b9b44843ddb4462d7cb4309472b3872ab7b3573619b2f44ee9b2f20267b2df81cfb18e13bbb18650b2b1109969b0747bbdb0524680aeeb9ad3aee0f19faebe14c7ac212585ac083952aba85603ab4c49c0ab0bd9f2aab26562aa98449ba9c368d6a993135ca8e21b2fa620dd1ea5199e46
  | 5, 5 => 0xecc3924feb998364eb8735a7ea88817ce9288449e8849b14e84d20bae7c85031e7a658f0e7078ac3e612c585e5b55df4e454eb5ee418c6bde3600bf2e2e2fc4de1241040e02bea90df4ff44bde936dabde6c910dddf08cacdd17b2d6dce2de1ddc385742db7c110adb185cb3daa4e0b2da55f51dd971e948d94f8af6d8c6ba5cd6aee3ded4435323d31f2b98d2b4cf6ed28edd87d2613793d23f0256d12d945fd11ae9bbd0d856a9d049b20dcfd5bef7cf89cd3dcf69f257cf689545cf681bdbcf566f14cea4ca65ce9f8236ce179359cdd2f086cd79e8f9ccc8444accb6e9a1cc26a5dccc0bb713c9cf7b57c8b0ceffc83328e4c7fb7409c727ee15c5da6d8a
  | 5, 6 => 0xff254b09ff1413e5ff00e2d3fefe8f34fed28834fe841177fe346b2cfe09ab91fd41651dfd37ebb8fcb42e11fb727cb7fb602efafb50477afb39029cfaba650efa9a8f1afa2f12f5f9e99bcdf994871df974e5e4f94fe825f9318424f8b01e98f89db58cf80865aaf7f8e33bf6b81c0bf63e8bf1f5a912faf5848f2bf4e13bb6f3981518f3240233f1d4b324f11d8868eef14cb4ed686bcaed62c731
  | 6, 0 => 0x5bbef9d05b3a51d25a6104c859b170e85922cc4c57e82288574b4604565f419e563554a85538142c511154874f8f85b74dfb95c34c12fd2e4b61587f49326c264819c3954637039645b86608442f851e43a0e08241927572409d7cfb408eef933c1b896239319bff373f3f52334b21b4326b20ce324db3222f37f45e2e5e0cec2a4df54528582eb22736583c2520daca22b924ce21ace4d81e0993d71d85efa81d5f388d1bd657a31b47b3071a87ce371a3e8cc6199d8330187b9ded15dc187a13aecff9133129de1225ef0f11fc021911f640cc11974a7310d86e840b4df6860b18c3f00a5f59d8072805f0046a0da902c842b102c263b601544ee50044dd0c
  | 6, 1 => 0xbc2f3210bb2028ffba5851bbb9c24efab46862b9b2df81cfb2bdca6fb2b594d9b190f863b1109969b0fe4bacb05881c0b057c1c7addf19a7aad836dba7e198b0a6d616cca533bc04a48f69669f7be1039ec6a0fb9bb0e23797802a2a9685ac92941be06a938ea95e930576d2925face6923f5a4f8d6f2fcf89e16fd587ff544586cbb11186b9066d867d6cb085cbc80184f48bc6834da37881a9d3c57e68852e7e4eebb17cf491627b41c38279f6a2a776a4735d7446857571983b8a706dc759700f5aa06f26fcaf6f0a29616bf46a9d6aae1cc56a067f6b69a5c71866383af16612986f65ab03e5651171816474b6dd61bf423760ea6672605616d75f87fe1d
  | 6, 2 => 0xffcb6dfbfe553713f7e343a0f6e1b421f5b0665cf4cd84dcf4911456f11d8868ed314b8deb85b027ea97f874e99d1351e794ad1ae58d1b5fe4e740f3e26157d6e24c0832de112e6bde036fcadc385742dabeff21d7bb23d4d324b38ed2eb8881d2613793d0d856a9d0ae69b3cf89cd3dcec8b417cab89c70ca089a95c99bd840c8cf4690c88f42a1c78f32a9c5da6d8ac2883e40c10833dcbe3f8268
  | 7, 0 => 0xfb5682bad2fd553fc94cecabba082a5bb6f26b9787ff544573562fac6a067f6b4b42de063c1b89623292ae142736583c1d5f388d1bac6aad10d86e840d863f3a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2f413077a8003
  | 3, 0 => 0xbd460804a505298401e6f503bd059804017a4c13014a8b03a5412804014999d3bd05b004
  | 4, 0 => 0x14a3253c9baf416a0140524a783a00a535a80401bda9e2480375d82950075a5056a00dd7a0a4401d695066802bc282d5004682949200dd05290401da8af24803ad26679005faf05aa00a5052864
  | 4, 1 => 0x1ba93556803cde9505005282a03a00f349a9d401bb45ea2803cd2a0950056a2d43a00dd7129e4a5059a500a029498295006eb92a0a00e3052924015e9253c97a0b54a014068af45aa00e149a9e4
  | 4, 2 => 0x14a8350e8029416ac5004170483a0082d5600401a2bb53c8020b5221d006ebb05aa00f37a0b34014a0a50880129e241d006e9a94925e82d4607501e6e414a802f414a01006fa5052a00f37929e4
  | 4, 3 => 0x15e0b514803f52a2cd0079bcd4f200a494f00401e6c416a80294982d53cde82d40280f34a6a5401fa9515e94a8c14a0140576a780200a505ab0401b9a9524803cde8291007da5053200ed8a9514
  | 4, 4 => 0x1d69414c8034d282950072a5052a00ed497934a505b2500a03ed2a0cd0073b9052a00fb4999e401be9516a803cdea30500526a783252a304607501e69352a802f416a01006fa494f200dd49a944
  | 4, 5 => 0x1da95166802bc14a01007aa4d4f200a505eb54015a0a50e8037526a75006e82947a00dd4a825401ee9414a802dc14a1d0052a0d40200a545781401e69404a8034578295005282883a00df05a924
  | 4, 6 => 0xe7720b5401e6dc14a803cd26a51006ea494aa00f76e0a54
  | 5, 0 => 0x1ba0bc4a49406eb34a0b5501cf7414a494079dd4a835501baf416a31406ea505793501ba94d6aa9406ea545aae50149a9e0e0d406e82d4b925014a0b66a01406ea505a93501ba9253c4d7cd282d5280601db752a295406ea3052925
  | 5, 1 => 0x1bb1d282d5407cdd4a0a55014a0b52e1d406ea94a0b5501bb15282954079a52a0b5501e69414a85406ed14a8af501ba9514a79407ecb4a0b55014a8c14a1d4074dd4a8b5501ba9416a354000dc94f12401bb45e82d5400082949074
  | 5, 2 => 0x3cd280d50000d15e0b5400029253c1d0079a5320b5500037529a950073dd4929e501ba93566794073a505287501ba92f3c5d405282d5987501bb252824d4075dd05292501ba9416495407ddd49a9e501e69354a79405282e1a875
  | 5, 3 => 0x1d77524a79406ea505283501d60bc6a49406ec34a0b550003752a0d50079a5460a5501b9a9e241d4075a505287501ba9414a29406ebd4929e501ba9506acd405ea505287501e69414a01406ed94a0b5501baf529505405282d52805
  | 5, 4 => 0x2941701d0079a505e25501e79d28295405fa505a87501e694f82d5407da505aaf50002bc16a01006eb94a0a5501db7414a494075c54a0b5501ba95182cd4000ad05a87401e69416a5d406ec948f175014a0b55401406ea505aad5
  | 5, 5 => 0x1e7ad282954000a505280401db7524a79406e8294f12501da9414a1d4074dd05a92500037526a55006ea545525501ba9414a09406ea5220a55c94a0b5181d807edd49a9e501e69417e95406ea505a89501bb55282d54000f34929e4
  | 5, 6 => 0x3cde82d5006ea52929f501f69416acd406ea4d4f0c501ba9416a594076c54a0b5501ba93a6a79406ea4d571e5014a0b5181d406e6abcf12501d69415e95405282d5707501e69416a994076dd49a93501ba0b526494052a2d43855
  | 5, 7 => 0x1ba9416cd5406e6a78b92501ba9353c4d4079a50a0b5501fa9416abd4076dd4a8b5501bb452a2b9405282d4987501e69353c1d406ea51e0b5501ba9353c6540528294f07501ba9416a81406ea5360a55014a0bc6a094079a505aa45
  | 5, 8 => 0x14a8c16a1d407ef34a8b5501ba9516a05406ea4d4f00501ba9416a714073dd05a92501bacd26a794068a545a87501ba9414a8d4076a5057a5501ba95082d5406ea54608c501ba9416a21406ea5460ae501e7b528295406ea3057925
  | 5, 9 => 0x1fa9416acd4074a505aaf501ba9416ac9406ed74a0b5501bac5282d54076dd92951501ba9515e794000fb4a0b3401e69414a794064a4d4f07501e37416a4940526a78b87501bb2529ad5406edb4a0ae501bb3d28295406ea505a9b5
  | 5, 10 => 0x1e37526a79405ea505a87501e294b82d54075dd4a0ae50105a920e15406ea505a95500029353c1d006ea52a0a5501bb6d26a794073dd49a9e501b69416a1d406eb549a9e501e69355e79406e82a9292501e69416a4d406fdd49a9e5
  | 5, 11 => 0x1f7cd26a794073a5052a1501badc16a954079a4d4f17501d77526a79407cf34a0a55014a0aa4a1d406ea545ab25015e95182d5406ea5320a5501bb252a2794052829438350192951821d406e6a78d125014a0b55e01406ebd49a9e5
  | 5, 12 => 0x1f7752829540528294382501ba9516a29406ea53a0b5501baf52a3054071dd4a0a5501ba9414a5d4000af49a9e401e775e8295406ea505cb5501e69356679406ea505bb5501d73d282d5406ea546525501e695182bd406ea4d55135
  | 5, 13 => 0x1f694178d54068a4d4f07501bb4529ad5406ea529a9f501bb4524a7d406ea505a8e501e695182cd406fa505a97501e694154954076dd45a9250003cd2a0d50078a505aaf501ba9416695405282d5980501e69506acd406e82d49015
  | 5, 14 => 0x1bafd28295406ea5052a4501bb252a2a9407dc14a0b5501ba8b53c494076a545a87501da95196d5405182d4907501fbcd26a794079a4d4f1a500037d282d5007da505fb55000375b8295006ea4d4f01501ba0a5241d406ec97a0a55
  | 5, 15 => 0x14a8b53c1d406ea5466b55dd4a0b54a0180006a78907401ba5414a494075a505e255014a1416a014000dd35a92401ba9253c1d406ea4d4f1c501d79d28295406ea505aa3501d69416acd407edd4a0a5501ba0b56449406ea505ab45
  | 5, 16 => 0x14a546829540529505287501e69416cd54076a545aaf501d77353c49406e82d4903501e7b52a2d5406ea4d591e5015e9416a79406ea505725501d60b5241d405282d5907501ba0af4a49405282d5781501bb1526a79406ea4d4f1b5
  | 5, 17 => 0x1e69353c014079a505287501e69416a71406ea4d529e501db9d2829540528d05aa5501bb25280d54076a505ab3501d375282954079a5420b5501ba94a6a4d405282d5287501bb6529ad5406edb49db5501ba94a82d5406ea52929e5
  | 5, 18 => 0x1ba95182c94000eb4a0b3401ba0b52409406ea4d4f03501bb252a2ed406ea50e0b5501e69516a794075a4d4f07501ba92f4a79405282d4507501ba9414a4d406ec54a8c1501ba9d282d5406ea505aa7501e77524a79406ea52a0af5
  | 5, 19 => 0x1e694a8295406ec94a54150003cd29ad50052a305a80501d60b55e49775282d4607601ba94582d5406ed17a0a5501ba95194d54076dcd4f12501e69416ac9406ed14a8a5501ba9414a01407682d4907501ce9416a85406ea2d55125
  | 5, 20 => 0x1da9353c1d40416a78907501e69415e95406e9b05a92501ba9415e5d4076dd4929f501ba0a53e494000ed4a8af4014a8b5541d406ea4d4f025015e9416a95406ec94929e501ba9253c5d4079dd7a0b5501929414a1d406ea5460a55
  | 5, 21 => 0x1e375282954075a4d579e5015e9416aa9406fa4d4f175014a0bf6a014000dd4929e4000294682950079eb49a9e500029353c010000a505287401bb6d28295406eb74a0a5501cf7528295406eb905aa5501bb2529905405282f1a805
  | 5, 22 => 0x14a0a50e154078a5460af501f7cd28295406ea505aa6501e694e82d5406ea535a9e501bb252825d4000df49a9e401d775282954071a505aa55014a0a53e1d4079bd05aa5501bb25e82d540526a78381501da0b55e49406ea545a975
  | 5, 23 => 0x1ba94282d5406e9505a92501ba0a54249406ea505aa9501da9355e79406ea505a8b501ba9253c694000af4a0a5401bb35282d5406ed54a0a5501e7b526a794075a5460af5014a0b55e09406ea505aa4501e694166954079a545aaa5
  | 5, 24 => 0x1e69414a914000f37a0a5401ba94a82854076dd4a8b250105aaa241d4055a505a87501ba6416a49406ebf4a8b550105a920e0d406ea535ab2501e694d82d54079a50529f501db7528295406e6a94f1250105aa5241d4000dd720a54
  | 5, 25 => 0x1ba9414a8140526a94f07501bb4526a4d406ea535aa5501ba94a6a79406ea49509e5014a54682d5406ea505281501bb4524a794076a5460af501e69416ad140529505a87501fb752a2d54000e34a0a5401ba94d6a554068a5052875
  | 5, 26 => 0x79a4d4f1c501ba9416a6540528905a875014a0b53c01406ea51e0a5501df7528295407ef34a0a55
  | 6, 0 => 0x1bb2526a79406ea4d4f17501929416a1d7764a505e356fdbb45282d5b76dc94a0b5601ba95182d5406ed14a8b5501ba9416a01775282d55256dd9295182d5806ea4d579e5f3ba9417ed5806ea505a93501e77526a79406ea50529e5
  | 6, 1 => 0x1f7cd282d5406ea505525501d775282d5406ec94a8c1501baf5282d54078dd4a0b55dda29416ab9baeec94a0b5600037526a790000a505a87401bb6d282d54073dd4a0b55dd9305282d58079a505aaf5dd4a0b53c1d806ea5460af5
  | 6, 2 => 0xdd4a5416a95806ea505a81501bb4526a794068a505a875ddb745282d5b764a505a9e6dd4a8c16a4db75282d5507601db75282d57768a5460b56dd4a0b54a1d806ea4d4f1a5edbb25282d5b75282d579e6f3ba9416a798079a505ab35
  | 6, 3 => 0x1bb15282d5406ea545a9e5dd4a0b55ea98052a305a875ddb695182d58000dcd4f124f3ba9416aa9800082d4907401ba0bc6a49406ea5052875dd4a0b55e95baeed14a0b56f3ba9416a958076dd4a8b5501ba8c16a49407ef34a0b55
  | 6, 4 => 0x1d69416a1d406ea505a8a501ba9415e954079dd4a0a5501e69416a01406ea505aa55dd929416aa98000a4d4f07401ba94a82954000dd4a6b54ebba95182d5bb6ed14a0b5601d77416a49406ea505ab25dd929416a95bc6ea5460b56
  | 6, 5 => 0x1e7ad282d54000a505a80401db7526a79406e82d4f12501da9416a1d406ea545aaa501ba9416a094079a505fb5501bb25282954000f349a9e401e694178d57b6ea5460b5601db7416a49775282d529f601d77526a794079a5460b55
  | 6, 6 => 0x1bb3d282d57768cb4a0b5601ba0b54a497aeea505a9e601da9416abd4079ed4a0b55dda29416a29b764a505a876014a0b53c1d406ea5360b55dd4a0b54a85b768a505aa5601ba9414a7d7764a505db5601d69416abd4000dd4a0a54
  | 6, 7 => 0x14a0b5541d406ea5320b55014a0b50e0d775ea505aa5601ba9354a79405282d52875f3ba9416acdb75282f1aa56e7ba9416a95806ea52a0b5501ba9414a85406ed14a0a55dd929416abd806e82d5512501e69416a797752a305aa56
  | 6, 8 => 0x1e69416aa94000dd4929e400029414a1d006ea505e25501cf7528295406ea505ab3501f775282d57b6ea505ab2601e69416a95406ea505a975dda29416a1dbaeea505aaa601ba95182954000dd052924fbbb25282d5baeea505aa56
  | 6, 9 => 0x1db75282957764a505a8c601d694178d5406ea4d4f07501fb75282d54000f34a0a5401bafd282d57aeea505f356dda29416abdb75282d529e6dd4a8c16a1db752a32e0b5601d77528295406e82d4907501baf5282957b6ea505aa56
  | 6, 10 => 0x79a505a87501d375282d57752a305aaf601ba9416a31406ea505aae5f3ba95182d5806e82d57925
  | 7, 0 => 0xdda29416aa0375282d53764a505aaeea505aaf5f3ba9416aa037528295375282d552eea505aa55dd4a0b53cbdb75282d54079a505aa75dd4a0b5501ba9353c9ba94178d57752a305aa80dd05a924
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000a0a00004140000041400008080000282800010100000101000000a00000a0a0000014000000140000020000000200000010000000100000000a0a0a0a0000000140414040000000280028000000000405040500000000808080800000000404040400000000028002800000000000505
  | 1 => 0x2000200020002000140014001400140280028002800200500050005000000a000a00080008014001400000000028002000280020040004000405050080008000800080040004040404040080008002800280100010001000500200020002000200014140000141400028280000002800040500000405
  | 2 => 0x80808080000000101010001010100202020002020000404000004040404802080208020803000100010001000808082808080829010101050105012020202020a020a4040404040414148080808080808090101010101000020202020200020040404040004000480808080000000101010001010100
  | 3 => 0xa000a000a00000140014001000100280028000808080d00050000000000a0008000a00080101410141010101202020282020202c040404050405048080808080a080b0101010101014160202020202020240404040404040080808080808000101010101000100202020200808080c04040400050005
  | 4 => 0xa080a080a08080941014101410000282028202800280504050404040404a080a080000000140414041404140680828082808000501050105000500a020a020202020340414040000000280028082800280d00050005040504a000a000a020a0340014001400141680028002800280500050005000400
  | 5 => 0xa0a08000a0a080141404041414040682808082828080505010105050000a0a02000a0a020141400141414000282800202828002505000105050001a0a00000a0a0a0b41400001414140282800002828202505000005050101a0a00000a0a000b41400001414000282028202820282504050405040500
  | 6 => 0xa0a0a0a0008000941414140000000282828202828282505050405050500a0a0a080a0a080941414041414140682828082828000505050005050500a0a0a000a0a000141414001010100282828000000000505040405050404a0a08080a0a080141410101414000282820202800200505040400000000
  | 7 => 0x141414141414140282828282828202505050505050101a0a0a0a0a0a020141414141414001282828282828000505050505040504a0a0a0a0a020a0341414141400140282828282020202505050504000400a0a0a0a0202020341414140404040282828280800080505050500050004
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6e9992f25e0670d747b94e03ec4c0f3072942022c4c071062040020c0802747b94e03ec4c0f747b94e03ec4c0f641990e01e0440d1062040020c08022014b820832d4550004280081290500000000000000002014b820832d4552010902002044050004280081290502014b820832d455201090200204405
  | 1 => 0xf57ffdedbffdcfff57ffdedbffdcffd56f6dcdbdf98faf57bd5ed3ed4cafd56b45cd3cd08aae51df9ed9f3d4fd641990e01e0440d641990e01e0440d91666d0da1f98f2b176fd2da3fdcf7b176fd2da3fdcf791666d0da1f98f27efb96f27ec6f0f7efb96f27ec6f0f7efb96f27ec6f0f
  | 2 => 0x4e8902d25c023080a80021240023000a80021240023002010902002044059be66f1fe1fbbf20a8002124002300f57ffdedbffdcff91666d0da1f98f2b176fd2da3fdcf7b176fd2da3fdcf791666d0da1f98f291666d0da1f98f29162450d20d08a291666d0da1f98f29162450d20d08a28104690d81390f0
  | 3 => 0xa80021240023000a80021240023000a842a12c12b3500a80021240023000a8002124002300fffbd7ff7ed6faf7efb96f27ec6f0f6e9992f25e0670d6e9dbaf2df2f75d6e9992f25e0670d6e9992f25e0670d4e8902d25c023084e8902d25c023084e8902d25c023084e8d2ad2dd2b3586e9dbaf2df2f75d
  | 4 => 0x6e9992f25e0670d4e8902d25c023084e8902d25c023086e9992f25e0670d4e8902d25c023089be66f1fe1fbbf29be66f1fe1fbbf29be2471f60d2ba29be66f1fe1fbbf29be2471f60d2ba21ae2061260c2b022a90923242067050a842a12c12b3502a90923242067050a80021240023000a8002124002300
  | 5 => 0x8b846b1fc13b3f091666d0da1f98f291666d0da1f98f291666d0da1f98f28104690d81390f0d56f6dcdbdf98fae51df9ed9f3d4fd91666d0da1f98f2a114f92d833d4f58104690d81390f0a114f92d833d4f58104690d81390f0a114f92d833d4f58104690d81390f06e9992f25e0670d4e8902d25c02308
  | 6 => 0xfffbd7ff7ed6fafdfeb47df7cd2baaef9dfbffdf3f7fdcf8d6bdfdd3b3f8ef9dfbffdf3f7fd9be66f1fe1fbbf29be66f1fe1fbbf28b846b1fc13b3f08b846b1fc13b3f08b80431f40123a08b80431f40123a0ef9dfbffdf3f7fdcf8d6bdfdd3b3f8cf8d6bdfdd3b3f8cf8943df5c123a8cf8943df5c123a8
  | 7 => 0xdfef6fdffdfbbfafffffffffffffffdfef6fdffdfbbfadfef6fdffdfbbfafffffffffffffffdfef6fdffdfbbfafffbd7ff7ed6fafdfef6fdffdfbbfadfeb47df7cd2baafffbd7ff7ed6fafdfeb47df7cd2baadfef6fdffdfbbfadfef6fdffdfbbfadfeb47df7cd2baafffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8d2403a0b001e010d1023e1a003c028d3423e1b003e030d1023e1a003c028d2403a0b001e01080001800001c00000000000000000080001800001c00dfeec3bcba09e55df2ec3b4b209e11d72ec234b20821198ec41981a09e4590ec40181a082454f0283a4a001c1008c001880801c448d2403a0b001e01
  | 1 => 0x6713a267a06203208c001884985ccc00c0000849840cc00c0000849840cc00c0000849840cc00000000418408800c0000849840cc8de403a8f985ecd00c0000849840cc4f0283a4a001c1008c001880801c44080001800001c00080001800001c008d3423e1b003e03081021c10003c02882401801001e01
  | 2 => 0x1c00459418890ec5c185f9c3cd10c85c184f9c1cc90ec5c185f9c3cd982c5d901619f01902c5c1016183016f13a3e7a063c32ff3fe3f7b26be336fd3a3efa863c76ef37a3e7b063e336f13a3e7a063c326213a04700620326713a267a062032281121c30063c222011204300620226713a267a062032
  | 3 => 0x721bfc57067a132b03d7c53167a3236f13bfe7a473d3220113c430472122f22fdc16167833190ec5c185f9c3cd98ec5d985f9dfcdd7eede3cff9c3dd98ec5d985f9dfcd9dec5fb8ff9dfcd90ec5c185f9c3cd90ec5c185f9c3cd10c85c184f9c1cc902c5c10579c3894f029fa4e595d9808c01d884d95dcc
  | 4 => 0xf2fffc5f5ffe3ff72dbfc5f4ffe1fef73ffe77f7fe3bbb0fd7c5b5ffe3ef20113c4345f61aaff3ffff7b67bf33721bfc57067a132f73ffe77b67a3336f13bfe7a473d3220113c430472122ff3ffff7b67bf33f7fffe7fbe7a377ff3ffff7b67bf33ff3ffff7b67bf33f73ffe77b67a333f23ffc57167a333
  | 5 => 0xf2efdc1e5ffc3fd7fdbffffefffdfe77dbfe7feffe1fe72dbfc5f4ffe1fe77dbfe7feffe1fe72cbdc1e4ffc1fc72cbdc1e4ffc1fc7acbdd9e4ffddfcffefdfbefffdffdf7efde3efffc3fdf2efdc1e5ffc3fd7fcbdfbeeffddfc7acbdd9e4ffddfc72cbdc1e4ffc1fcf7fffe7ffffe3fff7fffe7ffffe3ff
  | 6 => 0x20d13c4b4df61ee20113c4345f61aaf7fffe7ffffe3fff7fffe7ffffe3fff2fffc5f5ffe3fffffffffffffffff72dbfc5f4ffe1fef7fffe7ffffe3ff72dbfc5f4ffe1feb0fd7c5b5ffe3ef20113c4345f61aaf2efdc1e5ffc3fdf2efdc1e5ffc3fd72cbdc1e4ffc1fcf22fdc1657fc3b920011c0245f41a8
  | 7 => 0xf7fffe7ffffe3fff2fffc5f5ffe3ff7fdbffffefffdfe77dbfe7feffe1fe72dbfc5f4ffe1fe72dbfc5f4ffe1fef7fffe7ffffe3ffff3ffff7f7fffbbf73ffe77f7fe3bbb0fd7c5b5ffe3efb03d7c5357fe3ab6f13bfe7e5f7dba6713be67e5f61ba6713be67e5f61ba20d13c4b4df61ee
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840400061000001440c00051020001440400041020001040400021030000840800021010000840000000040000000c0000002000000040000000
  | 1 => 0x124400004810100038408000d10200030408000a10300028408000a1010002840000091020002440400091000002040800081010001840c0006102
  | 2 => 0xa018804280220109020804188d20206008804144920302234808080e20202028808080620200234408004d102001304080049103001244080049101
  | 3 => 0x344082029103880a34082025103080944082024d020805300920112234808380a2020e0188082806202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 127 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 127 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 127 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 127 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 127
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
  | 3 => 6
  | 4 => 197
  | 5 => 837
  | 6 => 196
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf9e5bf1dd7ed3931cee1ec51abeff93097c20edf64a29e93
  | 4, 0 => 0x526c49f551a95934517d0a4d500ddeca4bf4901b4b5da2b84b00ba664a6e82e04a0bbf1a488752654472e6de43dd88fd43d6c932439bb68641a21531414fdd7840e645c73b824e563a51dfad39c3bce138b99bcb3860c82b369db4a0363bc995357550773393110632c6512b31fb3fdb31f69068304fb6b32ed412ed2ccb6dad2cc56b0828882416257b509b22eb3a2b2278507a226a83b422513a2c2142dd2e1dc230991d7655db1d5f388d1d3d03501c3920911bd657a31ba0a6ca1aad02eb1926c520170e49f416246d0414f6e1ea14d7dd431294ea76107c463a0f4282400cea218e0c9b46390c2712a40ba3d3b60b6140a40afb565606ab583a0010b629
  | 4, 1 => 0xa1376e06a0f1a3aba0c124eca033ede09da5b8d39c0b3c829aa5fc9a995915b697f62100965673699612f5b29488a1899280facf9122f7da8fe50f888df724568dab49988d0a9f6c8bd05089881d7ceb87ff544586b9066d86a1a3178510a970849e0a6883c6e0d88197966a7fe8f6e47eaa25c47d2834797cf491627bf93c2b79ccc62779c836b47935f63b76daca817664bfa17643ef6e74582f8d72e2fc0c719cae347026b5ae6c7f7a63679ee69e669ea7c466383af165ab03e564e3058e6386054f61226dfe601d129f60043a965fd5de3d5cf6cdc45bb6e46b5b89050157ff3fd657e8228857c9a0d757c5ed4b56aab00d565f419e53b6e7f1528a22d1
  | 4, 2 => 0xf6edfa2af5b8669af5459d2df49f18e9f0ddae33ef60085fee57b87ded62c731ed29851feaa2c04de90cf044e8be5679e8a3b9cde7c85031e794ad1ae2344260e11d49dbdfce6728dce2de1ddc20f8d4db84db28d9dcfe58d834bbc6d82d11d8d808a066d7381ea7d674d5fcd391e493d2fd553fd2613793d23f0256d10db14cd0e2329ed0d856a9d052065ccf92aa0fcec4e1d2cdd9d891ccb6e9a1cc50f7a7c5405cbac2883e40c18edd11c06d1b9fbf99936bbde0fd06bd82b9f8bc9ace6bbb917ca0b7b11e74b7115b07b1b21f1cb10cbcb9ae840649abeff930ab84514ca811469aa68705fba61b112da434e19da4275490a2c7a1d1a2ac00b3a22b8425
  | 4, 3 => 0xffc946b5ff28bd41f974e5e4f89db58cf723b866
  | 5, 0 => 0x13919ed4133129de12ea92e112acd06b1294c5f8126e40141249ec1312440dcf1225ef0f10d86e841033d93d10240f170fedda950fc991340ebbf8300e509bd20da4929e0d9cf67e0d863f3a0d77a8ef0d74727c0d4f48db0c9ffb170be8f85d0be5d5f40b6f056e0b6b1c990b4df6860b274dbd0a8b30110a865b810a183ebe09f8d2a209b84eb909b307c609519e1209024f2708d050ed08ad6bfa078f44f20691155e066b6fa10644dd2c05820c4d0541866b04f6570304bbfc4204b48f43046a0da90424c23b03f92b6303b4ebee0391a2f9033467f202a08f69025c34d301b7d8070187f1fc01608e6701544ee5013b055d00a9316d006ae14d0044dd0c
  | 5, 1 => 0x26d35cd126b08ece266d22f3266adcf72659ca7726165dad2553e34e2520daca2451b68d2425fd4c2423cd1023eef55a2372286122b924ce2293196a221d971521c4687921ace4d8208d757d201f36a82016055a1fbea5981f9662cc1f8b782d1f6fba031ed32c591dd1f8d11d5f388d1d4d6bcf1d3d03501c8f1e7b1c853de81c30562f1bd657a31bac6aad1b7852b31b47b3071b104d011b0d2a981a87ce37199d833019876c171877e9f31803202f17c6454417b3d84b17316c92170c085b170b0a8916e0b85216bb67831661be98164b6e6b162af76115dc187a15423c4815319d0c151ff5cb15169e59150c6dfc1492bebf13db13d013aecff913a96345
  | 5, 2 => 0x3ac808fe3a5457f639d0cbfd399abe5b394f6fdb394ec212391149683823dcf8376fdf62376c08fb37507ca936e70f1f368536a1367ec1fd36461c4635e7937535e3281135a0c147359e6f8c354d98c5334b21b432e3c3cc32d6052b32c6512b32b613cd329d36083292ae14327615b531dc8d8f31c240ca31a7911931744fa1316a9e1c3153a927303950572feefead2fd115742ebf76a02e7e35862e5e0cec2e269e5f2e0d71ed2dba6c132daaf2242d5d6dfe2c3a02322c22113a2c1b32e72bdc4c3c2b9422fc2ab714782a7b11002a4df5452a423da02a276d6e29442c832915e89728582eb22844b457279f3e9727930fa82736583c27275f54271ec7a2
  | 5, 3 => 0x4c9f7e824c2197694ba732674b9ce8ab4b9455ff4b61587f4b59fb544b537e414b42de064b36cf264b0b14bb4a60f4604a527b2f4a26be3b4a1407c149ca9d5749a01a3d4982127149326c2648de13cc48b71a61489a4c85487e973b472e3977465e2ff44637039645d6e08145b03cfc45a1adeb4522743444d54f0a44d48f3a442f851e441228f7436517d943207c3e42de67ab42b4896b42a6793241e3127441701ea64161097e415894d141226ef240fa8bee40cdc72740bd5b08402c36fe3fe87a6e3ef34c853e858a5e3dff97b23defdce03dc8a0b33d6a16ba3cd2b41e3c76b6c83c1bd3363c1b89623c0939fb3bdd38e03bda29753af3cb483aed902d
  | 5, 4 => 0x5fa9c4c55eb51ade5ea7643f5e3cf71e5dea8fe85d99a83a5d420ec95cfc954b5ce684495cb416345bbef9d05b9ea6335b91a57b5b3a51d25b1f7ea65a2b748259d2fe4f59d2070e59b9f92a58a2939858126377580d359a57e8228857e1bed157d03ac557c9a0d757a81cf656e6f95756c1ff89569ebfd956770cf6565f419e563dc5f755d09d0255c20f1c5589310b5545bf315538142c552a558b54834ad854644f5c54266d2b5400502153f1c65453330d3953249f555316c74b51ba568d51a9593451982ec85116a724502295bb4fb2903d4f7c0ef54f7995a04f71a2834f1ddf904eceed0e4e37b9f44d74b80c4d43100d4cb5d9014cb3d4034caed90a
  | 5, 5 => 0x724229407224a1df721d2ee771f4f2f671df44e8718942a2717f4f577168ddf17140e33170e4f8e4706dc759700f5aa070019bff700061b86f6248b06f5eea096f3b95d06f32ccdb6f0a29616e50d8a86e2e247d6ce988b26cc7f7be6c280db46bf46a9d6b9d7f536b8b76776ae34f5b6ae1bfdc6abca6926aae1cc56a85e73c6a29fd9f6a067f6b69f3283e69350fa768e6f6e767c3795367ac2ebd67249dc76716a7de66c2ec2d65da360165cfb2a965ab03e5657f206964d6df4063a5ba5b6360d09b633ee9ef62e44f2062997ad56201d55661bf42376199052961934fe0617f9a78616213b861496f656102738b60d05e3260ad51b9600a6ef65fe50abf
  | 5, 6 => 0x84f48bc684e6cd2584b6339f83e3c3b683bb56218377f543834da378825ae2cc8253f403824e7da38209bc0881e5101981a9d3c58148f26d8147f4a581423dad80d63a4080450b5f804150037fc2e3797fc011837faf7c137f4d59567eb86f197e744d9e7e4eebb17d089dd97cf491627cda8e897c2424187c1495307b82ea437b4db7ad7b41c3827add0bdc7a6e12a77a2462267a1d270c7971d84679619a3278de0d3078dbf22678d1890f785b6ef87791726876e6745176c6c56776a4735d769be5807683f48876593d45760b385175eac0d275b51572758bdcd9754da39775403e9a73b75db073a60fd173706ca573562fac734428ce73055ab172ba1200
  | 5, 7 => 0x9be4854e9bd259609bb0e2379b62fde49b2e82099a9358f19a82e9029a71312c9a563b4b98e1b4c898ad8da5984b0ddc97d108d097ae17949788b67897673fcd971f9863970161d0969ae9a5967c67f49647e3cb960915b595f6394d956c83da951208bb9509c014948034cb941be06a938ea95e933ff71a923f5a4f916fe35291587d8c9148614d90cb80ad90ae3df68fcada1c8f1005fa8ebc160c8e7ab04f8e41f9328da2cac28d7416558cd440f88bbc3f588b948d6c8b7ca6c48b755f128a73b42189e16fd589d276ed89ceced0898702c08905396288d9855887ff544587d35ee1873ec2fc8720f5d786ff542886cbb11186ad7dbb867d6cb085cbc801
  | 5, 8 => 0xb08eb642b05881c0af89b0d2af1233e8aee7505fae840649ae5a1953ae079da9adec6b3cade2501aac4b31d6abe3b327abab52b3ab3c8b3caaf6b154aad836dbaabceab2aa6c5244aa4f3bf2aa2271c9a9afe6aaa91e12baa89fb36aa889c720a857d81ca8140e67a7b2172ea7802a44a7170c2fa68705fba67d5498a5e25c31a5d597afa5cc5c6ba54dbedda541604da53706c0a497fc34a48f6966a3eb3d8ca38ee5d9a30b3694a2fa70aea2c7a1d1a2279f30a20c24b3a19cc0d3a11aaacca0e637fea0cc750ca0a5b1c2a09737f6a08fe4c3a0361526a02856859f6250569f0e570c9ef9e2739ec6a0fb9e9300a99e5fc1389deb3d6c9d58c47f9cecb43c
  | 5, 9 => 0xc2883e40c25538e4c22f0fa4c22abc60c1549b0cc1530e88c141f068c134715cc11412fdc0f40744c0dec83ac0c5276fc06a74ccc04ba491c0294cc3c023d2f5bf6b265abe6e6d9fbe1940febde0fd06bd8ace2cbd2d7329bc7bdd1ebc4ff51dbc2f3210bbe2f9debbde5d15bba65bc7bb988594bb5452a5bb46dc32bb2028ffbafda443ba5851bbba082a5bb9e406e2b9a313d8b988dffdb9675fe3b8f16f29b8d7d5acb7e789acb7e32bc5b7888da2b77d7b5db779e6c5b7260eaeb6f26b97b5f399f9b5ed59c5b5caad7db59c4437b5814584b56ce053b5011018b4f87185b4f12938b46478dbb3225450b1eb0858b17a2816b1132ce8b0fe4bacb09c7bb7
  | 5, 10 => 0xd808a066d7f0c7cdd7e9861cd7bb23d4d7b2e34bd7362446d64d18b9d639cc32d61e22a6d60916b7d5d74260d550249fd4d5976fd46aab74d430b21ed3d52b5fd34fc128d31c3e49d2fd553fd23c46cdd1c6b16fd1484b43d1325535d114a82cd0ae69b3cf2a1dcbcf074846cee03376cec93808cec8b417cec4e1d2cebc5584cd92cae5cd51f4fdcd1f16c1cc46f367cc336b98cbf3ed8dcbda6daacb3727f1cabe127dcab89c70ca82d629c99fa5cdc99bd840c94cecabc93a1718c8cf4690c8ca687cc8078576c73c71d7c668b0f8c6059d41c5b390edc5a3a6d0c4cff5f5c4cb903ac3de19cec3c243d5c376f9dec33b1330c2ed658dc2bd5246c2a48efe
  | 5, 11 => 0xe9f3ad30e9c433a4e9a57770e99d1351e90158e9e8e93e66e8613f72e83b52bae794ad1ae77fadafe77e494fe6f81310e66c9d22e5fc3cc3e58d1b5fe56f3226e56120d6e47cd022e4621f40e4136ea8e3d6bff2e311205de30f70f3e1869009e1817bb1e17a68eee15f00c7e13f2c9ae0e0fcd2e0a2bb16e08f5faddff89ac7dfe05a52dfa2d6aedf73ec09df5bf06cdf067ec3dee6b4fddee21819dea7d4c5de462b89dde44486dd94208fdd4968c9dd3d5b49dd143633dcf78bf6dca13d9ddc6d14dfdc67abc2dc295e5adbcf31c7db62e52fdb102144daf2096adae31082dabeff21dab14080d9eb3a51d987405ad953b593d949744dd8f0f460d85c2b04
  | 5, 12 => 0xfee45290fe8ab7fdfe553713fd817a2efc820d11fc2b8897fbfc4ca6fbeb6cf7fb5682bafb2f96f1faf3ccaefa6af5d4f9d74e10f9a6b607f8443368f842e67af840fcf5f7d38faff70e3b58f700a4cef6edfa2af6bb527ef66be3d9f65ab7a9f630427af5bf5a0ef5b0665cf59e6e8af48807d4f411c9f8f3ff0f3af3f54b8bf3c83ad4f39db464f34082a2f2f38682f213fa7cf1e858d7f186c370f137fa1af0ddba22f04396cbefd73a90efaf1930ef99b482ef399439eeac71d3ee9d78ebee953b96ee83df6eed6d19e2ed29851fed0a25adec6e0801ebe438f8ebc4a27feb85b027eb76b73feb7655f8eb0353cceae16bbbea97f874ea8a39d3ea6113b1
  | 5, 13 => 0xffff1112fff4b785ffbdaf5aff4644d7fef7a92b
  | 6, 0 => 0x56e6f9575528ac3652bb47744ff457fd4cc9c2c24cb5d9014c3906574ba732674b42de06487f7b2845e3e9e64568f6ce440598284340e77442ce2b2242c9ceec42889dc34114cf573c4cc9d23981e06837e4919c376c08fb36ff2d1936e70f1f367456f235df6cb5342882a53343db733292ae14302e1caf2e0d71ed2c5aa40d2c3a02322ade5b4c29442c8328e2458027275f5423eef55a23265e7e223dea862186a7e420109fba1ef19f6d1ed32c591bac6aad18ee3a4513db13d00fc991340e412d580d863f3a0c04bc1a0b2b6e940b274dbd095449490938f3410644dd2c03d5d6a603cf3e6d02e12cbf02b73fc901a249d2013b055d00f19af3006ae14d
  | 6, 1 => 0xa93af818a7882a38a323e413a2c7a1d1a23077e9a0720954a0361526a02856859f6250569eae11809dfd40b39cb42e0f9baf5d2798ad8da5971f9863969ae9a5962d7c5f960915b594e81bc593f68ed193f1f37490ae3df690548c5f8acb18fb8a141f9c891df74b88edddda8740ea428732424585e5f5cc84ca9ed0842b2b7e8404690c81e510197d7d2f807cda8e897ab4b8cb7a997e7a7a12f173797c3680785b6ef87834a785769223f675e5e7d575403e9a749233d2739c0b8173562fac6fe56daa6d1b980f6b8b767768efe535660e4dfb65da2671654fae7464856d1161496f65612ec72d600a6ef65ed914ca5bf117665aebdb8f598783f2594e9ccc
  | 6, 2 => 0xfa2a98e0f6d46650f5e23ef6f46f1823f39db464f1a61a26f17b5592ef852c3aef0dda48ed0a25adec91e0c4ebe438f8ebbd695feb9bb873eb03443ce8e93e66e8e52a94e81165c4e3ab8e9fe3423083e17a68eee179a31bdf4b9912dd3d5b49dc7463cfdaa88980d9fb260bd9ba1706d71e9d91d61e1316d5e2d6c2d2fd553fcf2a1dcbcd9229a9cd51f4fdcc46f367cab663bbca942587c94cecabc7f748edc7a0a4f7c47e8f1ec3ecbb2ec109394bc089ddd3c0294cc3bfc0295ebe6e6d9fbdb812fabc05451abbe2f9deba082a5bb6f26b97b5573a7ab4611229b31217c7b13148f1b0cdb3a3af5537b9aeadb2c8ade2501aad420303abce5f2caa3e3d94
  | 6, 3 => 0xffa18105ff31ef37fbfc4ca6fb5682ba
  | 7, 0 => 0xe3ab8e9f81e510195ed914ca4c390657
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xbaeaaebae
  | 4, 0 => 0xfa10860110614d00514602f886135503348d5fe44aee017600d58351bb5bb440305d1883c42061811a2aee12fb80181
  | 4, 1 => 0x7e2bf520fb750ef10f505baed087df1f3bb510645852fb1710000806e5c5101ad1071dd4203b7504f046d3019abb2d75
  | 4, 2 => 0x603d5f0185083ee6800eea5f00f500141105604b860a620d3e8b4e04f358d670ebd741adb6f108183b91136b8fd7862b
  | 4, 3 => 0x351851ad
  | 5, 0 => 0x10004460300660c04418318621f6412402c88043cb06b5c125e392b8f0c45de0005465c54460c50010e021104f185005
  | 5, 1 => 0x4d68511704b0200d26866061041812462c805e3907c30c319d8df2c53c448801738f0c478460815835512f7c8d463c8
  | 5, 2 => 0x15818104f0040401866814545d80400030d8257944203d43183240bdf19238f4801835ee3c614156b80160500039c043
  | 5, 3 => 0x7c53eb0cb7cf400151681b980c48000010c44442c56090c46041097c14973c010f10e04310148018669f5c19013c1395
  | 5, 4 => 0x2cd0eb10018012e4800c06110600431883d2346240b4819810b24f2482041526187c105a04634100b1005c43d24430d8
  | 5, 5 => 0x10360e7cf0c00052c30d81435042110c60c818d04b6016046072004815c419a7c60c15401001830550d12090111850c4
  | 5, 6 => 0xc32cf8010181867d312b4843d73cdb8061810660f79144b61e2c36040017867810ef0e0457d461001883d83c628f345
  | 5, 7 => 0xce80519a56e3c418500b05825f3c648f4416005d70c015a6007803c419860f0c05002c10434800c30470da00354800f
  | 5, 8 => 0x6860585c30c07c10c600f2cf5d13d73ce14d05260b0011955c43c36031805431016050c422200e11d0c06810d2548104
  | 5, 9 => 0x19810154b61814f7cb0c3183601bc018310f5c03438121400c36c310f81e1812093cb62518f7840052000d850011f218
  | 5, 10 => 0xc10460000e05013cb3c10053c40831031841400410d204f1013cf21200e6151001962407c04411037d120f1947c03c0
  | 5, 11 => 0x1008a00c045718080f1942583c42c4212aee00178404b3d7183bcf6355c118668b0183c50431830c011861a397145200
  | 5, 12 => 0x2e00061010c184f0062183c63890556183833c624f0cf7860c0000bc1d407df10318451e00644f0050c051e180191444
  | 5, 13 => 0x1860311f
  | 6, 0 => 0xc11018030400014810010430400015404860410120413de0c10410430c92c41000061830c10440437800400c3006040
  | 6, 1 => 0x3de3c11950c30000cb00600f0407800001042c00430400032415431832410410443c10000c10520010030000c13c1001
  | 6, 2 => 0x3c31830010401002432c08030c00460600400030413d510200404f49e06004f0010462c1000003060015001104041041
  | 6, 3 => 0xc90c1
  | 7, 0 => 0x41041
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_74 roots_74 5 s ws hint
  | 1 => checkCutEntry dom_90 roots_90 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 3 => checkCutEntry dom_97 roots_97 5 s ws hint
  | 4 => checkCutEntry dom_101 roots_101 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_102 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_74 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_102 goalM u ys) : RunD dom_102 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_102 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 101 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 101 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 423 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 423 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288)) (range_split (range_split z5_312 z5_336) (range_split z5_360 (range_split z5_384 z5_408)))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
def RootG (s : Nat) := ((roots_102.map (· &&& dom_102)).sublists.all
  (rootCheck dom_102 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_102 roots_102 goal_102 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_102

theorem low_102 : Lower dom_102 roots_102 goal_102 8 := S_102.noCircuit

def dom_103 : Nat := 0x5555555555555555
def goal_103 : Nat := 0x5544514055445511
def roots_103 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_103 : Lower dom_103 roots_103 goal_103 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 34, 38)] (by decide +kernel) (by decide +kernel) low_102

def dom_111 : Nat := 0x5000000050
def goal_111 : Nat := 0x4000000010
def roots_111 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_111
def pairsG : List (Nat × Nat) := [(36, 38), (6, 38), (6, 4), (36, 4)]
def r1sG : List Nat := [0x24, 0x6, 0x6, 0x24]
def r2sG : List Nat := [0x26, 0x26, 0x4, 0x4]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x60606040404, 0x242424040404]
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x77f6a84d251b41ac03af65a4
  | 3, 0 => 0x77f6a84d4e826773251b41ac
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000000100000001008000000080000000050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 39 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_111.map (· &&& dom_111)).sublists.all
  (rootCheck dom_111 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_111 roots_111 goal_111 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 4 := S_111.noCircuit

def dom_112 : Nat := 0x50005000500050
def goal_112 : Nat := 0x40004000400010
def roots_112 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_112 : Lower dom_112 roots_112 goal_112 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50000000500000, 4, 20)] (by decide +kernel) (by decide +kernel) low_111

def dom_116 : Nat := 0x5050505050505050
def goal_116 : Nat := 0x5040504050405010
def roots_116 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_116 : Lower dom_116 roots_116 goal_116 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 6, 14)] (by decide +kernel) (by decide +kernel) low_112

def dom_119 : Nat := 0x505000005050
def goal_119 : Nat := 0x504000005010
def roots_119 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_119 : Lower dom_119 roots_119 goal_119 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500000005000, 6, 14)] (by decide +kernel) (by decide +kernel) low_111

def dom_132 : Nat := 0x55005500550055
def goal_132 : Nat := 0x44004000440011
def roots_132 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_132 : Lower dom_132 roots_132 goal_132 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 34, 38)] (by decide +kernel) (by decide +kernel) low_74

def dom_136 : Nat := 0x5500000055
def goal_136 : Nat := 0x4000000011
def roots_136 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_136 : Lower dom_136 roots_136 goal_136 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000000050, 34, 38)] (by decide +kernel) (by decide +kernel) low_111

def dom_141 : Nat := 0x550055
def goal_141 : Nat := 0x440011
def roots_141 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_141
def pairsG : List (Nat × Nat) := [(2, 18), (6, 22), (20, 22), (16, 18), (2, 0), (6, 4), (20, 4), (16, 0), (16, 22), (2, 22), (16, 4), (20, 18), (6, 18), (2, 4), (20, 0), (6, 0)]
def r1sG : List Nat := [0x2, 0x6, 0x14, 0x10, 0x2, 0x6, 0x14, 0x10, 0x10, 0x2, 0x10, 0x14, 0x6, 0x2, 0x14, 0x6]
def r2sG : List Nat := [0x12, 0x16, 0x16, 0x12, 0x0, 0x4, 0x4, 0x0, 0x16, 0x16, 0x4, 0x12, 0x12, 0x4, 0x0, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x60606000000, 0x101010000000]
def goalM : Nat := goal_141 &&& dom_141
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x245732df
  | 3, 0 => 0x9b9ad73f54d02622
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000110011088008800055
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4dccb2334dccb233
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1b0f1b0fe4f0e4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 23 (i % 16)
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
  | 2, 0 => 0xa220a8b3
  | 3, 0 => 0xa220a8b31ebf1bc1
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
  | 0 => checkCutEntry dom_73 roots_73 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_141 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_73 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_141 == dom_141) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_141 goalM u ys) : RunD dom_141 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_141 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_141.map (· &&& dom_141)).sublists.all
  (rootCheck dom_141 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_141 roots_141 goal_141 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_141

theorem low_141 : Lower dom_141 roots_141 goal_141 4 := S_141.noCircuit

def dom_144 : Nat := 0x55005500550055
def goal_144 : Nat := 0x44004000440011
def roots_144 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_144
def pairsG : List (Nat × Nat) := [(36, 38), (2, 18), (34, 50), (52, 54), (6, 22), (34, 38), (20, 22), (6, 38), (16, 18), (48, 50), (2, 0), (6, 4), (20, 4), (36, 4), (32, 0), (16, 0), (16, 22), (34, 54), (2, 50), (2, 38), (36, 54), (20, 54), (32, 38), (6, 54), (32, 50), (16, 50), (48, 54), (2, 22), (32, 4), (16, 4), (34, 18), (52, 38), (20, 18), (52, 50), (52, 22), (6, 18), (48, 18), (2, 4), (34, 0), (36, 0), (20, 0), (52, 4), (6, 0), (48, 0), (2, 54), (32, 54), (16, 54), (20, 38), (48, 22), (20, 50), (36, 50), (6, 50), (48, 38), (36, 22), (32, 18), (34, 22), (48, 4), (52, 18), (34, 4), (52, 0), (32, 22), (16, 38), (36, 18)]
def r1sG : List Nat := [0x24, 0x2, 0x22, 0x34, 0x6, 0x22, 0x14, 0x6, 0x10, 0x30, 0x2, 0x6, 0x14, 0x24, 0x20, 0x10, 0x10, 0x22, 0x2, 0x2, 0x24, 0x14, 0x20, 0x6, 0x20, 0x10, 0x30, 0x2, 0x20, 0x10, 0x22, 0x34, 0x14, 0x34, 0x34, 0x6, 0x30, 0x2, 0x22, 0x24, 0x14, 0x34, 0x6, 0x30, 0x2, 0x20, 0x10, 0x14, 0x30, 0x14, 0x24, 0x6, 0x30, 0x24, 0x20, 0x22, 0x30, 0x34, 0x22, 0x34, 0x20, 0x10, 0x24]
def r2sG : List Nat := [0x26, 0x12, 0x32, 0x36, 0x16, 0x26, 0x16, 0x26, 0x12, 0x32, 0x0, 0x4, 0x4, 0x4, 0x0, 0x0, 0x16, 0x36, 0x32, 0x26, 0x36, 0x36, 0x26, 0x36, 0x32, 0x32, 0x36, 0x16, 0x4, 0x4, 0x12, 0x26, 0x12, 0x32, 0x16, 0x12, 0x12, 0x4, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x36, 0x36, 0x36, 0x26, 0x16, 0x32, 0x32, 0x32, 0x26, 0x16, 0x12, 0x16, 0x4, 0x12, 0x4, 0x0, 0x16, 0x26, 0x12]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x60606000000, 0x101010000000]
def goalM : Nat := goal_144 &&& dom_144
def NN : Nat → Nat
  | 2 => 1
  | 3 => 13
  | 4 => 40
  | 5 => 41
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5a89b29d
  | 3, 0 => 0xf4817c6acc40233a96daa8087c36e25477ff401c3d94f3e73ae8258324e393d51e517cd81c0478961953e1c2167e4f0606c6aba5
  | 4, 0 => 0xef69f967ee836655edc4b989e826f00ce0daa2fbdbb0caa5d85b1b04d77487f2caea3931c69120c7bd9da288bb15522cb0c0f78aaed3910daba6c222a46e913ca387fe2a99a21a7f9938c21796f183ab941bf0ef8d8c1d278a21dada75f837577544d8c37511a44563e35ee93601ef66342b62a23297ad192e8d99252d51bd592bd60b2614c72cc3147849f10f4a22160e0e464a084b254b017bfb45001fd911
  | 5, 0 => 0xfc95c528f6568b11c04c7a35bd9da288b9d88637b92e67d4ac2b3b0ea3d5e3929e5a2b79908c04a88ce7c3ff8cc7052f84926c83813190c9804afdb77dbd7afa6d838e2068c24c74661374c765c491f5624e587661ee19ba610786a858da7b67541ff2e94de0b8d2399704583901d6e7359d7af42c7132f62a64218229a7630828c0cff61d94d39b165a03e50ee9ea8c0d6569740b24ce3b0b20aa730a7aafd803e5f12b
  | 6, 0 => 0xde134d3386e9c2f8359d7af4165a03e5
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2022
  | 3, 0 => 0x1930037880ce1648381b20d1205301d209c200355320dd308384a20e1304385b20dd5483
  | 4, 0 => 0x795488478e20548553c8454c2404715201459530940217083015448354818145492014799548485c30845513084408141485e708485840c4
  | 4, 1 => 0x1e6c8379548c4550201485e64c43091414858408479b30848555084794205479528847974084795304479b5484550200459540848553884
  | 4, 2 => 0x85520647881854655301402164c35542014815388485524847892054
  | 5, 0 => 0x79a550215e5543085795309054079540847985502140795388402154c250078c245479a54d315e550308501540c051e695306581e550315e54e30857de550315e5502075
  | 5, 1 => 0x795408055e715308501e549211e54c206502155021007902054798550315e54c248579530b254054c241401e6553120795309585540c215e40c205501e55421217954085
  | 5, 2 => 0x21795309579a54c255e5502c85015408052079540857de550214079c548401e548191540c2015
  | 6, 0 => 0x1e54c250079540c401e550211e5503085
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a0000140014000000002800200028002044004400440044880088000000011001000110010200020002000201100110011001122002200000000140014001400140002a8000002a8000150000001500000a000000aa0000100000015400000002a802a80000000000055
  | 1 => 0xaa00aa0022002354015400000002a8028802a800055005000550050aa00a000aa000154011001540112a8020002a802055001100550011aa002200aa000154000001540156a8000002a800051005100510051a200a200a2000144014400440046880288000000050005000500050
  | 2 => 0x2a802a802a800055005500440044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x944d070f0060609328900a1a004080245054387c0500c6c04881468488e0cb6090000808004004800201020020022400040204004004487b77eb97b771f349b6ea552d2aa0c412d745e1c1fd3f1c9aa761a742cef365bd4e430e0595e6427299068d0b39c996c122051a1223832d90056a949556cee900081428088c0c92
  | 1 => 0xffefd7afeee7e6db7fd4ab5b554988b7dbbf5cbdbb8f9a4eb3fcf9fa6b1bbd9d66f972f4c636692be6f7dffbabe7ff958de78fd350cdec7b77eb97b771f349f6efd72f6ee3e692ac6f7cfebab67f69589e58bd310c9a47b7fef9fb7f1fbd9f6efd72f6ee3e693eddfae5eddc7cd26dba954b4aa83104ca2e878f80b038d9
  | 2 => 0x3ffbf5ebfbb9f9b6dffd3efeddde6ebf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6163e00919f601f28043c00213e802a5858f802467d807cf2fff01fcfff03ff403de0050ffc055bcbffc07f3ffc0ffd858f802467d807c8d000fe03000fc0000000000000000012938376d0c131c1968847f058247e508d000fe03000fc001a001fc06001f80034003f80c003f002ff087febc00fea90d000fe03000fc00
  | 1 => 0x5a3dffc56ffdfd5a807bc00a1ff80ab797ff80fe7ff81fff7fff23fffff3bffe5ffe03f9ffe07ffcbffc07f3ffc0fff97ff80fe7ff81ffdfef7fff7fb7ff5ea5dee03e9f6e06bd7fbdfffdfedffd7a977b80fa7db81af3db1ffe4bcfbfcf96163e00919f601f2b443ff82d3ebf2a50087800427d0054b5b1f224bcfb38f9
  | 2 => 0x397ff80fe7ff81fff2fff01fcfff03ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2440000061020001840400061000001040c00041020000841000021030000840800021010000840000000040000000c0000002000000040000000
  | 1 => 0x2444c20249234809240220100234408004c10200124408004910100124400000e1020002840c000a10200028404000a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 34 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 34 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 34 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 34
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
  | 2 => 2
  | 3 => 17
  | 4 => 85
  | 5 => 55
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8ee13beb3d94f3e7
  | 3, 0 => 0xeabdab70e418d2e0da9bd298caea3931c6444d48bb110685894f8a947fd9e1297e9e055d6d50c09a52ea60c54a1c60523651c1452d51bd591c3681351790954c1244b895
  | 4, 0 => 0xbf81c0c0b4054db9b3cb5f18b2644916b158a7cab116b8bab07214b8ac2b3b0eaa26c36ba9bf175ea8f36175a898c04ba4b67bbea3d5e3929e7e1ef095137590948b5f638cc7052f86e9c2f88577aaa6813190c9804afdb77d22532a7bb069867897590d775f4d59770a7d9d7678ba477454e5cb71acaafe69c40819661374c762120d31612b7a1f5a9bddf559976d4f58da7b6758397481536a33ba495d9a704881184c481c563f417c43f2389ab94e359d7af43226eaff2cfd12a92bcb37842aa0e4de2a64218225be359921beefca21624c1c210d2b4c2045ac52184f4914167df75c0ee9ea8c0d134dfc0aac3c4c06ed2c7d026300be00401f790022ee0c
  | 4, 1 => 0xfd778312fc88406af7bf50e3f78124e5f6d8bdd1f5bad940f5222b96f4d4462eeaee6283e65fbd94e4b5ef38de134d33db6e22deda7eef80d27dd8cdd19745bbcbdf138cc9bdffe8c7caa07fc7ba023bc531af58
  | 5, 0 => 0xff2f4bbffd778312fd26226ef84d18a4f687d194f5222b96f1f287b4e8206d5ce7242968e1d84cacde134d33dbeba5f7d27dd8cdd19745bbcf0cd7f9c6fb3c59c6128805b6385b37b433e394ade303bbaa26c36ba56c3aed9f7c71e19f5e47599f2d00d69ac8fd7996d425588d01e1e88ac36e1586e9c2f885bd89af7dc08ff57bb0698677b4a1c062e79b905d3dccc25532392f4e3029dd4e11ff55497cb575397726113870716c347141ab2bcb3784263662341e1e5e19175ed009167df75c15bac0f01198c2390f5eb5e60bf184be0784a33b06938ce6055195bd
  | 6, 0 => 0xe8206d5c9f7c71e1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x2da
  | 3, 0 => 0x4d8a94eb61b275537089
  | 4, 0 => 0x61609595660902b0160959451422184548c5a090ab0d3304b5354da3c5e02952432ca5050c530128
  | 4, 1 => 0x1702128b39a18ad532e6482bcc5
  | 5, 0 => 0x2102c0b0148000c63014c12846018c6500c4040006010c84200502c6000c8030060
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_74 roots_74 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 5 s ws hint
  | 2 => checkCutEntry dom_132 roots_132 6 s ws hint
  | 3 => checkCutEntry dom_136 roots_136 5 s ws hint
  | 4 => checkCutEntry dom_141 roots_141 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_144 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_74 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_144 goalM u ys) : RunD dom_144 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_144 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_144.map (· &&& dom_144)).sublists.all
  (rootCheck dom_144 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_144 roots_144 goal_144 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_144

theorem low_144 : Lower dom_144 roots_144 goal_144 7 := S_144.noCircuit

def dom_157 : Nat := 0x555500005555
def goal_157 : Nat := 0x514000005511
def roots_157 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_157 : Lower dom_157 roots_157 goal_157 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050, 34, 38)] (by decide +kernel) (by decide +kernel) low_90

def dom_162 : Nat := 0x555500000000
def goal_162 : Nat := 0x514000000000
def roots_162 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_162
def pairsG : List (Nat × Nat) := [(32, 40), (42, 46), (36, 38), (34, 38), (36, 44), (42, 40), (34, 46), (32, 44), (36, 46), (32, 38), (42, 38), (36, 40), (42, 44), (34, 40), (32, 46), (34, 44)]
def r1sG : List Nat := [0x20, 0x2a, 0x24, 0x22, 0x24, 0x2a, 0x22, 0x20, 0x24, 0x20, 0x2a, 0x24, 0x2a, 0x22, 0x20, 0x22]
def r2sG : List Nat := [0x28, 0x2e, 0x26, 0x26, 0x2c, 0x28, 0x2e, 0x2c, 0x2e, 0x26, 0x26, 0x28, 0x2c, 0x28, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a282828]
def goalM : Nat := goal_162 &&& dom_162
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefc1682666820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000141400000000222200000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x14220914b46a4b95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9f3d7de474eb8b1
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_162 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_162 goalM u ys) : RunD dom_162 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_162 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_162.map (· &&& dom_162)).sublists.all
  (rootCheck dom_162 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_162 roots_162 goal_162 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_162

theorem low_162 : Lower dom_162 roots_162 goal_162 4 := S_162.noCircuit

def dom_163 : Nat := 0x555500005555
def goal_163 : Nat := 0x514000005511
def roots_163 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_163
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (42, 46), (36, 38), (34, 38), (36, 44), (6, 14), (6, 38), (42, 10), (2, 0), (6, 4), (36, 4), (32, 0), (42, 40), (2, 14), (34, 46), (32, 44), (2, 38), (36, 46), (6, 46), (32, 38), (32, 4), (42, 14), (6, 12), (34, 10), (32, 8), (42, 38), (6, 10), (36, 40), (2, 4), (42, 44), (36, 12), (2, 8), (34, 40), (34, 0), (36, 0), (6, 0), (42, 8), (2, 46), (32, 46), (34, 14), (36, 14), (32, 12), (6, 44), (2, 12), (34, 44), (2, 40), (32, 10), (6, 8), (36, 8), (42, 12), (34, 8), (34, 4), (42, 0), (2, 44), (32, 14), (6, 40), (36, 10), (34, 12), (42, 4)]
def r1sG : List Nat := [0x2, 0x20, 0x2a, 0x24, 0x22, 0x24, 0x6, 0x6, 0x2a, 0x2, 0x6, 0x24, 0x20, 0x2a, 0x2, 0x22, 0x20, 0x2, 0x24, 0x6, 0x20, 0x20, 0x2a, 0x6, 0x22, 0x20, 0x2a, 0x6, 0x24, 0x2, 0x2a, 0x24, 0x2, 0x22, 0x22, 0x24, 0x6, 0x2a, 0x2, 0x20, 0x22, 0x24, 0x20, 0x6, 0x2, 0x22, 0x2, 0x20, 0x6, 0x24, 0x2a, 0x22, 0x22, 0x2a, 0x2, 0x20, 0x6, 0x24, 0x22, 0x2a]
def r2sG : List Nat := [0xa, 0x28, 0x2e, 0x26, 0x26, 0x2c, 0xe, 0x26, 0xa, 0x0, 0x4, 0x4, 0x0, 0x28, 0xe, 0x2e, 0x2c, 0x26, 0x2e, 0x2e, 0x26, 0x4, 0xe, 0xc, 0xa, 0x8, 0x26, 0xa, 0x28, 0x4, 0x2c, 0xc, 0x8, 0x28, 0x0, 0x0, 0x0, 0x8, 0x2e, 0x2e, 0xe, 0xe, 0xc, 0x2c, 0xc, 0x2c, 0x28, 0xa, 0x8, 0x8, 0xc, 0x8, 0x4, 0x0, 0x2c, 0xe, 0x28, 0xa, 0xc, 0x4]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x60606000000, 0x202020000000]
def goalM : Nat := goal_163 &&& dom_163
def NN : Nat → Nat
  | 2 => 3
  | 3 => 16
  | 4 => 131
  | 5 => 270
  | 6 => 81
  | 7 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x754498152eab2c6613f58b01
  | 3, 0 => 0xe5c4d299ca1c3f9ec56282389480475488f9978462b10f505578d1d03fd938433c20f7733a55cd442e7cc5fb1ff8da311fa02bdf1db01aeb03f798e4004b9752
  | 4, 0 => 0x508187314f071ba14de285f34ce543644bf4f7ea4a27cbba48acede747be24c541cede21412107c94119f5813d3981143a2766d9388bac7e385e8e09382c1cb33502fa383407e75b33e79b4f2f72d7e92c8a203829a043642976b432295abbc9291f72112513b41d24aeabec22a6efb8210370681c5362c01c4a20011c051cfe1ac40b7d1a9dc4721a61e39118e02c8918d1b6fc16583d471545926814a43b4014480762113d635b10e4b5090fc1ce320f0cef630f02f4c20efdc79b0ea7d5080e72039b0e21b66b0dd681c40d597cb90ccdaefb0c79c9d90bf638300b873ff70ae0b90b09f0117307e2b5f106a7355404a7efba027c16780218f2bd00fa4791
  | 4, 1 => 0xee6eff0ee9b7d0c0e5c4d299e3915719da60b6a3d9dae260d7095bc3d63fd85fca7cde53c90e622fc7846189c65c000fc4e86e80c0358668bd6159c0bb692569b841a29eb21e9f61a93aeebaa2d7e1b89fff1d9c9ee56d819eddd4579afe930e9a472ff692b89fe591e5f85c8ffeca5e8e228af88db638788d58f2088d2f09e68cdc13508cd9a2d58ca118e988c7ac69873a20f086f47033864fc7698494d62b7f675a887c9a625c77945093754fa3d57239966170a982d96f5c47906e95cd8c6c3f5c656b8a1ca366c589be65efd2ff619c2eca60cefb04601aba605f6cf04b5e36b8675d7e436a5bf9c1745ac8df1c58dd469f55042d91540c0dcf5245df50
  | 4, 2 => 0xfd936facfa2c8e15f3e0521e
  | 5, 0 => 0x22118606210997ab208024f11eb48afc1e8f5f4d1e520f231dbdc4d91d02cb221cd4ef5b1c957a3b1c8d13891c87f0071c52a9351b7639dc1ae4b94f1a972a631a61e3911831f28b172210c4167c81f9155c8d3f13aebd82139c0a8a13969b9c135909be134b874013435c3812edf32d12353113106c70d6101996670efcfc090e73ea410d5fa3fc0d465fda0cab42bb0ace31d50a7247e1089a823b085c864208155aba07bcac680759433706c2d9e406b7efe2063879a905687d930479894f0474f9a8045145b104327c570429163b0422736b02d28e4a01ad4796019b9eb9018eda2f017e1d47015329f501137ccf00f79fd900967af5004c0d9300477dec
  | 5, 1 => 0x45dfc86745b356cf453352f0442cd61943ef02c343e3e0a143793301432bd5e042af9b6b4290413d41fd9dd841ea52f23f6bd6263f4bb7453ebdb3d33e4ca9bf3da705e53d9552593d6a05fa3cade7903c26d6353bea649e3bde61713b8df2d63aaa538839cf36fa386233a7385e8e09383b1e32369a6ff43610bece350af1363507c7a8345248ef32dca852326b1c23325e7eab321f8d8a31af75a2303f6dea2f0977bb2d77141a2d7001d22d6738642c8b53cc2b13c0242a53d9022a5251472a2bf945285ba758276e07b82729c1e7270002df267d732a266d9f282665eb8e25df24c22596d21925371367246e709f240c8adf23408bfc22a4deea22557b5a
  | 5, 2 => 0x72aaedd272032199718defee70abe3b2708b76c06f03c3116e6c47f26d2bfd6b6bb6ec9a6ae01f8b6a7d0aa86a5a76ce69f4f5126971d1a76939fb5b68fe81af68d8d677664f8eec662cfb126377059f6230aceb618d9c916154e06d611bccff60f1230a5ef65ad85ec93ff35ea1107d5cb04ad95b342c425ac8df1c5a5dc3745a57d50858dd469f5839898b57e0db3956a800d856541bb65622be2054af02ed540c0dcf53f6bc4b52850ea0523f9f735133951450b40e8250818731506046744ff08fb04f81ca474e1223b74d792aa94d472f5b4c833dcc4c26339d4ad2b23b4a8cc4b84a4463a34a21cfc948d25d7a484fcdc547ca4150471eeb6d46728372
  | 5, 3 => 0xc20ff5c5c03d7b5bc0268f20bb6841cbb8f83c6db89a5381b4ba7168b3552b22ade1a468ad2027a5a8203baea773c3faa4802c8ea3640df3a03d9b2a9f28fc189ece55e99b53a7a79ad972e79aa0da2d9830418b97732e70975a2d78972ed88b9486fdfe932e3e1791ea870891a7d3538e9a258a8e1baaec8cb70efb8bea2b028abedaa78a9e511d8883531d884084fc882aa4cb881591aa87f27190875acde486bc9cbe8506b9d38407014583fd290f822563698215700f81fe004a819a1e8d813ef7e180fa44b3806954377be3bd667a0c359379e482357931a8c07880f19977b469957794509375b70679751db8ba7412bb9774064b2273aeeefb737eb6c2
  | 5, 4 => 0xf3846101edd8af04e8362cc0e2df824ade5a1be5dab92400d7d55aa6d7095bc3d2200b3fcfc8bedfcc5d2063c93b3226c645ec60c5af99b6
  | 6, 0 => 0x9995e73093561ba68c5e60a986717dc4823c85848215700f79d063e87791fd5577418a4174064b226a5a76ce68a0df22666241e4662cfb1263fdd86e5fba8dea5e6b1b9b5b0438f7556f2fa6545671f45283076351728feb517273c4513395144aedceac4a21cfc9471eeb6d43c997ca4376be084278ca7138d94a1d3743dafd3677dc1a35dcf15e352869cb336b45cb31af75a22a7ff3962a3a51a929fd123628e5921028346dc22687beac265277da252315bf2251dd661eb48afc17a6f26c174e441a15e03c0d13560f301320c85e115911dc10629730102fba6a0f96984d0cf5415c0ce69c960a72a17e08a8b5860744683506b7efe203d0854202d28e4a
  | 6, 1 => 0xd7f5fcc9d5283b0ecf5b6e0ac9cdf2d7c5be0f43c5af99b6c1b764ccc18ebb72bb6841cbba375f73b691a707b4ba7168add82a4ba8a391d0a87b625aa2740e559f901025
  | 7, 0 => 0xc59b7b69add82a4b9eba379c5fba8dea528307631b93d66012a8842b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x558214e521367550973
  | 3, 0 => 0xaad4b85400d530c301558293bb29097494990974aab8b854aa74b854012da9a3013512039478d854c3290974ab08b854aa78b85401291a130098f0c301554a13
  | 4, 0 => 0x185aa60c802d315231005a6a5c3a0094f54a64018e52626802e4a2e4d005552782a00b92991740186bb54e8025292401005aaf29f200c35d313494d549b0aa02d536aa5004a90f4ba0094f54854
  | 4, 1 => 0x186bb44c8025293815004a725c2a00bb29ea9494f54970aa02fb14c39005a92c4ba0094f4b8540186bb9528021171c15001e2e382a00b50870940128b8f0a802d552e4d25394c5c2a809ae54a24
  | 4, 2 => 0x169aa918802d293c1d25314c5c2a80b9298974017653d2e8030d76299006172a47200948cf054016a10e0c802fd56299004a6a5c1a5294d4b8550129ea62e802d294039004d94a4920094a4f854
  | 4, 3 => 0x186bb54c802aae5215004a6a642a00b4a508e4017eab54c8026b958a5005a6a5c620094d4d014015549d0a8025382e152d556a5c2a80bed530e4c328f170aa02fca6269004a52802a0052487054
  | 4, 4 => 0xa478e0a8024a92615005ea4d54a00b52a0174016a8ca7c9298ab2e154061b55c7a00bf29a9a40129b970a802d54943d30d76a5c2aca6a98b855016aab52e802d3b2e39005aa32a1200b52a0294
  | 4, 5 => 0x186517249765425215404a865c2a5594d4b855015e5420a802db15239005572a42a0094d8b854016aac2528025212e15003952382a0094a5321401294900a8025294209004d94e4ba00b55e53d4
  | 4, 6 => 0x12da970a929f292e15402940382a00b529e174012a2390a802d4a8425005a94e94a006a5ca8540129f290a802d553c5d005a7c5c72009d298a94016a8ca7e802d4a5271004d94a502002e4c7054
  | 4, 7 => 0x12a43d528031ca6a6900556a5c2a00c35da9a4aad53170aa02d571e3900352e382a00c755aa649498e970aa024b52e1500636a987200c72931d4016a8c21c8030d74c75005a9f2a12006ea47054
  | 4, 8 => 0x21291c15005a6aa43a5a94a50975
  | 5, 0 => 0x1694972639405eb55daa9501698a94c3940576aa51055016a5352e01405a9b29aa95016aad26aa54000b5258a940186d352e51404a6aa53855012a4315215405fb528b9350169aa95039404d6aa4705501865352e154000b45c98e4
  | 5, 1 => 0x16a8ca6a994000b529f294016a5172c4d406194d53175016a8ca625d4061b4a4f0e50186d4a523d405a94c51175016a5424c5d405a9498f175015e5292615405a6a5c7065000253952150000bf2931e4015e539521570ca6aa4b856
  | 5, 2 => 0x25392e150061bb29a975016a8ca84d5405a9b29a9750169a971c2d405a950948e50176d4a845d405a5278709501665352e15405a94d549850176d4a3c5d405aaac54a65016a74a6aa540606aa47055016a5485249405294d54855
  | 5, 3 => 0x16aaca52794000b529f17401294972615405a6aa470550129ca92e154000b5558a940129aa91615404a6aa54055016abca8ad5405a94c549650186bd26aa5404a524c705500025172615005db5299975016aac86aa5404a72a47055
  | 5, 4 => 0x1295a92615405aaf297a6501698a92e39405aa32a3b55016a51e2e39406194a4f0550169aa91c09405a94c549a5016a74a6a5d405aaed530e5016a53e525d405aaf2931d5017ed4a625d4000b4c4b8e4016a5292415405f94d53225
  | 5, 5 => 0x17daa91c15405aaf55aa6501865294c794063b4d548e50169a971c15404a6aa52055016a8ca6a5d405a94c4b9650186d575ea5400094e14854016aab55215405aaea51135016ab4a6aa5405a6aa530e5016a5293c01405794c54855
  | 5, 6 => 0x186d4a685d405a9498e975016a84a6aa5405a9b2949e50002d496a5d0062b529a975012a4352e15405a527870b500e5aa91c15405aaad54a65016a5292619400094a50054016a94a524d405db4d548e5016a94a5aa5405aa4d54a25
  | 5, 7 => 0x1365292615405494d548550002d556aa5005a952148f501365395215405aaf55aa9501298a92e15405aaf2949150135aa94415404a524c2845016a5315225405e94d54a650176d4a6a59400094c4b8540169aa62e39405aaf1da8e5
  | 5, 8 => 0x16a5466aa5405a9521ca950002d4a2e49005aaad53175016a53552694061b5298975016abb55201405a94f5a97500025375215005db4d4b8e50002d352e39005aaed4b8e50186bb55215405aaf29a9a50129aa94c15404c94d54855
  | 5, 9 => 0x15e5476a154000b555a974016a8ca84a5405aa32949e500031ca6a990000b929a9740129a970a094061aed54a650002d519509004a6aa52855016aac76aa5405a94a4b925015e5355215405aa321aa9500030d76a99005aaec54a25
  | 5, 10 => 0x1365315215405d94d4b85500025352e15004a84d4b8550169aa91c35405fb52931e50169aa91c0140619515aa95016a535345d65355298b856017ad4a524d404a528898550129ca94415405aa5298a950129aa62e15405a94d14a85
  | 5, 11 => 0x16a5354c19405a951da8950186d57524d4000b50948e40165aa91c15405aaea4f0e5016a5395299405aaf2948f5016a5292609405aaf293135bb29aa92e15804a6aa4b855016a531522d405a95091175016a53152a14000b55e50f4
  | 5, 12 => 0x17ed315239404a5298f055016a5355229405db52949350129a971c156d4a72a4b8560186d526aa5405aaf29ca95018ed4a524d400072a47054016a5392e15405594d548550002d4a7aa5004a6aad4855016a6b55239404a8ed4b855
  | 5, 13 => 0x17e54862a5405aaf29aa85016a1292e39405a94d53975016949e2e39405a952189750186d35522d405a9f29aa950186d292639405a9509e975016a5262e4d4000b478b8e40002d4a2e3d005aa529aa95016a5355221404a62a51055
  | 5, 14 => 0xb5298a92e15805a94e55a950186d345239405a94c4b8550129cac5215404d94d548250129a9728154060b4d4b8e50186d5762a5405a8ad548e5016aa4a62a5405a94e5497500d548e1615405aaf28b93500025425215005a94f54975
  | 5, 15 => 0x15daa91c15405a94c55a950129a970a054061b55daa95016a6ca524d4000c329ca94016abca6a9940355238282501295a93c154061c15daa95017ed3552394061b129aa95016a5352e2d404d94d4b855012949e1c15404a6aa94855
  | 5, 16 => 0x186bca6a99404a6a68b855016aaca6aa5405a8ed47095012a4292615405a94d52975017e5352e1540006a5c705401865315299405a94e54a250002fca6a99005a94d4b825012949e0a116d4a6aa4b856
  | 6, 0 => 0x16a5293c5d4061b5294935016a5293c394000b528f174c16abca6aa5805fb5298a95b529aa94c898000b4c548e4bf6a5486aa5b0dab329aa96016a5352e51400094a49854c16a5355299800094e54854b529aa94415805a9b29aa95
  | 6, 1 => 0x2d3552392d5194d54976016abb552396d4a6aa51176016a8ca6a5d705a94d54976c36a53552a18061b529a295b52a3b55289804a90d54855c16a53552398060b529a975b529cb55215805a9515aa950169aa91c15405a95094975
  | 6, 2 => 0xc36abca6aa5ad5994d54856016a529447970da94d54a6600025355215005a95214935018704a6aa5405794d54855017ed4a6a5d4000b4d4b8e40129aa94c15405a8ed548e5016a5355259404a6aa428250186d4a62a5405fb529aa95
  | 6, 3 => 0x186d4a5279405a94c54a6500025293c15005ab329a975016a5355219405aa529aa950002d4a72a530da94d54976016abb55289404a6aad48550129aa92e15705a94d54a260129aa91c15400094d4b854016a52926154061b529aa95
  | 6, 4 => 0x16a54852796d4a6aad48560129cb55215405db529aa95b529aa92e15ad4a6aa47056018ed4a6aa54061b55daa95016a5355299405a94c54975016abca6a99405a94d54855017ad4a6aa5404a6aa51055b529aa94c15806094d54855
  | 6, 5 => 0x5aaf29a975
  | 7, 0 => 0x2d4a6aa52d4a6aa42a80b5298a94c36a53552a0253552152d4a6aa512e0b529aa95
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000080801540000015402a8000002800550000004400aa00000000015000000150022000000220011000055550022000000aa00440000004400000002aaa8000000055000000000088aa00000001111000000000888800000000055
  | 1 => 0x8080000088810100000101020200000000015150000111122aa0000222244440001555488880002a8891110000151522220000222244440000000088000002a801100000011000a0a00000a0a14140000000028200000282040400005555
  | 2 => 0xa0800000a0814100000140028200000000050000000550088880000aaab111000015512222000022224444000044008888000080811110000000022200000222044000000555588000000888910000001100202000002aaac04000004444
  | 3 => 0xa2a20000a0a14544000044468a880000000515000001100a0a20000a0a341440000004682800002aaad05000005550a0a00000a8a941400001454682800002828505000005000a0a00000202141400000400282800000000504000005555
  | 4 => 0xaa2200002223544400000002a8000002aaad50000005544aa000000aa23540000015402a8000002200550000000000a8a80000a8a9515000015002a2a00000000544400005544a2a20000aaab4544000145468a880002888d15100005100
  | 5 => 0xaaaa00008889555400011002aaa80000888d55500001100aaaa00000089555400000002aa800002aa8555000000000aa880000aa89551000015502aa200002a80554400004444aa8800008801551000000002a8880002a88d51100005500
  | 6 => 0xaaaa0000aa89555400015446aaa80002a80555500005050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc7c71676542e3157dbffdfbbbfdefb79baf9e9bbd9cfa7dbffdfbbbfdefb69aa78e9335983a75b7b5fb98ecef95597957298ac6d13c3ded9babf5eeb3c3ded9babf5eeb28286889235182a1415851288a46c10000000000000001415851288a46c11415851288a46c10000000000000001415851288a46c1
  | 1 => 0x1010810088804c01010810088804c0000000000000000ebea7aed775b93e69aa78e9335983a3c3ded9babf5eeb28286889235182a2c2d6c9b2375a2b28286889235182a28286889235182a000000000000000000000000000000cfcf5e76773f317cbca5a64771b116c7c71676542e315d7d79776dcae7d5
  | 2 => 0x1010810088804c0000000000000000000000000000000000000000000000d7d79776dcae7d5d7d79776dcae7d5d7d79776dcae7d5c3c21264540a114d3d29364dc8a5d4c3c21264540a11492508304cc825c496558716cca67c596558716cca67c58240020444021041415851288a46c11415851288a46c1
  | 3 => 0x3838e989abd1cea28286889235182a28286889235182a2020208900408283838e989abd1cea28286889235182a3435a59b88e4ee93030a18988c0ce83435a59b88e4ee93030a18988c0ce83030a18988c0ce82020208900408282020208900408282020208900408282020208900408281415851288a46c1
  | 4 => 0xaa686a8d675392eaa686a8d675392e96558716cca67c596558716cca67c5824002044402104824002044402104824002044402104824002044402104f7f7b7ffdceeffde3e232ed544a93ce3e232ed544a93cd7d79776dcae7d53c3ded9babf5eeb3838e989abd1cea28286889235182a28286889235182a
  | 5 => 0xfffffffffffffffebea7aed775b93eebea7aed775b93eebea7aed775b93efffffffffffffffebea7aed775b93eb270a38dccc2deca260228d444292cd7d79776dcae7d5d3d29364dc8a5d4c3c21264540a114d7d79776dcae7d5c3c21264540a114c3c21264540a114aa686a8d675392eaa686a8d675392e
  | 6 => 0xfffffffffffffffebea7aed775b93eebea7aed775b93efbfafbedffdbdfe
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x200800009000101830001c24321e98810000024320c98000000004120098000000004120098810000024320c98000000004120098ebf973dabe05f41830001c20201e00830001c20201e00ebf973dabe05f4168f97218bc04141ab0831c29605f41280830009404141c3f143da2a01e00830001c20201e00
  | 1 => 0x28083c00d5ec1dd08003c0045ec0dc00000c0041e809cd7f7c3ff2a13e22d7f7c3ff6b33ebafffff3ffbe17f63fffff3ffbe17f63f7ffc3ffba13f23d7f7c3ff2a13e221406802500120227cfff23dbc1616354f7c23d281202232bc03f1b00330310040021000200230bc0231b002103ebf973dabe05f41
  | 2 => 0x4c43fc0c4dfc0fc4c43fc0c4dfc0fc04028c0441f80bc6cfbfe1cbcdc165ebf97fdaffedfdd68f97e18fdec1dd28083c00d5ec1dd28083c00d5ec1dd08003c0045ec0dc00000c0041e809c28083c00d5ec1ddebf97fdabecdf4528083c0094cc14528083c0094cc145ebf97fdaffedfdd28083c00d5ec1dd
  | 3 => 0xdd47fc2f4ffecfed7f7cfff6bfbebe14068c2541fa0be54f7ce3d69fa0becf43fdce4ffdefc87028dc643f9ebceffbffdefffdffdedfbfe1efffcdfded4bfc0edffcdfdcff3ffde6ffdefccd43fc0e4ffccfc4c43fc0c4dfc0fcc543cc0e4bf8cbc4443cc0c49f80bc04028c0441f80bceffbffdefffdffd
  | 4 => 0xd7f7cfff2adbe2614068c2500da026ffffffffbedff677cfffe3dbcde167ffffffffbedff677cfffe3dbcde1673c0ebc2594de16714068c2500da026ed4bfc0edffcdfd6c4bfc0cddfc1fd04028c0441f80bc6cfbfe1cfdfc1fdfffffffffffffffdff7ffff6fffefedff7ffff6fffefe5cf7fe3d6dfe0fe
  | 5 => 0x3c0ebc25d5fe1ff3c0ebc25d5fe1ffd7f7cfff6bfbebe54f7ce3d69fa0be14068c2541fa0be14068c2541fa0befdfffe3ffffedff14068c2541fa0be7cfffe3dfdfe1ff7cfffe3dfdfe1ff7cfffe3dfdfe1ff3c0ebc25d5fe1ff3c0ebc25d5fe1ff14068c2541fa0beffffffffbedff677cfffe3dbcde167
  | 6 => 0x7cfffe3dfdfe1fffffffffffffffff7cfffe3dfdfe1ffdd47fc2f4ffecfe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840c00061020001840400051020001440400041030001040400021030000840800021010000001400000040000000c0000002000000040000000
  | 1 => 0x124410004910200124404004810300120404000e10400034410000c10400028410000a10300028408000a101000244040008104000204040006104
  | 2 => 0x1201081038062040e01081038022040d030810284c2040a01881028062010a008810280220109020804180220102010810008d10400134410004c104
  | 3 => 0x34006204d0010812440c20490034811440e2045002481134082014c0248052405202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 100 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 100 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 100 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 100 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 100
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
  | 3 => 7
  | 4 => 168
  | 5 => 443
  | 6 => 90
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe31937c9d5e0fa49c727b5a69a472ff68259c0fe1a2849d10c91559d
  | 4, 0 => 0x37026fce3691f442367bef1e3677dc1a354f7aa0352525b4349cfb1a34486cab334f6b003313674b31361d3130e9523030c95b6b306f7f5e2fc6bd0b2f3e87802e81996f2b8c60d92ad988d92a135f56287ce28627d67d6c2575ab0d24b625b423570cd023408bfc232edb9a219300c3210997ab20ea85241ffc39ce1f6feb811f1f678c1e520f231e4abad61c52a9351b53a6021780d97c16180f8214645415139c2cb41320c85e11325cd60f96984d0f75d73c0e1707140e13f4620d5fa3fc0bd7e10d0b06ece8092d501908a8b586085d43b306b7efe2069127fb067e562204ee4aab03e5d2b60364c038032eb9d9019b9eb90183576700477dec001aef8c
  | 4, 1 => 0x8282ce8682717819822563697ede6bd87c45c41f7b31a2fd79d063e87996ca28795887d778f7253a78e4bace7886130476022f7b7412bb9772de38b4727aba1c7215b97170f7503d70ca3fd470abe3b26f0906626e7576326d59ce3d6c08d364699956ff68fe81af662cfb125d65652b5d4d5c8e59baaa0959aa9f0858253bde57ca35c856f2056a56a800d856541bb65631abcf52ce8c9252830763526a4ae94f7018574f5262fa4f3068db4e1223b74d59e33a4a8cc4b84a21cfc94958455348f96e4f4600ab59453352f043e1a8b5437933014287b8204083bd4e3f4bb7453ddcd5993c26d6353c111f9a3bfc2a6c3a68300839e6002a393cb159393702fe
  | 4, 2 => 0xfb590113fa6d1365ec9d8a3dec0f9940ebfedaf4dea290a9d5e0fa49d2347a5ed162d429cc5d2063c8fe9089c6cd8c24c6544e56c59b7b69c21f8fa7c18999f8b89a5381b4e75227b4bf40c6b4ae54ddab4490b9a83b31fca62bdb51a387f3649ebe255a9e5374cb98f6fd3e9830e1bd930e5d729100acfd8e7893598dcd11108da1ec608cb70efb8c5e60a9899619cd85a010d2857aef7a83fd290f82b2fa11
  | 5, 0 => 0x1409ab9213f22aa713ef766913560f30132cfacf1320c85e130efb1b12a8842b122e878b122a046111d6996011d1560f1160ddc9106ad2eb106297301014a7fc0ffca7fd0f96984d0f45b10a0f06770b0ddf2e570ddaf1d30da2c7ad0d314cb90c0f71440bf38c6a0bd7cb6f0bc4109f0b84f8ed0b48b5910b00e0ff0ac83a630a96aa100a72a17e09434baa08b7540d08a8b5860862404c07cc462d07a9b253079821e707973fc00748fa3c068f35f60576f442055b159c0551b9a005330d970523dc550487fedc0468111204486b4804337a5103b1bcf703a94c1d034166340261ba3a0201d80301b2999000ea899700d0ff7e00ba60660050365e001aef8c
  | 5, 1 => 0x293c7802287ce286284070ef28346dc227b2434b27611f22270cce1426fc729426f928c0269ecc2b2664a50526595b0a265277da25f7efa3256e848423ef1c1d23a26b0923270c4b22c1ed8322b38d30225735e8223dc72921892206217d0bd62179603b213e38e0212d2ddc20fa186e20e7b6fa20db406820cb3260203ea59a20309a7b1f950f771f8121be1f50a6731eb944bb1e8ed5cc1d8c29821d3761a61ce853fd1cc58baf1c26fae81bb4f8101b9786a41b93d6601b53a602197ff281196a29251957c30b1927aa4a18fd7e5918dd014618cdd00417a6f26c174e441a16de9d841616e8551605231015fa713615e03c0d15cb8950158d46ff1409c340
  | 5, 2 => 0x42f3b4fd42bb504a42a136504295e5344278ca71426956d442609a7940c42437409f7b99408b6d1a3e9aa7763e4cf6b93df9cffd3d0a0e613ce66bb13ce666dd3caccd1d3c9b192c3c972be73c8d78493c80d9b33b3454bd3a8287c63a6830083a0e98b439e6002a39aa92ff398a6f55395e606639428cef393cb15938f37f4638d94a1d38a51a1237a3b23e3743dafd3677dc1a3622f364358b1dca354f7aa0352ff162352869cb3400085133c1e6a733693855335deabe333f032632e732bf32b291a43240d6db323193af31e6a98a31243dc130fcb56730a40715307aa0ad2dd895632c79e84a2c32fd6d2abc3f7029fd123629eccf3c29eb5eaa29ea59a0
  | 5, 3 => 0x5ea1fc755e195b715d4d5c8e5cdf85c95cab9ec55ca3a10f5b88c9fd5b30bb015ad57c945a5c3afc597068bd5898a39258674850564d98e855b933a155b5be4855765c0555588e8954f8577f5499a300542500a852f402aa52a59b3d52830763528120305278241d517273c451192f3c4ff2419b4fcd11f04f74639e4e76476c4e2a34a04df1d4d34dca73ef4db54d804cdc8bc34cbbe1094b9732b94b5096654b05389d4af808c64aedceac4ab278c94a7c5b094a34d50f49f0014249b06036492eb52148f96e4f47f455ee47ba879d47132c044615bdcd46049bbf46013a5545eaca8a45909d39453b665e447b482f444dfac443c997ca4376be0843685fa4
  | 5, 4 => 0x7f5b070b7ede6bd87e753d7d7d8ef9897d600bb67d52174e7cdf3f4f7be018377bc1298c7bb056767b4f022f7a7149a279d063e879b335d47996ca28795887d778604f7677418a41756f1688755ec6d975171c43749eaccc748e1da8737a4fe27343fe4d72c78a157177e295705d0d966fd505456fd0612e6d631a526d2f14ff6cd41b956c38e40d6bc57a476bc14bfc6b88128d6b87d6ac6ad4c33369c626f668dee1a5684ad08e68159d3967a50e80675e9fd16717c92b670560f96703340f669df659667c32e4666241e4660e56b365e1cae865acacf56471cfca63fdd86e627057e261ec569e61d03a9161be68a6603ffe4b60070cfb5fce92745fba8dea
  | 5, 5 => 0xa8a391d0a87b625aa6f7da34a62bdb51a5ffa6c5a5cd67eea5792bfca401c636a387f364a2fe744fa284c9219fa5886e9f9010259eba379c9d2cb4689d0543429c54ec089c273a8f9ac6ba519aad77a59a5b77aa9a25421a99b7403199b01c599995e7309910ce739868acbb97885537973215a296b5db4395717ad9956493339456ace6935719a093561ba6920b684f9154b94f909948f1903c7f84901677dd8e8e8d668d1ee34c8c83a2078c5e60a98b60c5788b4dcd0a8a9e761489b81e45893c121287e0b14e87814e1c86d652f586717dc48649ba1b84c927f2837ef8f482af69ab823c858481c24e0381821e4780bb3bb3806ff47d8065804a7ff3a0fa
  | 5, 6 => 0xfe2ca5b1fdf5180cf8657d95f6c8adcfed698920ecac28c4ec9d8a3dea32e74fe23a32c7e18dea38e1812efadf68ac2adc8a5328d97ab5ead7f5fcc9d6eab764d6d78d3cd636cb53d2e7067acd390252cd0074e8cba18812cb7fbc56cabfb548c9cdf2d7c64b9057c5e30748c5be0f43c59b7b69c517daf8c222623cc18ebb72c142a8a6c082459fc050c44fc04cd70abfb5e6fbbf2862d5bea6d4a0bd6822a5bc17decababb0408bab00028ba56d2f1ba375f73b691a707b499cf45b3e3fe8eb0f1a1e0b0acc155afb38d32ae71ea93add82a4bad9afbccacee5bf2ac5b00f5a9946324a93b676aa8e651b0
  | 6, 0 => 0x80ed1335801945c57ede6bd87c5cfffc7bcfc8137bc1298c79a7a9fc7399c86b72c78a156fa7de6963cb731e61d03a915cabea255badcdf35b4e2d735388206b52f402aa528120304f74639e4e4262ef4c83dd714c28e8314ac3f2dc4a0ce9734878f07447f73ccc4615bdcd4600243f449596ad3ed72c813d87ba323d14d20a3ce666dd393cb15935f468ae354f7aa0343537383240d6db2fa399162f7310e12713db632664a5052295d4aa2140de061ffa3fdb1f8089df1d96e41e1b93d6601a4464111885329b1616e855148892e012a8842b1045286e0f99e0660ea01d3a0dd318270cc8905f0c86a6cc0c294279087d073907df38b30523dc5503b1bcf7
  | 6, 1 => 0xf6c8adcff1453cbff007c948ed13152beac4a684e97fda4bd97ab5ead636cb53c59b7b69c13d6555aedd4353acc796acac5b00f5a16ae0b5a0a8d5509f17734d9eba379c9c54ec0899fd6f79983e3e0396badf0f9456ace6935719a08e7d31348a26dbc98912e53c
  | 7, 0 => 0x61d03a91
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x269a69b09b0
  | 4, 0 => 0xa32997de698ac28994ca61403a8788d4d5541a40551850a673202618516456372ac880c658256e17401494a915c45906
  | 4, 1 => 0x9561af082d0151508d0023419a430e3541b214bb1534220709600818568d0311463959c5183d949810e6388946e02cc3
  | 4, 2 => 0xc83a4233199c56b055044c827b25003663469969b1006185a15b54966924
  | 5, 0 => 0x54a14d2060a12c01801c64c118d0460c654d1895860c26c30c851450314174d1a604a7030453c638650a9810c914d346
  | 5, 1 => 0x50315615c1420850d61865485050800812075165000e41d518018504150e35419d15218315605d2060060c3514741511
  | 5, 2 => 0xc304f14935415454300199406818d7871412023542950547400195d41410032ce3410051810cd5002874470d1755456
  | 5, 3 => 0x21334114d34300e01459675420014024115a18d75d29550551409108201d20d01d3cb04934614a9142801a418200d014
  | 5, 4 => 0x810cb1400c341e20d0800541431c531491115f0114c850d14d0830855850cd54358151518558a50151454880229d162
  | 5, 5 => 0xd64cd15104119670652059104158514015475600c0061940d34540263c22c021401d50a50320518100000014509d014
  | 5, 6 => 0x10010d334d18b04598f5c02941851c200305428914405b0010e818650e20015401818554020d45a14f2c6040
  | 6, 0 => 0x10430411830450c17450010465030410940c55090012c10810014c10835030890450830c90db043040081043046046
  | 6, 1 => 0xc305d0020c610b0450940830410db043083741
  | 7, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 4 s ws hint
  | 1 => checkCutEntry dom_90 roots_90 6 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 5 s ws hint
  | 3 => checkCutEntry dom_136 roots_136 5 s ws hint
  | 4 => checkCutEntry dom_157 roots_157 7 s ws hint
  | 5 => checkCutEntry dom_162 roots_162 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_163 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_163 == dom_163) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_163 goalM u ys) : RunD dom_163 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_163 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 131 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 131 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_264 : ∀ i, 264 ≤ i → i < 270 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 270 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split z5_216 (range_split z5_240 z5_264))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 7 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 0 = true)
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
def RootG (s : Nat) := ((roots_163.map (· &&& dom_163)).sublists.all
  (rootCheck dom_163 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_163 roots_163 goal_163 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_163

theorem low_163 : Lower dom_163 roots_163 goal_163 8 := S_163.noCircuit

def dom_169 : Nat := 0x55555555
def goal_169 : Nat := 0x55445511
def roots_169 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_169 : Lower dom_169 roots_169 goal_169 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_141

def dom_172 : Nat := 0x5555555500000000
def goal_172 : Nat := 0x5544514000000000
def roots_172 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_172 : Lower dom_172 roots_172 goal_172 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_101

def dom_173 : Nat := 0x5555555555555555
def goal_173 : Nat := 0x5544514055445511
def roots_173 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_173
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (52, 60), (42, 46), (36, 38), (2, 18), (34, 50), (52, 54), (20, 28), (6, 22), (34, 38), (20, 22), (36, 44), (6, 14), (16, 24), (48, 56), (6, 38), (16, 18), (48, 50), (42, 58), (42, 10), (2, 0), (6, 4), (20, 4), (36, 4), (32, 0), (16, 0), (42, 40), (36, 60), (6, 30), (16, 22), (34, 54), (2, 50), (2, 14), (34, 46), (32, 44), (20, 60), (16, 26), (48, 58), (2, 38), (36, 54), (36, 46), (20, 54), (52, 62), (6, 46), (16, 56), (48, 60), (32, 38), (32, 56), (6, 54), (20, 30), (32, 50), (16, 28), (16, 50), (48, 54), (2, 22), (42, 62), (2, 26), (34, 58), (32, 4), (42, 14), (16, 4), (6, 12), (34, 18), (34, 10), (32, 8), (20, 24), (42, 50), (52, 56), (16, 8), (48, 40), (52, 38), (42, 38), (20, 18), (42, 56), (52, 50), (52, 28), (6, 10), (52, 44), (48, 24), (52, 22), (36, 40), (6, 18), (20, 12), (48, 18), (2, 4), (42, 44), (42, 26), (36, 12), (2, 8), (34, 40), (34, 0), (36, 0), (20, 0), (52, 4), (6, 0), (48, 0), (42, 8), (2, 46), (32, 58), (16, 58), (48, 62), (2, 54), (16, 30), (6, 62), (2, 30), (36, 62), (20, 62), (16, 60), (32, 60), (34, 62), (2, 58), (32, 46), (32, 54), (16, 54), (34, 14), (42, 54), (20, 56), (16, 40), (20, 38), (48, 26), (48, 44), (36, 56), (48, 22), (36, 14), (42, 60), (32, 12), (20, 50)]
def r1sG : List Nat := [0x2, 0x20, 0x34, 0x2a, 0x24, 0x2, 0x22, 0x34, 0x14, 0x6, 0x22, 0x14, 0x24, 0x6, 0x10, 0x30, 0x6, 0x10, 0x30, 0x2a, 0x2a, 0x2, 0x6, 0x14, 0x24, 0x20, 0x10, 0x2a, 0x24, 0x6, 0x10, 0x22, 0x2, 0x2, 0x22, 0x20, 0x14, 0x10, 0x30, 0x2, 0x24, 0x24, 0x14, 0x34, 0x6, 0x10, 0x30, 0x20, 0x20, 0x6, 0x14, 0x20, 0x10, 0x10, 0x30, 0x2, 0x2a, 0x2, 0x22, 0x20, 0x2a, 0x10, 0x6, 0x22, 0x22, 0x20, 0x14, 0x2a, 0x34, 0x10, 0x30, 0x34, 0x2a, 0x14, 0x2a, 0x34, 0x34, 0x6, 0x34, 0x30, 0x34, 0x24, 0x6, 0x14, 0x30, 0x2, 0x2a, 0x2a, 0x24, 0x2, 0x22, 0x22, 0x24, 0x14, 0x34, 0x6, 0x30, 0x2a, 0x2, 0x20, 0x10, 0x30, 0x2, 0x10, 0x6, 0x2, 0x24, 0x14, 0x10, 0x20, 0x22, 0x2, 0x20, 0x20, 0x10, 0x22, 0x2a, 0x14, 0x10, 0x14, 0x30, 0x30, 0x24, 0x30, 0x24, 0x2a, 0x20, 0x14]
def r2sG : List Nat := [0xa, 0x28, 0x3c, 0x2e, 0x26, 0x12, 0x32, 0x36, 0x1c, 0x16, 0x26, 0x16, 0x2c, 0xe, 0x18, 0x38, 0x26, 0x12, 0x32, 0x3a, 0xa, 0x0, 0x4, 0x4, 0x4, 0x0, 0x0, 0x28, 0x3c, 0x1e, 0x16, 0x36, 0x32, 0xe, 0x2e, 0x2c, 0x3c, 0x1a, 0x3a, 0x26, 0x36, 0x2e, 0x36, 0x3e, 0x2e, 0x38, 0x3c, 0x26, 0x38, 0x36, 0x1e, 0x32, 0x1c, 0x32, 0x36, 0x16, 0x3e, 0x1a, 0x3a, 0x4, 0xe, 0x4, 0xc, 0x12, 0xa, 0x8, 0x18, 0x32, 0x38, 0x8, 0x28, 0x26, 0x26, 0x12, 0x38, 0x32, 0x1c, 0xa, 0x2c, 0x18, 0x16, 0x28, 0x12, 0xc, 0x12, 0x4, 0x2c, 0x1a, 0xc, 0x8, 0x28, 0x0, 0x0, 0x0, 0x4, 0x0, 0x0, 0x8, 0x2e, 0x3a, 0x3a, 0x3e, 0x36, 0x1e, 0x3e, 0x1e, 0x3e, 0x3e, 0x3c, 0x3c, 0x3e, 0x3a, 0x2e, 0x36, 0x36, 0xe, 0x36, 0x38, 0x28, 0x26, 0x1a, 0x2c, 0x38, 0x16, 0xe, 0x3c, 0xc, 0x32]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x60606000000, 0x101010000000]
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
  | 4 => 12
  | 5 => 68
  | 6 => 127
  | 7 => 61
  | 8 => 9
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe53edd59d94a003db9dbe19b9a17736c797bd8176b2c625e6695b0e0543e873a4ec41b1f3d54092f195575a40835114b
  | 5, 0 => 0xf4a7c461f34cbec2eda1641de942de54e4954666e2fb2ad4d6331136d150430ac802fc0cc575031cc16115b1b7bbf6fab7b2bf02af26a0eba9e2bbeca3bfb070a361fb8aa2f721eea2efb56da140d7319996cab27bfc6ae47b13fd096ee89a4f6d567c466cdd4b31696388836653dc1a6409cf9a6394ad1b616a5ca15cbdcc0957939e4d559b75f254eaafe751e84f6d4d7780f947fcba34439e63a040bbcf4a3511362d34d2178e33d373a03392a0fb3323395228bb643d279fd72426cd2cc022d51f2b207de9831d443eca1afe31b91ade00e4191620401869d04f1558ef18149b6bcf1395a64313910e740cf65f2a0c9a5fab0bb0ef1d04a8a03300f89c50
  | 5, 1 => 0xfd71a187fbe063c1fb1d58a8f600da6b
  | 6, 0 => 0x88fb9ec3884e34f28733be1f858596f4846114ee83b43a8f8161ac2a815874327cc5fda8716ae3dd700801916c170fe26bb3bef869a44c46661062df620f5624614413c85e2b8efb5c5f539e5c0b3a4a5bbf01fc581566475435275e53c5d61a50790f264bf9ce0a4aed78b647febe8c4757582d468fb42f446cb8544450af1540b1127c401d28273fd2bdf13e04f8863c84a705398f139f39710a173948c5ed3730f71a332895423304c694327bbae32d6c200a2cc2cad32a3daaa129e4ff8028d105852045ccf71cae11f01c13096e18172fd70f9fb8430d4f1ba50d397a5d0d38eaeb0d1b819a0c8c108c07b4689106748bf1064abe9e064369ff04206e24
  | 6, 1 => 0xfdd6f5e2fd962119f96a02dff9057d40f7f2c500f6e2df4bf6225288f3a334d3f362600aee9a3e45ebe7310ee9fa5f1be7e3eda8e5a8383be56670ace2431af5dddc302bdd06382edc344660d648b27ed556a44dd2f99064d1ff8a48d16481c6d04908d4d023b140cb7175c0c8301681c489e577c4814f79c20fe5d6bdaee5b1bb94e257bab367a6ba5e7585b944823ab8817721b79f4686b7517d52b574f60cab5894eaaafa5a02a92e4470a318b0aaa2204af1a217b91da1821a64a181dde39be701279ae068b29643a50e9603a4b795bd750393d9543d91b340188f1b3ffc8dbd26b18b7de8518b3b90858b255fcb8acbafcf8a78856c891bcf98
  | 7, 0 => 0xff632e55fd38dddbf89ee378f67be79deff19a92eeafdf8dea4e3e79e5bdd983e4f63585e2d339aadf8881bcda7712e5da3f6721d7c1ea25cf61b1a7cb871708c6330426c283c206b90b1695b28a5633adf05bd0ac1fffb2ab6e3632a7d06f85a76663cc9c0957f79b89bde9985b488098029d5f9659465693dd575c93bdb5d98d99ad0a8634cdb68176b9757b57183c7b5688ca7aa9ae6b74685c7d6787a0be65007d2a60bfae8a5e0f38715cb7dc245a555809586bdc58582b078f53dc7c3d4a70dfc042a4d7b03f2ed2b239b2d1a638eb2da836c831cd364db4602d81c1522bcc8390256f1b311f7c0f2b12a146700f9f7bc2
  | 8, 0 => 0xef945754c872f5e8b88e7d9fb0c2758fa4e5cfac9e7b792b4a8681081a3d9d9101faf53b
  | 9, 0 => 0xc99170a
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
  | 4, 0 => 0x82d5714476d9296480e55a5474e128c47ad1714476d928c4663048347494604474d95a547ad592e474d8609474e12964
  | 5, 0 => 0x74bd6a02cac179c18255d3138584aba5e7060855e7c60906af57a53e315d2f56950aaf2c4848357ae97ae48ae97a02c215eaf4a5892ba6ec528c57abd71414a01d364a3120af5c70a2c05ead2a45
  | 5, 1 => 0x7abd71b28abd29c2c395aaf18241aba72bd5a556294e0c06af57ae30515eaf38503aaf4a7460355e70b0806aed7a54231579a18241aba5eb5216574bd2a318abd5a5480d57a53c301aaf5c70a005
  | 5, 2 => 0x5e78b0906abd296200d5daf4a84b2ba5e9519655e9490c06af57ae28455d376294b2ba5e7c60955e94c9606af5aaf5c515d2f2c484aaf4a8860355e4460906abd725480d57a42c241abd64bd71c5
  | 5, 3 => 0x5e3050906abd20c120d5d2f4a4862bd5c70a06574c55a538ae97a1182557ad38301a9c1824303574bd10c12ae97ad48315d2f4a64b2ba6c94b0c574d92a418ae989c182557a84a78b2ba4a706055
  | 5, 4 => 0x74bd5a544af57ae3e595eaf5c707aba56952065
  | 6, 0 => 0x74bd5a548599d2f3858481674bd2a428319eaf5c70b1465e94e17180d803a6294e16574bd29f2c31802f4a7c603574bd69c283197a5385cb02674bd29c1e31802f4a58903574bd325385997ae4a70603678bce162825979c2c304836
  | 6, 1 => 0x74bd29c2c359d2f4a90b03678bd29c180d9d2f4a70b1367ae97ad385997ab4a70b03674bce1612099eaf4a70a0c65eb929f2c0d9eaf5a70b14674bd5a5382d9eaf4a70b0f65e94e14180d9d2f5494e0c600e97ad38315d2f5894e0c6
  | 6, 2 => 0xe97a53e3157a53858a0067ae97ae38519d2f5a70b08600e97a52c49402f3830483574bd72d3859802f4a90b0355e94e0c06059eba5e95216674bd425383197a53858383600e97a418255e3a5e70a09674bce0c120d802f5a70b035
  | 6, 3 => 0xbcf96120d5d2f3858789600f57a53e595dba5e9520c678bd69c2c519e2f4a70b0f674bd2a12c319d2f4a9108c600e97ab4a915d2f5a94e0c600f57ae38515d2f3858a08674bce16162597a53830182676e979c2c259f3a5e94e0c6
  | 6, 4 => 0x78e979c182597a53830583674bd52538599daf4a7060365eb929c2e0d802f4a78b0355e70b96120d97a54858603674bce1418259e3a5eb4e1665eb529c2c0d9d2f5c94f96674bd72d38519d2f4a90b14674bd725383d803a5e70b085
  | 6, 5 => 0x74bd29c18099e2f3858483674bd5a54831803a5e9510c55e94f96180d97a5383c603600e97ae4a915eba5eb8e0c600e97a42c2557ae4a70a03674bd71c2c55979c2c5048367ae97ae38559ebb5e94e0c65e9d29c2c0d803a6294e0c5
  | 6, 6 => 0x5e94e162a0d9eba5e9520c600e979f2c255d2f5c70b00674bd69c2c31803a5e9508c574bd29c281d9d2f4a9060367abd71c2c0d9d2f4a70b08674bd4a5383197ab4a70603674bd29c2a319d2f5694e1467abd72c38599d2f5a70b156
  | 6, 7 => 0x1dba5e94e0b674bce0c16259d2f4a7060067ae979c2c1d9dba5e7060965ea129c180d9d2f4e94e16676e97a548599d2f485860967abd29c180d97a84a70b0265e94e16260d9d2f385cb09600bd2a4180d579c2c241826
  | 7, 0 => 0xedd2f4a70b30074bce1618259d2f5cb129c2ce0002f4a70603500f5d2f4a7063007ee97a53859800074bd2a418a01e3a5e94e14600e97a538301b0074bd29c2c559d2f4a70b1418e01d2f4a70b02600f5d2f5c70b30074bd5a53831803a5e94e1602c01e3a5e70b096
  | 7, 1 => 0x76e97a53858638078e97a538319eba5e94e1628e01d2f5694e16600bd29c2e581b0074bd29c283180005e94f9606a01d2f5a70b14600e97a538587b005eb929c2c0d803a5e94e1600c017a84a70b03674bd72538581b8074bd29c2c2d803d5e94e1606c01d2f5c94e0c6
  | 7, 2 => 0xbd29c2c0c130000e97a53e595d2f5694e1618e0002f3858483574bd6a53858a38074bd4253859803a5e70b0906c01e2f4a70b0360001d2f38304aba5eb929c2c51c00074bd2a42ca01eaf4a70b14600e97a538583b005e94e16280d800074bd69c2ca01d2f5894e166
  | 7, 3 => 0x1d2f5c94e14600e979c2c504b0078bd29c2c51802f4a70b0c06c01d2f4a7060b67ae97a53858638076e97a53831803a5e9521618cf1d2f4a70b14774bd29c2c301b8074bd6a538599eba5e94e162ae01d2f4a70b966
  | 8, 0 => 0x1d2f4a70b14674bd7253859802f4a70b0357ae97a538599d2f4a70b03600e97a538315d2f4a70b0c600e979c2c255e3a5e94e166
  | 9, 0 => 0x3a5e94e165
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22222222aaaaaaaa4444444511111110888888888aa88aa91111111111111112222222200000000141414141414141402a802a802a802a801100110055005500220022002200220001555400015554000222200002aaa800004040000555500000000aaaaaaaa00000001111111100000000088888888000000000550055
  | 1 => 0xa0a0a0a0aaaaaaab4141414151515152828282828a8a8a8d050505050505050a0a0a0a0a000a001414141400000000282028202aa22aa2504050405040504088888888aaaaaaab11111111111111122222222220022004444444400000000880088008888888901010101111111120202020202020201515151511111111
  | 2 => 0xaaaa0000aaaa00015511551155115512aa22aa22a802a805544554400000000aa22aa22aa22aa235445544554015402a88aa88800000005500550055555555aa00aa00aa88aa895401540154455446a802a802a802a805151515151515151a2a2a2a2a200a20145454545414141428a8a8a8800000005051505150555055
  | 3 => 0xaaaaaaaaaa88aa895555555554455446aaaaaaaaa802a805555555544444444aaaaaaaa222222235555555400000002aaaa8a8aaaaa8a8d555515155555100aaaaa2a2aaaaa0a15555454555540002aaaa8282aaaa8285555505055555000aaaaa0a0aaaa00015555111155540002aaa8888aaaa80005555000055555555
  | 4 => 0x2aaaaaaaaaaaaa805555555555550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdfe7bffdf33ffaf66afffffb77e7fbb75f03a76dd337f8d24acbdbcb3365b2b7dfe7bffdf33ffaf66afffffb77e7fbb7dfe73cb9711bdaf6287def785786d9965f0324295113d8d20849cb48130490966b5ff2ff0ef0856bbff9e0efce3ec46bdfeffffdff3ffaf7eefffffff7e7fff7dfe7bffdf33ffaf66afffffb77e7fbb7dfe73cb9711bdaf6287def785786d996741be74e9fe6250bdf8b938fbb79367b2018c3468ee42509d7821087a87926692018c3468ee42509d7821087a879266980e49bd4a22c222462b634b364e36b210000834482242000428210832061222180e4189020080224203424304482490080e49bd4a22c222462b634b364e36b21
  | 1 => 0x94e49fd4f32f7ab462b63fb375e37bb594a08f44f32f7a9442861f9331e13bb594e41d90f10f7ab460363f3075c37b9494a00d00f10f7a9440061f1031c13b94140004005103589000000b0011001094140004005103589000000b00110010940000834482242000428210832061222100000100800420004002100020412200a0fcdbd6aeec272df7b634b7ecfb6f692018c3468ee42509d7821087a8792669201840020cc005099500000488180448201840020cc0050995000004881804482010834682e4250853821083287922290000834482242000428210832061222100000100800420004002100020412200ffff7cbb7ddbdfffbd7def7cdf9eddde
  | 2 => 0x8be418b16019daf420746c704486c9842018c3468ee42509d7821087a8792669201840020cc005099500000488180448201840020cc005099500000488180448fff73cbb71dbdffe397def785f9ed99e7f13242b51d3ddda1949cb481b1c909e7f13242b51d3ddda1949cb481b1c909ea0f49bd6a2ec272c73b634b36cfb6b292010834682e425085382108328792229a0f4189220c8072c313424304c9a49082010000200c005081100000008180008dfe73db9f11ffaf6687fff7877c7fb965f0324295113d8d20849cb4813049096dfa32d29f11ffad6484fdf5833c5bb965f0324295113d8d20849cb4813049096dfe7bffdf33ffaf66afffffb77e7fbb7
  | 3 => 0x7f1be76fdff7fddbdfcbdbcfbb7db6ffffff7cbb7ddbdfffbd7def7cdf9eddde7f1b642b5dd3dddb9d49cb4c9b1c94de7f1be76fdff7fddbdfcbdbcfbb7db6ffffff7cbb7ddbdfffbd7def7cdf9eddde7f1b642b5dd3dddb9d49cb4c9b1c94dedfe73db9f11ffaf6687fff7877c7fb96dfe73cb9711bdaf6287def785786d996dfe73db9f11ffaf6687fff7877c7fb96dfe73cb9711bdaf6287def785786d9969fe41db1f11ffaf460767f7075c7fb949fe41cb1711bdaf420746f705586d9949fe41cb1711bdaf420746f705586d994abfc58b36cd9dffdb5746c74cc9ecdccdfe73cb9711bdaf6287def785786d9968be49bf5e23dfaf462f67cf364e7eba5
  | 4 => 0xffff7cbb7ddbdfffbd7def7cdf9edddeffff7cbb7ddbdfffbd7def7cdf9eddde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f683283fffff677fa95603a7ff2fb273f68328004d766519285603a7812ba276e603003ff7fd676e89160185fe2db2666603003ff6ad476681160181fe0d106266030000442445000016018180090068560801bbe96ae7f862920610e3ec06388960041f8350b88a8ea8581c7e70ef008000001f8350200a880000047e20a2000000001f82000002800000007e0000052c90007ff6a61e37800928e0ff1341b50890007fb2821a37800928607f1241950080003fb2820237800000207f0200159080283fbbdb227fa94002267f26b2119080280009522019284002260122a2140000003fb2890266810000007e0410008000001f8350200a880000047e20a20
  | 1 => 0x7b9f7fe7fbfdf3a7fbd6dfbef7f37fbd7b9f7fe441fd7381fbd6dfbef1d33fbd7a9f7fe7fb69d1a679d6df9ef7e17f9c7a9f7fe44169518079d6df9ef1c13f9c729f7fe4014851805156df9eb001359c22977d64004041800142df9c9001149c7b9f7fe603ddf3a7d3d6dfbef0137fbd7a9f7fe40149518051d6df9ef0013f9cd99fcffffbbdbbaffffe9fe7e7ff6ff9999fcffc00952b8997ee9fe7e01f2ef9919fcffc00802989176e9fe7a01d24d98097cd7c00000988056a9fc5800d04d81909cfbc0095220197841a66601a2a29199f4fe40095238193c69fa6e0132eb9189f4fe40001018011c69f86e0012e98e660b01bff6adc7e6c3960591fecd146
  | 2 => 0xad36fff800959e1c87ff6d71f00ecbe4fffffffe07dfffffd7fffffff81ffffff7fffffe07cafdff577fffffb81df5dfa6f7fd7c04424dd8056bffdd980d94de7769ffbfffeaf4777f157a7e3ff8f10f7769ffbe07caf47757157a7e3818f10f2661fd3c0442445005017a5c1808900e7f69ffbffffff677ff957a7e7ffafb2f7f69ffbe07dff677d7957a7e781afb2f7769ffbfffeaf4777f157a7e3ff8f10f7769ffbe07caf47757157a7e3818f10f7eff7fe7ff6bd5f679d7ff9effe1ff9e76ff7fe6074ad5f65157ff9eb801f59e7eff7fe4456b55d079d7ff9ef9c1bf9e26f77d64044245d00143ff9c9801949e7a9f7fe5f97d5380f9d6df9ef7e33fbc
  | 3 => 0xfffffffe07dfffffd7fffffff81ffffff7ffffffffeafdff7f7fffffbffdf5dff7fffffe07cafdff577fffffb81df5dfbffffffc04d76fd997effffff81fbeffe6f7fd7fff6addfe6d7bffdd9fedd5dea6f7fd7c04424dd8056bffdd980d94deffffffffffffdffeffffffffffeffffefffffffe07dfdffed7fffffff80ffffefffffffc45ffdfdcfffffffff9cffffeaff7fffc04d7dfdc87fffffdf80fdffeffbffffc41fddf9cfffffffff1cffffcffbffffc01dddf9cd7fffffff00ffffcafb7fffc00d5df9c87fffffdf00fdffcadb7fffc00959f9c87fffff5f00fcffcaf76fff804d7de5c87ff6d79f80edbe6fd3efffbfbbdbe3fffff6d73f7feebe5
  | 4 => 0xfffffffe07dfffffd7fffffff81fffffaff7fffc04d7dfdc87fffffdf80fdffe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208200000010408000000420c000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x688200000034404000001820a000000c104000000608080000028418000001420a000000a10200000048830000002441400000122040000008102000000308180000018404000000a2060000005101
  | 2 => 0x402101000002444080000120204000008d10500000280810000013440c000009a202000004c1040000009081000000444080000020204000000e10500000070820000003840c000001c202000000d105
  | 3 => 0x1401101000092348140004820404000240c205000120110280006030804000289a402000140e2010000a0610080002134804000101c402000080c205000040610080002020808000100c4020000805201
  | 4 => 0x1c051028000e024814000700c40200038022050001c011020000d038804000681840a000340c2010001a031008000d0088140006804402000285020200014069028000a03081400050084040002802205
  | 5 => 0x240210100012008808000891a40a000444d201000220710280011038804000811a40a000404d2010002007102800100388040008004404000388d2050001c269008000e034814000701840a000380c201
  | 6 => 0x2a4810100015048808000a8144040005091202000280910100014028808000a00c404000488d205000242690080012034814000901a402000480c205000240610080012028808000901240a0004805201
  | 7 => 0xaa0910100055008808002881c40a001440e204000a20710080051030804002880440a0014402204000a20110080050038804002800440400140022010009a061008004d01480c000b0224040005810202
  | 8 => 0x1a201100800d0024814006800a4020034002205001a00110080095048808004a82040400254022020012809101000940088080048820404002440e205001220610280091008814004681840a0023402205
  | 9 => 0xc0aa0918106006048c08300301460418018093020b1220618285851030c04282881c60a004540a2020022a0410100115008808008a0144040045009202002280310100114010808008a0044040034402205
  | 10 => 0x2c8240518116412008c08b201024604590080a3022a9a00118295410038c14aa0711a60a550380a3052a81c011829540c038c04aa06004602550080e3052a8040518295402024c14344a8206041925012302
  | 11 => 0x8c00c4898146006028c0a300300460518010023026ca280118135051008c15a828804608d4144023014c8200918126410008c092a68004602950300e3054a8180118296514008c08b20b0206045905012302
  | 12 => 0x15914002302ac824021815640a040c0a324a0046051815402302
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 66 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 66 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 66 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 66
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 225
  | 6 => 939
  | 7 => 333
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe000edfeb7a655b2b6cdacdd8fe38dc579ce8cfc71e3501f634d1ef933788b410254dd5a
  | 5, 0 => 0x39a794b43800699b365a02a0363213f4362099eb350cd10f34fb9087339952483344f06b32cf09a431fc7c7c30da234930684f322eafd2cf2d74d27e2a99315e2a3daaa1294fb0cb28e827df28d45ce6287c1364283464ea27effb972712f441263206e42628ceec25b4b90c25ae2db222659863215ec1461f6e8f441c79a9f21c2e59561bd9af7a1bd45cc11bad937c1b94219618bc053016554abe14706a15129bd4851210bf4411dd4e4f10888d1b0f9fb8430f2096e30ef851c60d5546140d4e6e400d397a5d0ce714fe0cb932510c99170a0b068a9809efbdf107b46891071949b20643a68005fbb7fa0256ac5b02367b8600fd8da5007a844b006e9ae2
  | 5, 1 => 0x86c8aefe8674572085f11938814c0ae280ef455480dd2b907fe6e53c7ea3cac97d5cb36e7d4027bd7ced1c1f7baa708f7b57183c7a39868475336fb57431cb567085f7b7705001237008019166e1b526654b997864d9dcf16175467e614413c86138d6d65ee314fe5e25f83f5da814ad5bbf01fc598942f556654913564114f153c5d61a535691a95343192d52d439db516421ff512f3e945118c8b3504518684eeffdf54e9181104bc60eea4b9d6fd54b3895044a70dfc04757582d4628d9a14450af1543fe89274374422c42e7615a4125f8b53ec450043e91142d3e14787e3df8e94e3d940e7d3cb972df3bd1e52e3a8df1973a18306939c84a3f39b2d1a6
  | 5, 2 => 0xcf61b1a7cd00b2ddcbfa928acb89f6d5c9563ff3c911c2a2c83c64c1c6d008bbc6330426c543cd0dc507d5c4c482e6f2c479aefac39d4841c09234f0c045b432bf8a6c8cbf57349fbf4cdc73be0625d9bd8b8bd8bb951ed8baec4e91baca8a00ba86746ab94aaca9b8146905b65e7a5ab574f60cb2cb58e9b06da539aed70cf8ae704949ae10bb77ac32165dac1fffb2abb1ac5ca7d06f85a4a61dbca3788764a1821a64a0736ff69fefab3998da2f1c985b48809712edb596f1fac5951038eb94d844a693d256eb92af3a698df720e88dd2e3aa8cc1984b8caeb8c48b35a8958a9747d18a9319488a6a842f89cb315b892cc2f4891bcf9889176a7a88fb9ec3
  | 5, 3 => 0xfd1e4071fad76f52fa021f4af76c94f5f701bb59f5fbaaeaf172a34aef69a8c1ef4e7f2dee2c0f18eda4a1c7eb7a514deb5dc59cea267720e9c80e6ee9897512e5a8383be576b270e24f6935e0e30d2fdff1a0a4dd376ae4dd06382edc81f099dad34869da7ef08bd5a1fd99d556a44dd4f9debfd4e7c4fbd1e51914d09c07e7d01cebcd
  | 6, 0 => 0x119de6b211962543113d7a22110ed3d110faba9710d101791072c227103de8d00fcf02680f968ca50f7690100f3428470efa62fd0ed5236b0eb222920e910dd50d7e31780d603d620d3e39210d232e080d1be69f0d18341f0d07b4dc0cfab7ed0c99170a0c74c5620c4848e30bd496ec0b5797a80ac69a720aa9d6310a1df8690a049f0609c3bbe2097b2e91094534ad092d472e08fb7af408ec35fa08e5393508d3958a08cee247086dba790838bf6e078a90e906d489cd066bdfe10613459605a9581d04a6481004934ccb046142ed0419fed8040f8ba003f2ec0602e40694027050f0024652ac01faf53b01cacaa301a9d2a80192db44012d288a005dde9e
  | 6, 1 => 0x22454aa0224464d121f12bab21526b6a21218dda210b4c4820f8cee720b8053b20a1408f208f4ec7203bf69f1fd04bf71f8076c11f7c0f2b1f5b853f1e95afc31e7626251e62e5091e09178f1e03f1c71dd9511c1d7eb7131cf4aad71ca9f0671c910da41c8de7281c62e90c1c5e06571c5158cb1c353c071bc334c41bc1fa9d1bb9fccc1b93e5151b86b2901afe128a1aece00b1a9512d51a6f1e1c1a3d9d911965a1f8188d805d18844865185a603a180ff60417e8e6e4173c0c8516073bde15ce39f3154434ba1539161d14dabd0514c49aac14a93b011415655113d59fb313ae7dfe137d07531352fa2212d962fc12a1467012863f26120bc1b911cc4bb2
  | 6, 2 => 0x339d7b6d334ba6d93322fe0032f5f8b732af39c5324f3ba7324a10ac3245f35832121dc432117f9c3210798431ea5eef3163848430a80122309ac361306fb57630529e5a2f5214032f14afd72ef0b2372eaacdd32ea5fec22e31ce162df117972debba182dd531bd2d6900662d3e9dec2d2095b22c23c3b82c0fc8bf2c030e2d2bdec4bd2bcc83902bc532f62b70787e2b0301942a8737ae2a7201082a702a0b2a30746c2a2c0b2428fa8eab28f4912f28a1cd30287c136427cacab627c917c72790580027684a88274bef5f2742a8a0272b389326e84004269f15002679b96f262eed19255adc7525205f6024aafe7e2433716a23c4ced523963d7522c72bd0
  | 6, 3 => 0x43f8c1e643f803f443f23ae743bf9b784374422c4345ae17430562da42bc9b2042421db34199e8ef3fff155e3feba25c3fe09b793f7a21503f6de0e93ee1380b3ecbdd173eb9a5c63ea594593e414f1f3d940e7d3d6841a33d4a58c23d3db53d3cf3eb283cd0dfb93c7bb87f3c5737783c07026e3c041c523b90409f3b8f81e83b4d48c63b4545c83b0bd35b3aa2533b3a8a782039fe304639cd45ca39b2d1a639468ace3933b751389bb611381c1c0337c0ece337868d633773ddd2373ff1bb36f9648336c831cd36bcf4db365a02a0364db4603613656235d2c0ef35c0774835690c9834eda69a34d70fb43494fb79347955b3343c8eaa3429e9b133e914e8
  | 6, 4 => 0x5671b2635667bbc45665491355dec5fa55a2865c559d74af558e0723554125f85500512f54b326ae53c16f2a539ebd565394504f537a43e45363c82753624ab4530a0b2f523400f351d39658515f1bdd50fcc6e85084eb3b50495e37502669d64fdb3a8f4fdb0ae14fd4a9d74f841d304f6d0dd34f1cb44d4f05f5fa4e9d50f24e9941034e5e85e74dd1bfd74db1f9424d5eab4d4cd359394c89cfa04c5d15204bdbbb414bb9f4bf4b8fe0c14b233c054a8681084a82b9ea49917edd496ce94748fd685348b25dcc489c8e6a4890fd49483e553c4746296047247a0a46ca788e467ef91e461c8b6145b81e0445a197f044df96fb44832e7f444378e044224fc6
  | 6, 5 => 0x6a5c62ab6a03a1c469f0782b69d470786957ba63692c775568ac4577687b038068718a5b680c534267f9de9067ef0ea067ae6a49678b8b3a676e28e7672fc07d662b801765007d2a64db9ae464904d84646045ab645cea5e641f70e263f2412563bb206463aa4e6363891b3c62f6b20062c5624062bcbbfd62a401bd61d5c6ca6176687c612dc7736115d9aa5ef8b6465ed133dd5eb46f9c5e8fcdf15e7205c95e6934265e5258865e0f38715dbdb5f55d34c6ce5ce4cbbd5cd97bb25baced635ae48211598d25c4597cd5365900723458d9169658c35e7f586bdc58583577ed582b078f5821cf975810a0ca57ccd6d657a712f1572aa1a957149623567aea5b
  | 6, 6 => 0x7b5688ca7af2d96f7aa9ae6b7a8452da7a5095a479f234cb79ed3b0f79457aea79242877789e0b18782bd26a77c76550778f5920777ef80b76d1c53b7673ba9e767031ce7658df0c761f0b1f75e0b18c7552f0d07551b770752d1160752c27457454483f7424393a741955d973c0aab8738fd9aa738b102c737c0a1173557bac72e91fab72a503b17258893f721cb9b1720e8b3271d9c03b713da61d70ff444270fe276370f4e67d70be844f70b8f66d6ff756026fb82ce76fb6c4606f9b64b56f08abf56e98222a6e80dd216e2c83ed6dfa3c5a6dde0f726d7d85bd6d754f286cc8ef006c59f2c26c2b7e446c21c9426ba311456b72dbd46ace96a36a6c73d4
  | 6, 7 => 0x8b9126ce8b7cdfbf8b28f30d8a8145998a8086eb8a7063158a6ef6aa8a329c1689ee9fe189df987c89d79aab89378a18892fae8888f1c89288da5885884d673a883f8861883ba3588830c7a087de0d0b874af21d873aa93886e09c9386d9a30f86b9d330869e17be8634cdb6861c1907861b12ef860715e7854ca25b84e3cd438472e89d83d04dc48395ccfd83247125830a1756823c6781820ce3048176b975816b7c83805cc5d0802e5d23800e7cbe7ffae2447fa48ab47f6dd2507f6299947f38021c7f0e61d27ecb75c87ea1170e7e4c03157e3ea3c17d7c00757cf2c14a7ce565107cda884f7cbf78567cb7da467c1adfd67b990e0d7b72e3f37b57183c
  | 6, 8 => 0x998e165d99427d04994062ee9921664698dea19798d8ca0298b6ebee98a8847598a4d58d985f0789985b4880980d32f598029d5f97fe358997b778ca97a41a799790d5bc97182c8a96f1fac596d3e51896d18d5195d421ec953d6007953141929530922094e33b3994d7e6ff94c923ee9477902c9428b4cd941c2e4493eb34e493d21a6a93ad2cc4930e45b792d6768292cee96f9229370990d5854690b2a0fc90833642900ec98a8ff3b6008f7c5f258f7009498f64bbe48f5c14c58f4f3ce28ef200888e9b87628e8491698e5e24428e5bd4038e48638c8de97e1e8d99ad0a8d9075128d6b22c88d3e50bc8cfc241f8cdc88a38c83f8ac8c6f4db18bdc2333
  | 6, 9 => 0xa86ed877a7fdc14aa7d06f85a7b09c14a7a956c1a77e273ca76663cca7660ec5a6ef8d17a687ec6da5fb098aa5a723e6a569b548a5076053a4ec9cd2a4e5cfaca483a891a46a9a01a44fb1d3a43bad6ca3f706b2a3aeadd3a39960d9a304cd06a248c500a243cc14a1f1117fa1ae3550a14dadaca1138a8da10d2983a0ccd7a4a09d2757a046d68fa02a6d61a01a1a5b9fd86c919fc48e2a9f429f839ea9f7f49e7bc3a79e7b792b9e78a8d49e6f53fb9d7782b29d64524b9d40fb9e9d324db69d0e50169d0e241b9d0a80149cf465ba9c879c8d9c5980089c51732d9c08f21d9bf58c6f9b3e33919ad511f99a8a84c29a1b218f99cb3bf599c6162d99a82f7a
  | 6, 10 => 0xba805308ba0fb9d3b9eb7105b9e4c523b9bfc0bcb9ad7ea0b972ba21b95632e3b90b1695b88e7d9fb869af75b8146905b7781218b7540012b7353acdb7076a2eb7014b6bb68d609fb62d1fdbb5fd747ab5e06035b51a293db50aea53b4f0e189b4bffec5b44b7e5ab35acd1fb2edae69b2bb88e9b28a5633b25cf1f1b2260a6bb1b2ae18b1a3da30b115fa3bb0e491c5b0c2758fb08e4065b0588846b0030e90afff2238affcee64afaf04d2af889123af611934af5f9fd3af33a48aaf0dcb3fae736fc5ad9f393dace1ede3ac7a36b1ac401158ac31d9dcabab0ddaab261b9eab118907aac5a570aa6fe27eaa3cc25ba9adde7ea9a1b9d9a90a14a1a8f54952
  | 6, 11 => 0xcccc670dcbafa7ebcba021d9cb28ecefcb015a0bcaa24306ca20aa4dc9ccff32c92e3ef1c92253dcc8dee06fc872f5e8c869bdf0c85ee1aac7f99dbdc7890ff7c77c1925c74b6eb9c6d77658c6af9d1cc68a796ac66322aac63f6d76c60c4bd2c4ff7fe8c4d85ad8c4c38fd8c4ad5f1ec48f5042c40084bfc3abbc83c361715ac3084dc6c27d2582c241fa26c201794bc1fca273c127a90ec08d2ff4c03617afbf317ddfbee46ad9be96ad05be7ebf86bde5704ebdc126debdac654dbd934d47bd8aabb2bcd8682bbc5bc974bc0e6d45bbef5db6bbea366abbdfb473bbcf9721bbc468fdbbc139c4bb468f15bb298edcbafad075bae02b48bad6f350baa76d7f
  | 6, 12 => 0xe0c27d81dfeac8fddfc87dc5df8881bcdf87792adf3735cade87f6b1de66fa38de4106fade3b59edddf9394cddd5cac6dc9e7b00dc5dcb5cdc5da637dc17da39dc0c541adbc130ccdbabf771db477a98db213baedae18d41da3f6721d9e061f6d8f6eb34d803c2fad7c1ea25d7b1a20ad79de9ded757e6f8d74a1534d7457652d71ff410d714b0c1d6eb9f61d637cffad5f2b8e7d5dcb4bbd57d8bc2d49733c5d45cf0d1d3d2c530d39034ccd373b3c2d35a8fe7d2e0127ad239f4f6d2276d79d1a6b91bd165e452d11134d3d0effe7bd0e3555ed040244fd02cf403d028d7ffcf92e45dcf8ba40acf61b1a7cf2cbae3cf246f1aced30339ce399999cd2ec1e2
  | 6, 13 => 0xf351313df34d38eef2f83bcbf1c4a67ef1b9cefff1587ac6f0fea3d5f0d5948bf0bd3a20f017b65beff19a92efb0b76eef945754ef761211ee5f53c9ee2c1a9dee25bafaedd21314edd0af98eda33940ed8a82e0ed559ffbed2d0843ecf253bcecc6e432ecaaa179ec18f8cdebc3ba88ebba3f66eb7ceb0feb5d891beb243947eaf4e8d4ead69ea0ea9afaeeea4e3e79ea0e3e22e9fc872ce9eea853e9c80e6ee99f165ae99086c3e8572463e7c1281be7238819e7033ddae69588cfe64ada2ae633d074e5bdd983e5acf6ffe554adf0e4e0943de4166314e3e7c798e3cfedeee3b65378e3b5f879e39e9008e3809fd8e2f1e4e3e241d719e1bd9cb0e0d2b2b9
  | 6, 14 => 0xffb6d5bfff892772ff6faa79ff632e55ff30b509fedc4d13fe3c54e3fd857366fd63d3d4fca22f48fc3877f5fbb6d299fb3a1c84fafb5c8ffab19638faa44f26faa1968bfa9285d8fa0e277bfa01a87ff990cc6af95d325ff94a3a3ef94690ecf8b0b727f879feacf80de238f7eb446df7cdb544f6e7b623f67be79df672afa5f642a7ccf58cb084f5742d18f4fec2a8f4fe3a72f4bd65a9f491f4fff491658df438b0cef3e48b2ef358ca9d
  | 7, 0 => 0x32c4db0d32261acc31c95a622deafb612d70dece2d4f1bbe29fd525229e206dc29186e5427dd5e9b275849e826448e61263206e4258313ae244abdba22dd9ca422ae17d321db51da214c66441eb9d5f81e20ac6f1d44b5ab1b5608241b0c963c19a66dcb1943b97d17b655ee1712e731163958e91619e36c156fc061133c174a11b6feb8106662df0fda308c0fcbd32f0f9ab6450f1004450f0569e00df60a700def5e8e0de22c090d603d620c99170a0c5338110bb0ff430b5e997d0b281df30b1203990838bf6e080f00b6080324a10718dce906c6225406605fe6064f7d6205ae739b059b0b8a0594355204ef2b30040787cf03b34585035c15e300ec874e
  | 7, 1 => 0x650554026454f5736304fc68616ad6cd601e48095ea56f395e1f4b135decdf255dce554d5da4eeb55c4358d958264212581a250b57e336d557e2781e56ccb4fe567aea5b5520dbb95494958f546878095467a6c85242a5305157cf37509a8c834eaee8914e0866dc4dc79a8a4d54d3a94ca594904c8498174bd84eaf4a8681084a7d4910490f2e3147fdffd5475bcaa8463c5ecc45cf3fe94563143145093d40446617174236b408422df7a841add2ab41782dc640c995974031f7c54014b6a63fe85f393fd77cb53d3394073b5ae7103b0dd7453a6b1b713a5fb8e938fce69d370f05cb36fc7e4e34f514373490b0e3345551e23441efc133f56268333fcb4b
  | 7, 2 => 0x9d4afa529d20215c9cf12cd89bfca26f9b50c2cb9a74054a9a47addd988dc7ea98620f53984e124b9774de7896cb22e995ba35b49560467f944c8af89409aec993787a54916e546f916a77718f4fdf338f166cc68eaceca68d943e6f8cfc79258c8569708c8082e88c26b56e8c218fa68b03fdee8ac78e468973a6038863088287e10ff686b9d330862d93e3861b12ef850e409181b7988c80f700db80a3dd0580241e067f03d98a7deca0477db42a847d1800dc7ccd7b8e7b4d420b7b35d1fe7a3986847878e1b376bb935a75cfcb6c754bf8cc73c6f5fc728c1fc37284e5f06d4e52e86c9c546d696f52e968e5567068cf341767ae6a49674561c565eb5323
  | 7, 3 => 0xc401fdd4c3c15dcbc1a4b069c17fe893bf471f27bf456216bea2891abe66fc16be623699be012b86bdd4d419bcb6dee2bc7c23c6bb3a59e8bb1071bdb9f95920b9d7929eb9475bf0b904bdddb89ae6efb6e1c6c4b6d6810ab6cffbabb6ae9b28b563c73fb4fb7aabb48fc164b41dda91b29a675cb28590b6b13225f5b0da38ffb0128facafb786ceaf57cabfae1cb33dad97bf2fac1b3a35abd77041abb1ac5caaf9db27aa6fe27ea9ad1fc7a962e3a7a91889b5a650ab2da62ee4aba62453c0a544bec8a5170262a4e5cfaca48f84a6a4310341a1bc92ada1bb194ca196db97a16944b8a067ae8ba02e17639fd82e499f7764109f5840cb9e8d53559e703c39
  | 7, 4 => 0xf68850edf66b0519f64e657ff5fbaaeaf5a862cff5584717f4d7710ff490117bf424b3c6f34d38eef2cf5b43f115197fee9efd09ee8379feed2bffb1ec69a0f4ead57825e99a8effe98c72b6e718df22e531d6a5e5228cf2e48dcfade3fe4f6be36f554fe3583137e3097015e2c25726e106bd8ae068bd5ce02c2911e0006a45df74b22cdeccbe1bddb90294dc91e419dc5800a5dc4a21ccdc1cdc17d9f6033ed88a11b3d733f118d72cca32d6177c6fd612b6f2d54d5e5cd4675f3bd4191629d0c273b1ceb91fb0ce870163cd81564cccad6bd0cc662034cb5264adc79a7315c7611001c738785bc6847878c62e3ea9c5483f88c4e163c0c482e6f2c4193c32
  | 7, 5 => 0xfed03edbfd34185efc7971e2fb88c0a7fb1051ccfb08b190fafa2682fab9f06ef9b78f6ff7e3568cf7892ad9f77f7000f70f6671
  | 8, 0 => 0xfd6d7d12f9219bcdf438b0cee96adfeae8572463d1229a47b9f5ec8ea92b7524a21300479c08994090cbb5b285d3f3cd8159b5297d2307bf616ad6cd5f32b75e4a759e843ee011902957f7c720b8053b1a38d814188d805d12ad22850c99170a096e60aa02274ca8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xab0d72bab5ab720d0d
  | 5, 0 => 0xa3bfb1a513a8a2aba92135a2a6a3124fb606a40bb29abab341318c9a350d00a3a406a935b508a5227abd5b13bb17aaa79baea0b40235ab9f0600a59ba80008a9
  | 5, 1 => 0x4da79b0d994b7a1931b5720a7f759a0d287a1c994d9a35aea8a4aa359fba35a8ad0d1704a8c41aa678ba177c315eac11b713c023b435abb57cbc00a20d064d7e
  | 5, 2 => 0x7fa40da3a5c10aa56278035f357ca30fb831c435b40699a44da731c3ac77744cb3a4b53f927e21b3bb3176788903c29a7c8c0608bea27a78a308789e08a1a8af
  | 5, 3 => 0xb904aa138f440006222a9c9db578b035ada722a6994daf7812a7a7c0990b0a0a99
  | 6, 0 => 0x838e7a387d05070c0b66044c79061205627d2183461c3902433700377d243a062401003a0700833e7d00875682060034044807674f470335002605037b394d
  | 6, 1 => 0x603e78782379362d81336101068812658f3633355819244079830023828e080b084712225c577a18610e0879467a630605619823514804776523474c71355882
  | 6, 2 => 0x4c4659054b66308408074b1c390601454003000b0b3923070b8384480b215d798c6b4f772979100c3677407957038306907d0635524f0624354054797c06005a
  | 6, 3 => 0x73061c7d066704355840357d7d804f7b23035b0608497984794e0b82815d0b406f4c535005048b7e8b246050564f7a79355e4f036c3000494c7a078d23008f31
  | 6, 4 => 0x86335034f7b97904000215b7d5b070c7804047c57350b3812291c67004d7d5b3608784c521f773836350a5c094a072106317d0b7a4c635a731c7a004824537d
  | 6, 5 => 0x238b7979778c530321830b057f107a35018a7d358f6831518300907c4d062384000100797d054b5b8206910833837d4f8c5431015c83965a3f31354e213b7a2f
  | 6, 6 => 0x894f700504001c60213c836079645a420852073b1a407a23568c7a8d4d0667050b23840035494e05827b67068d084c4503019034080023241c797d008f19010b
  | 6, 7 => 0x1923000000498204210408018331434c517a45317a088f0186636e0732087a7a7a233c735b042355423893351c0761010b0b077a3406837923213c357a017d7f
  | 6, 8 => 0x773b83236104823179518949945348014540046608057a4883058e7b0500817d430c3504085a064621784e06784f0723734f788e334d7a88773305230b8b0b66
  | 6, 9 => 0x50607e0c5b50850023567a1c7c571c2700067a818d82084d0c4a4d31211e0023017b572140084b3e37091f7a015c30000401354064613a00370b5a064b3a4d07
  | 6, 10 => 0x593e4f4a310390128a275d3158381c4f7c79315a847a1c070b7373794d620649084a06212e588f4c57230659404f65437922211c5a47394c79522f790b3e6d40
  | 6, 11 => 0x78b7a8b7c7a120b0b79311530568d1b4d4c80235784318f7b0c060608064c5d4f087b3906780b7d4c4c074d798c210600072477782180244c4d7a234c797977
  | 6, 12 => 0x684c068995363b3100840169908340017d5c1b0637006e4c3a486b3b0b378c801b5b0b8354004857484d3b593558354d90400004004d077c21067f7919238201
  | 6, 13 => 0x4c3f004e83542304077d910c250365210b064d4e686a1c488c7d3c04687a47077a7b5b960040420308832b0a903500315a7e7949060b1b1c560b077c4d8c3123
  | 6, 14 => 0x21835b3d4c64798f39783c79777d34388b56428d0d065300014d080035305e358f0049068f317d83146400
  | 7, 0 => 0xb0b240c1d242c2424120808122c12040c1b2c1e24040c1024240c19241f240c010505121e0c0c191e0123021b07102119231e001e1200161e240401041c2901
  | 7, 1 => 0x101d0c181d0b2916050604081900161f08211e121621060810240c29161208090807240c2c162c041c011b16211d2c080020160c081f241608122c00241e0c29
  | 7, 2 => 0x29081b000c21070504292020242121081921200c291b291623291b2108190c0c060b200b1d212421081d050424080820082120102c1d0620240424041d060821
  | 7, 3 => 0x1c0c21050c1d21042910002901080c29211623082029120424102c1d0b21102104191e212c081601210819242929210710212708100c242c201023161b0b1e19
  | 7, 4 => 0x8241e121b010423010b20082c1e041d211f2c08101b011619072924041d210c1b1e1e040c1d1b0c041c210410211008080c1029231b1b120c10202116042107
  | 7, 5 => 0x201b1b1b1e00041023081e2112
  | 8, 0 => 0x501040101050101050505050505040105010104010101020501
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_102 roots_102 8 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 9 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 6 s ws hint
  | 4 => checkCutEntry dom_144 roots_144 7 s ws hint
  | 5 => checkCutEntry dom_163 roots_163 8 s ws hint
  | 6 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 7 => checkCutEntry dom_172 roots_172 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_173 goalM u ys) : RunD dom_173 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 68 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 68 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_120 : ∀ i, 120 ≤ i → i < 127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 127 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 61 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 61 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 9 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 0 = true)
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
def RootG (s : Nat) := ((roots_173.map (· &&& dom_173)).sublists.all
  (rootCheck dom_173 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_173 roots_173 goal_173 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_173

theorem low_173 : Lower dom_173 roots_173 goal_173 10 := S_173.noCircuit

def dom_174 : Nat := 0xffffffffffffffff
def goal_174 : Nat := 0xffeef1e0ffeeff11
def roots_174 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_174 : Lower dom_174 roots_174 goal_174 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_173

def target (x : Fin 6 → Bool) : Bool := (18441943472797581073 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_174.testBit r.val = true →
    roots_174.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_174.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_174, Avail mask256 roots_174 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_174 hfan 0 roots_174 roots_174 rfl hsup0
  set out := (execN C.gates roots_174).getD C.output 0
  have hout : out &&& dom_174 = goal_174 &&& dom_174 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_174.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_174 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_174 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_174).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_174)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_174).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_174 &&& mask256 = dom_174 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_174 = goal_174 &&& dom_174 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_174, hd63, hout]
  have hncT : ¬ IsConst dom_174 goal_174 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_174 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_174 roots_174 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_174, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_174 roots_174 0 roots_174 from rfl) hwsD
  have hL := low_174 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126581__k11_aux

theorem PEqualNP.Outside.V_meta_126581__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441943472797581073 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441943472797581073 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126581__k11_aux.upper, PEqualNP.Outside.V_meta_126581__k11_aux.lower⟩
