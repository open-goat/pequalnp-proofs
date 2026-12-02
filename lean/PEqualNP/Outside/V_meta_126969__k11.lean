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
namespace PEqualNP.Outside.V_meta_126969__k11_aux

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

def dom_181 : Nat := 0x20200000202
def goal_181 : Nat := 0x20000000002
def roots_181 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_181
def pairsG : List (Nat × Nat) := [(9, 41), (33, 41), (9, 1), (33, 1)]
def r1sG : List Nat := [0x9, 0x21, 0x9, 0x21]
def r2sG : List Nat := [0x29, 0x29, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x90909010101, 0x212121010101]
def goalM : Nat := goal_181 &&& dom_181
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdcb410136cd9825e0021aa2b
  | 3, 0 => 0x6cd9825e4e0126be0021aa2b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000020000000200008000000080000000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_181 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_181 == dom_181) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_181 goalM u ys) : RunD dom_181 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_181 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_181.map (· &&& dom_181)).sublists.all
  (rootCheck dom_181 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_181 roots_181 goal_181 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_181

theorem low_181 : Lower dom_181 roots_181 goal_181 4 := S_181.noCircuit

def dom_182 : Nat := 0x202020202020202
def goal_182 : Nat := 0x200020000000002
def roots_182 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_182 : Lower dom_182 roots_182 goal_182 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020000, 1, 17)] (by decide +kernel) (by decide +kernel) low_181

def dom_186 : Nat := 0x2222222222222222
def goal_186 : Nat := 0x2220222000200022
def roots_186 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_186 : Lower dom_186 roots_186 goal_186 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020, 17, 21)] (by decide +kernel) (by decide +kernel) low_182

def dom_203 : Nat := 0x222200002222
def goal_203 : Nat := 0x222000000022
def roots_203 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_203 : Lower dom_203 roots_203 goal_203 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020, 33, 37)] (by decide +kernel) (by decide +kernel) low_181

def dom_212 : Nat := 0x2222000022220000
def goal_212 : Nat := 0x2220000000200000
def roots_212 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_212
def pairsG : List (Nat × Nat) := [(29, 61), (49, 53), (49, 57), (17, 21), (25, 57), (29, 21), (49, 61), (25, 61), (17, 57), (17, 53), (29, 57), (49, 21), (29, 53), (25, 21), (17, 61), (25, 53)]
def r1sG : List Nat := [0x1d, 0x31, 0x31, 0x11, 0x19, 0x1d, 0x31, 0x19, 0x11, 0x11, 0x1d, 0x31, 0x1d, 0x19, 0x11, 0x19]
def r2sG : List Nat := [0x3d, 0x35, 0x39, 0x15, 0x39, 0x15, 0x3d, 0x3d, 0x39, 0x35, 0x39, 0x15, 0x35, 0x15, 0x3d, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d151515]
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc92dbe6d782f833a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000000022000000220000008080000080800000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x846b4b11421ebde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7d745d5faeb0514
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 4 := S_212.noCircuit

def dom_215 : Nat := 0x22222222
def goal_215 : Nat := 0x200022
def roots_215 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_215
def pairsG : List (Nat × Nat) := [(17, 21), (9, 1), (29, 21), (17, 1), (13, 5), (9, 5), (17, 5), (13, 21), (25, 21), (25, 1), (29, 5), (13, 1), (9, 21), (25, 5), (29, 1)]
def r1sG : List Nat := [0x11, 0x9, 0x1d, 0x11, 0xd, 0x9, 0x11, 0xd, 0x19, 0x19, 0x1d, 0xd, 0x9, 0x19, 0x1d]
def r2sG : List Nat := [0x15, 0x1, 0x15, 0x1, 0x5, 0x5, 0x5, 0x15, 0x15, 0x1, 0x5, 0x1, 0x15, 0x5, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x111111010101]
def goalM : Nat := goal_215 &&& dom_215
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x109c70e2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22220000880088020202020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19d37fdb4c94
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x461400035f5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_215 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_215 goalM u ys) : RunD dom_215 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_215 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_215.map (· &&& dom_215)).sublists.all
  (rootCheck dom_215 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_215 roots_215 goal_215 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_215

theorem low_215 : Lower dom_215 roots_215 goal_215 4 := S_215.noCircuit

def dom_217 : Nat := 0x2222222222222222
def goal_217 : Nat := 0x2220222000200022
def roots_217 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_217
def pairsG : List (Nat × Nat) := [(29, 61), (49, 53), (9, 41), (49, 57), (13, 45), (17, 21), (25, 57), (33, 37), (33, 41), (9, 1), (29, 21), (17, 1), (13, 5), (33, 1), (13, 61), (9, 45), (33, 53), (33, 57), (49, 61), (25, 61), (9, 57), (17, 57), (17, 53), (33, 45), (9, 5), (17, 5), (25, 41), (29, 57), (13, 21), (49, 21), (29, 53), (29, 45), (25, 21), (13, 37), (13, 41), (49, 41), (49, 37), (33, 5), (25, 1), (29, 5), (13, 1), (49, 1), (33, 61), (9, 61), (17, 61), (25, 45), (13, 57), (9, 37), (17, 41), (17, 37), (33, 21), (13, 53), (9, 21), (25, 53), (49, 45), (25, 5), (29, 41), (29, 37), (49, 5), (29, 1), (17, 45), (9, 53), (25, 37)]
def r1sG : List Nat := [0x1d, 0x31, 0x9, 0x31, 0xd, 0x11, 0x19, 0x21, 0x21, 0x9, 0x1d, 0x11, 0xd, 0x21, 0xd, 0x9, 0x21, 0x21, 0x31, 0x19, 0x9, 0x11, 0x11, 0x21, 0x9, 0x11, 0x19, 0x1d, 0xd, 0x31, 0x1d, 0x1d, 0x19, 0xd, 0xd, 0x31, 0x31, 0x21, 0x19, 0x1d, 0xd, 0x31, 0x21, 0x9, 0x11, 0x19, 0xd, 0x9, 0x11, 0x11, 0x21, 0xd, 0x9, 0x19, 0x31, 0x19, 0x1d, 0x1d, 0x31, 0x1d, 0x11, 0x9, 0x19]
def r2sG : List Nat := [0x3d, 0x35, 0x29, 0x39, 0x2d, 0x15, 0x39, 0x25, 0x29, 0x1, 0x15, 0x1, 0x5, 0x1, 0x3d, 0x2d, 0x35, 0x39, 0x3d, 0x3d, 0x39, 0x39, 0x35, 0x2d, 0x5, 0x5, 0x29, 0x39, 0x15, 0x15, 0x35, 0x2d, 0x15, 0x25, 0x29, 0x29, 0x25, 0x5, 0x1, 0x5, 0x1, 0x1, 0x3d, 0x3d, 0x3d, 0x2d, 0x39, 0x25, 0x29, 0x25, 0x15, 0x35, 0x15, 0x35, 0x2d, 0x5, 0x29, 0x25, 0x5, 0x1, 0x2d, 0x35, 0x25]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x111111010101]
def goalM : Nat := goal_217 &&& dom_217
def NN : Nat → Nat
  | 3 => 3
  | 4 => 21
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe15cf1feda673a9da8585027
  | 4, 0 => 0xfa18c86cf7e06997e2f4c942cf1e4371c8d23be4afa6124896c1a6688973b16884c05a5c7a6d6add6581ca8860a510a25debb8ab4f56ca784ec9a1004c91422b4210cdd431f5ea231d89c5201b51664b0704de3b
  | 5, 0 => 0xefec8117ea74d876d3e7725dada15b8877824e136d01d9bc58f082f43f25b10a28984af12509d45422d1757f0de5d52a
  | 6, 0 => 0x1565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x11414e0629c1473
  | 4, 0 => 0x835484620a04820a44a4148472920462d40483d6a49418b48290149c1054839054624a048314349c16a48396a4830a34
  | 4, 1 => 0x9c1254839254831654729004820a24
  | 5, 0 => 0x8398a42820c4952506292b0629055041ca42018a48120c524aa08310549418a4282705250107292808316a4
  | 6, 0 => 0x831494
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888880888888822222200222222008888880088880002222000022220000888088808880888220022002200220080808080808080802020202020202020808080808080800202020202020000008800880088008802200000022000000080008000800080002222000022220000008800000088000000022222222
  | 1 => 0x222222222222220088888888888800022222222220022008888888800880002222222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff7f7bffef9bcffffefef7ffdf379feff1996cf7360635dfe332d9ee6c0c6bd771d38fba31acabaee3a71f7463595458420c36c002a08f4f7be7927ffabeee9ef7cf24fff57dd539cd9e49bbca7a8a238b1c117394d5144312182264082a288e2c7045ce535480733498464fce500020210004190c07bbbf9c7df78de75
  | 1 => 0x7fffffffffffffffbfce6df3ddde5bd7bff3bffff67fdf7ca238b1c117394d5044406382087218a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeffff97fffffabfec5f5f037f3ff15fd8bebe06fe7fe2bfa03c5c01787f446beffff97fffffabfe4505f03232fb0577b7f5e59f9e6ea598901434c0c322b4c02028018186402980405003030c8053375f41f9b9a09f51203c00017041042210000680000054017f0e8ffa1e02ee5274141f901801d400c9403e133003e20
  | 1 => 0x737ffc1ffcffc5ffe6fff83ff9ff8bffcdaff07b33ff077f9bffe0ffe7fe2fff36bfc1eccffc1df
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x922032440050810a1000c2041840428810510004204084041080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
  | 4 => 32
  | 5 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb087b6afaa5f1e4f9c21d3ff6ae6496ea74d876c1b2b250b464bd50986b7a2f97926004835e4bcd7d957cb07ca5c9b279baace877824e13742163506d7a6e476a16bcf268251fd65fb3e4bc5d3bfba55aa0bb5e4d4477344b01aec447ad2e633f25b10a34c2d8d4300f81c822d1757f1afbf0de1565e45e1130c4a80d657914
  | 5, 0 => 0xfe76ee23f76e4864eccd16cedef7ec53d1306831ca6fc96fc27bf9cdab05fb62a0eab9a79f126f389e63ba569d7407589d1d5c2b9bb5aa699b3ba8837e96c90675f2baac6a16bcf262f16ebe5327c6b73b28d41b264b6abc25f9875224b32927177ca23c1565e45e0c65e7b8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x535dac7098c4e8b568248d535b3fe1e0
  | 5, 0 => 0x200004240202002000070000210
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_182 roots_182 5 s ws hint
  | 1 => checkCutEntry dom_186 roots_186 6 s ws hint
  | 2 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 3 => checkCutEntry dom_212 roots_212 4 s ws hint
  | 4 => checkCutEntry dom_215 roots_215 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_217 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_182 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_217 goalM u ys) : RunD dom_217 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_217 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_217.map (· &&& dom_217)).sublists.all
  (rootCheck dom_217 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_217 roots_217 goal_217 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_217

theorem low_217 : Lower dom_217 roots_217 goal_217 7 := S_217.noCircuit

def dom_233 : Nat := 0x808080808080808
def goal_233 : Nat := 0x800080000000808
def roots_233 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_233
def pairsG : List (Nat × Nat) := [(51, 59), (27, 59), (35, 43), (27, 11), (35, 3), (19, 3), (35, 59), (19, 59), (19, 11), (35, 11), (51, 43), (27, 43), (51, 3), (27, 3), (19, 43), (51, 11)]
def r1sG : List Nat := [0x33, 0x1b, 0x23, 0x1b, 0x23, 0x13, 0x23, 0x13, 0x13, 0x23, 0x33, 0x1b, 0x33, 0x1b, 0x13, 0x33]
def r2sG : List Nat := [0x3b, 0x3b, 0x2b, 0xb, 0x3, 0x3, 0x3b, 0x3b, 0xb, 0xb, 0x2b, 0x2b, 0x3, 0x3, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303, 0x1b1b1b030303, 0x232323030303]
def goalM : Nat := goal_233 &&& dom_233
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9edf8e44045bcbd0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000808000008080000800080008000800008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9655fdab280ad7f5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4cc700c3cfcf3030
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_233 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_233 goalM u ys) : RunD dom_233 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_233 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_233.map (· &&& dom_233)).sublists.all
  (rootCheck dom_233 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_233 roots_233 goal_233 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_233

theorem low_233 : Lower dom_233 roots_233 goal_233 4 := S_233.noCircuit

def dom_260 : Nat := 0x8888888888888888
def goal_260 : Nat := 0x8800880000008888
def roots_260 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_260
def pairsG : List (Nat × Nat) := [(51, 59), (27, 59), (35, 43), (55, 63), (31, 63), (39, 47), (27, 11), (39, 7), (23, 7), (31, 15), (35, 3), (19, 3), (35, 59), (51, 63), (27, 63), (35, 47), (19, 59), (39, 63), (23, 63), (27, 15), (39, 43), (19, 11), (35, 11), (55, 59), (23, 15), (35, 7), (31, 47), (51, 43), (19, 7), (27, 43), (55, 47), (31, 59), (39, 15), (39, 3), (55, 7), (31, 7), (23, 3), (51, 3), (31, 11), (27, 3), (35, 63), (19, 63), (19, 15), (27, 47), (51, 47), (35, 15), (39, 59), (23, 47), (19, 43), (23, 59), (55, 43), (31, 43), (51, 11), (51, 7), (23, 11), (27, 7), (39, 11), (55, 15), (55, 3), (31, 3), (19, 47), (23, 43), (51, 15), (55, 11)]
def r1sG : List Nat := [0x33, 0x1b, 0x23, 0x37, 0x1f, 0x27, 0x1b, 0x27, 0x17, 0x1f, 0x23, 0x13, 0x23, 0x33, 0x1b, 0x23, 0x13, 0x27, 0x17, 0x1b, 0x27, 0x13, 0x23, 0x37, 0x17, 0x23, 0x1f, 0x33, 0x13, 0x1b, 0x37, 0x1f, 0x27, 0x27, 0x37, 0x1f, 0x17, 0x33, 0x1f, 0x1b, 0x23, 0x13, 0x13, 0x1b, 0x33, 0x23, 0x27, 0x17, 0x13, 0x17, 0x37, 0x1f, 0x33, 0x33, 0x17, 0x1b, 0x27, 0x37, 0x37, 0x1f, 0x13, 0x17, 0x33, 0x37]
def r2sG : List Nat := [0x3b, 0x3b, 0x2b, 0x3f, 0x3f, 0x2f, 0xb, 0x7, 0x7, 0xf, 0x3, 0x3, 0x3b, 0x3f, 0x3f, 0x2f, 0x3b, 0x3f, 0x3f, 0xf, 0x2b, 0xb, 0xb, 0x3b, 0xf, 0x7, 0x2f, 0x2b, 0x7, 0x2b, 0x2f, 0x3b, 0xf, 0x3, 0x7, 0x7, 0x3, 0x3, 0xb, 0x3, 0x3f, 0x3f, 0xf, 0x2f, 0x2f, 0xf, 0x3b, 0x2f, 0x2b, 0x3b, 0x2b, 0x2b, 0xb, 0x7, 0xb, 0x7, 0xb, 0xf, 0x3, 0x3, 0x2f, 0x2b, 0xf, 0xb]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0x1b1b1b030303]
def goalM : Nat := goal_260 &&& dom_260
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x44be82e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888888880000000088880000888800000088008800880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc73471274ad2b4adfeff9efcfdad6b5bf777f7375bf7bdad
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x300fdb00ec97f03f000243008087701b0ca000be12000d80
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc232a1b9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_233 roots_233 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_260 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_233 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_260 goalM u ys) : RunD dom_260 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_260 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_260.map (· &&& dom_260)).sublists.all
  (rootCheck dom_260 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_260 roots_260 goal_260 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_260

theorem low_260 : Lower dom_260 roots_260 goal_260 4 := S_260.noCircuit

def dom_262 : Nat := 0xa0a0a0a0a0a0a0a
def goal_262 : Nat := 0xa000a000000080a
def roots_262 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_262 : Lower dom_262 roots_262 goal_262 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 9, 11)] (by decide +kernel) (by decide +kernel) low_182

def dom_273 : Nat := 0xa0a00000a0a
def goal_273 : Nat := 0xa000000080a
def roots_273 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_273 : Lower dom_273 roots_273 goal_273 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808, 9, 11)] (by decide +kernel) (by decide +kernel) low_181

def dom_279 : Nat := 0xa0a0a0a
def goal_279 : Nat := 0x80a
def roots_279 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_279
def pairsG : List (Nat × Nat) := [(9, 11), (9, 1), (17, 1), (27, 11), (19, 3), (19, 11), (25, 11), (17, 3), (9, 3), (25, 1), (19, 1), (27, 3), (17, 11), (25, 3), (27, 1)]
def r1sG : List Nat := [0x9, 0x9, 0x11, 0x1b, 0x13, 0x13, 0x19, 0x11, 0x9, 0x19, 0x13, 0x1b, 0x11, 0x19, 0x1b]
def r2sG : List Nat := [0xb, 0x1, 0x1, 0xb, 0x3, 0xb, 0xb, 0x3, 0x3, 0x1, 0x1, 0x3, 0xb, 0x3, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x131313010101]
def goalM : Nat := goal_279 &&& dom_279
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb18eb449
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000a000a008080808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fbf35a5cc38
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x834b9f9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_279 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_279 goalM u ys) : RunD dom_279 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_279 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_280 : Nat := 0xa0a0a0a0a0a0a0a
def goal_280 : Nat := 0xa000a000000080a
def roots_280 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_280
def pairsG : List (Nat × Nat) := [(51, 59), (9, 41), (49, 57), (9, 11), (27, 59), (35, 43), (25, 57), (33, 41), (9, 1), (17, 1), (27, 11), (35, 3), (33, 1), (19, 3), (35, 59), (25, 59), (33, 57), (33, 43), (19, 59), (9, 43), (9, 57), (17, 57), (49, 59), (35, 41), (25, 41), (19, 11), (35, 11), (33, 3), (25, 11), (51, 57), (17, 3), (9, 3), (51, 43), (49, 41), (27, 43), (27, 57), (35, 1), (25, 1), (19, 1), (51, 3), (49, 1), (27, 3), (17, 59), (9, 59), (33, 59), (17, 41), (17, 11), (49, 43), (33, 11), (35, 57), (25, 43), (19, 43), (19, 57), (51, 41), (49, 3), (51, 11), (27, 41), (25, 3), (51, 1), (27, 1), (17, 43), (19, 41), (49, 11)]
def r1sG : List Nat := [0x33, 0x9, 0x31, 0x9, 0x1b, 0x23, 0x19, 0x21, 0x9, 0x11, 0x1b, 0x23, 0x21, 0x13, 0x23, 0x19, 0x21, 0x21, 0x13, 0x9, 0x9, 0x11, 0x31, 0x23, 0x19, 0x13, 0x23, 0x21, 0x19, 0x33, 0x11, 0x9, 0x33, 0x31, 0x1b, 0x1b, 0x23, 0x19, 0x13, 0x33, 0x31, 0x1b, 0x11, 0x9, 0x21, 0x11, 0x11, 0x31, 0x21, 0x23, 0x19, 0x13, 0x13, 0x33, 0x31, 0x33, 0x1b, 0x19, 0x33, 0x1b, 0x11, 0x13, 0x31]
def r2sG : List Nat := [0x3b, 0x29, 0x39, 0xb, 0x3b, 0x2b, 0x39, 0x29, 0x1, 0x1, 0xb, 0x3, 0x1, 0x3, 0x3b, 0x3b, 0x39, 0x2b, 0x3b, 0x2b, 0x39, 0x39, 0x3b, 0x29, 0x29, 0xb, 0xb, 0x3, 0xb, 0x39, 0x3, 0x3, 0x2b, 0x29, 0x2b, 0x39, 0x1, 0x1, 0x1, 0x3, 0x1, 0x3, 0x3b, 0x3b, 0x3b, 0x29, 0xb, 0x2b, 0xb, 0x39, 0x2b, 0x2b, 0x39, 0x29, 0x3, 0xb, 0x29, 0x3, 0x1, 0x1, 0x2b, 0x29, 0xb]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x131313010101]
def goalM : Nat := goal_280 &&& dom_280
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4baa1035
  | 4, 0 => 0xfe4633f9e07e6557dd15c959d656de7d8b42cc3b3f517d0a22d1fcb7
  | 5, 0 => 0xf57807b5bfffe9aba9a6115796a4f002933c540474dc751e
  | 6, 0 => 0x2b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x9823
  | 4, 0 => 0x97654c9324a9724dc964963047321497424
  | 5, 0 => 0x76314b976359763250c96340a9764097324
  | 6, 0 => 0x97634
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0808a0a0a0a0a0a0000a0a0a0a0a000a00a0a0a0a08080808a0a0a0a00000000a0a02000a0a0200a0a00000a0a0000a000a000a000a00a000a000800080080a080a080a080a80808080808080800a000a000a000a00000000a0a0a0a000000000000a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3ffffbffbff3ff7afffff7ff7fe7fef59fcf377f7bb7bbffb7ee4f7cbb1df2d6271c8c99661ac52fffcefeff37ca75ffff9cfdee6c94caa2c1028b2446215684800106000002087dfbf7df6ee77eb55b7405ba4d08d863d3efd74dbb9dea95d8e3736699e53ad000008008018010a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x39ffff47fffff67fb13ebc0f21ffc0f7e37ff81e6fff89ffcffffa3fffffb3fd89f5e0790ffe07ba1323c0a21f5c0d70024381040eb80abc6fff03cdfff13ff8dffe079bffe27fdecddff5de4eff39a59bbd0bbc9dd87239000fc32000ec02760a1f86f001f844ec143f0de003f08
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x12440050818a100122061840c1080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 14 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 0 = true)
def wireS (i : Nat) := if i < 14 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 14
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
  | 4 => 22
  | 5 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfede443ded3db8c8d8f88762b1b435cdb0bf0caa961aa0828febbae98ba72d6e6e38352d6dd94b5f6ab4ee446119f7ee5db15bf04ce250c23dd49cb02b02ffc9296b79bd157f0deb10874d800f0633ac0b0b9ad707047e6c
  | 5, 0 => 0xf373f1a7cba59896c1322582b1cd926fa36443739aba919691ba0a628f6261f9790744a9701f82bb654eea4464d52c795a008c8350c5ef864cda277d4c5f728946124594409e00172b02ffc9184535cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x451a895908744142768a69
  | 5, 0 => 0x3300003043330430020
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_182 roots_182 5 s ws hint
  | 1 => checkCutEntry dom_233 roots_233 4 s ws hint
  | 2 => checkCutEntry dom_262 roots_262 6 s ws hint
  | 3 => checkCutEntry dom_273 roots_273 5 s ws hint
  | 4 => checkCutEntry dom_279 roots_279 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_280 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_182 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_233 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_262 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_273 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_280 goalM u ys) : RunD dom_280 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_280 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_280.map (· &&& dom_280)).sublists.all
  (rootCheck dom_280 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_280 roots_280 goal_280 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_280

theorem low_280 : Lower dom_280 roots_280 goal_280 7 := S_280.noCircuit

def dom_306 : Nat := 0xa0a00000a0a0
def goal_306 : Nat := 0xa020000080a0
def roots_306 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_306
def pairsG : List (Nat × Nat) := [(13, 45), (13, 15), (39, 47), (39, 7), (39, 37), (13, 5), (13, 47), (13, 7), (13, 37), (39, 45), (39, 15), (39, 5)]
def r1sG : List Nat := [0xd, 0xd, 0x27, 0x27, 0x27, 0xd, 0xd, 0xd, 0xd, 0x27, 0x27, 0x27]
def r2sG : List Nat := [0x2d, 0xf, 0x2f, 0x7, 0x25, 0x5, 0x2f, 0x7, 0x25, 0x2d, 0xf, 0x5]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xd0d0d050505, 0x272727050505, 0x272727070707]
def goalM : Nat := goal_306 &&& dom_306
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf3566f90
  | 3, 0 => 0xfb1c3404cd70d11badef5517aabd8aadaa542a8c9884d33a955308d085db57ba792540356568dbb163babe585f71fbf35c40318952483dc650e1a6344ae82c6c46d5afac448aff5840dc6b4c379917f33293c8712687aea9252a15bf1bee631713b8804b1345e2d212ec13eb1174b2e71086b5e108caff58
  | 4, 0 => 0xfb1c3404e2982109d635d3cacc5139b4b150da79adef5517aabd8aadaab56876a9ebb6f7a9b649cba3931d2b9ade1403955308d093a7b2038f60043f8c8aa51f8c6fb7368af0814d89fb885b792540356cd0728e66880e8061c08a285c40318956458a5d44ec3d4244228bc33d47e43b3bfefefe3af492d73a1619d13514e8cf318f3d2a2cfbe0062b0927af2a6b8dfd2a2680e626c179eb24ab97f41c3bb913159ea5d21537bd2e1156f80e1086b5e10f33ba62
  | 5, 0 => 0xaabd8aad3a1619d12b0927af26c179eb1086b5e1
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7152
  | 3, 0 => 0x7da18e16d537cf14df51036d520df544355004d54cf381e54df551381520d6402375538d540037d520df6153
  | 3, 1 => 0x7c814e154a381540df55037d420e040537d014df650354808e154e320508e054f37d53cdf5493
  | 4, 0 => 0x7d549047d540d485f55047d540c455340247d540847db55047d54c8489f55047d034547d540b47d020547de4d0489f405401f548355340e4
  | 4, 1 => 0x5502024895402489f54847d540347de40d47d75504015202379b55047d540648a1550401f54f37da54847d540e47d5407481540d47d52054
  | 4, 2 => 0x1f20537dd55047d540547d520647de54d4020550301f55037d538847d520748df5504552402485f548401f4053
  | 5, 0 => 0x1f55037d540d47d5408489f550401f5483
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000800080800000000080000000800080000000000020a0000020a020200000a0a02020000020a020200000202020200000000020000000200000a0000000a000800000808000200000002000000000a0a000000000a0800000000020a0
  | 1 => 0xa0a000000000a0800000a080a08000008080a08000008000a08000000000a0200000a020a0200000a000a02000002020a0000000a0a0a0000000a080a0000000a000a00000002000a0000000000080800000a0a08080000080a0808000008080
  | 2 => 0xa0a00000a080a0a00000a000a0a000008080a0a000008000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe1ce1c000000fff1e31e31e30001e3e1ce1c0001e31e31e3
  | 1 => 0xe1cfffe1ce1ce1c1e31e31e31e31e31e31e3000fffe1ce1c
  | 2 => 0xffffffe1ce1c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x446044446044bb9fbbbb9b313112019b848a930caa48a8a8
  | 1 => 0x3556cf6cf647245f77757b75eef6cf647245245ceecee4ce
  | 2 => 0x7df7577df757
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 36 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 36 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 36 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 36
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_306 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_306 == dom_306) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_306 goalM u ys) : RunD dom_306 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_306 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 30 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 30 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_306.map (· &&& dom_306)).sublists.all
  (rootCheck dom_306 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_306 roots_306 goal_306 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_306

theorem low_306 : Lower dom_306 roots_306 goal_306 6 := S_306.noCircuit

def dom_307 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_307 : Nat := 0xa020a020002080a0
def roots_307 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_307 : Lower dom_307 roots_307 goal_307 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_306

def dom_318 : Nat := 0xa0a0a0a0
def goal_318 : Nat := 0x2080a0
def roots_318 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_318
def pairsG : List (Nat × Nat) := [(13, 15), (29, 21), (23, 7), (23, 21), (13, 5), (31, 15), (13, 7), (13, 21), (23, 15), (29, 15), (31, 7), (31, 21), (29, 5), (23, 5), (29, 7), (31, 5)]
def r1sG : List Nat := [0xd, 0x1d, 0x17, 0x17, 0xd, 0x1f, 0xd, 0xd, 0x17, 0x1d, 0x1f, 0x1f, 0x1d, 0x17, 0x1d, 0x1f]
def r2sG : List Nat := [0xf, 0x15, 0x7, 0x15, 0x5, 0xf, 0x7, 0x15, 0xf, 0xf, 0x7, 0x15, 0x5, 0x5, 0x7, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d050505, 0x171717050505, 0x1d1d1d050505]
def goalM : Nat := goal_318 &&& dom_318
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc7f8021b3383002b0427826a3a8f3cb9adf01f99a5d82fb87a4cd476ef0c87f4ea1f9fe420875a3
  | 4, 0 => 0xfc7f80219adf01f9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8653875385136503863383239633654383136303
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a02020a0a00000a080a080a000a0008080808080800000202020202000200000a000a00000a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffff2effffdef3ad2cad2c52d352d3210c00d1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb89a088a4765032147650000b89a0000fcdef775
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 10 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 0 = true)
def wireS (i : Nat) := if i < 10 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 10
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_318 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_318 goalM u ys) : RunD dom_318 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_318 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_318.map (· &&& dom_318)).sublists.all
  (rootCheck dom_318 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_318 roots_318 goal_318 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_318

theorem low_318 : Lower dom_318 roots_318 goal_318 5 := S_318.noCircuit

def dom_327 : Nat := 0xaa000000aa
def goal_327 : Nat := 0x20000000aa
def roots_327 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_327
def pairsG : List (Nat × Nat) := [(33, 37), (39, 7), (39, 37), (35, 3), (33, 1), (35, 37), (33, 3), (35, 7), (33, 5), (35, 1), (39, 3), (39, 5), (33, 7), (35, 5), (39, 1)]
def r1sG : List Nat := [0x21, 0x27, 0x27, 0x23, 0x21, 0x23, 0x21, 0x23, 0x21, 0x23, 0x27, 0x27, 0x21, 0x23, 0x27]
def r2sG : List Nat := [0x25, 0x7, 0x25, 0x3, 0x1, 0x25, 0x3, 0x7, 0x5, 0x1, 0x3, 0x5, 0x7, 0x5, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x272727010101]
def goalM : Nat := goal_327 &&& dom_327
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb52dbf26
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000a0000000a08800000088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe6036eae
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x95cd394ca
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_327 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_327 goalM u ys) : RunD dom_327 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_327 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_327.map (· &&& dom_327)).sublists.all
  (rootCheck dom_327 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_327 roots_327 goal_327 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_327

theorem low_327 : Lower dom_327 roots_327 goal_327 4 := S_327.noCircuit

def dom_328 : Nat := 0xaa00aa00aa00aa
def goal_328 : Nat := 0x200020002000aa
def roots_328 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_328 : Lower dom_328 roots_328 goal_328 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_327

def dom_337 : Nat := 0xaa00aa
def goal_337 : Nat := 0x2000aa
def roots_337 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_337
def pairsG : List (Nat × Nat) := [(17, 21), (17, 1), (23, 7), (23, 21), (19, 3), (17, 5), (17, 3), (19, 7), (19, 21), (23, 3), (19, 1), (23, 5), (17, 7), (19, 5), (23, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x17, 0x17, 0x13, 0x11, 0x11, 0x13, 0x13, 0x17, 0x13, 0x17, 0x11, 0x13, 0x17]
def r2sG : List Nat := [0x15, 0x1, 0x7, 0x15, 0x3, 0x5, 0x3, 0x7, 0x15, 0x3, 0x1, 0x5, 0x7, 0x5, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x171717010101]
def goalM : Nat := goal_337 &&& dom_337
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7218e5bf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000a000a0880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe5066f9c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x425cd692d4
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_337 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_337 goalM u ys) : RunD dom_337 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_337 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_337.map (· &&& dom_337)).sublists.all
  (rootCheck dom_337 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_337 roots_337 goal_337 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_337

theorem low_337 : Lower dom_337 roots_337 goal_337 4 := S_337.noCircuit

def dom_347 : Nat := 0xaaaa0000aaaa
def goal_347 : Nat := 0xaa20000088aa
def roots_347 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_347 : Lower dom_347 roots_347 goal_347 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 33, 37)] (by decide +kernel) (by decide +kernel) low_306

def dom_353 : Nat := 0xaaaa0000aaaa
def goal_353 : Nat := 0xaa20000088aa
def roots_353 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_353
def pairsG : List (Nat × Nat) := [(9, 41), (9, 11), (13, 45), (35, 43), (33, 37), (13, 15), (39, 47), (33, 41), (9, 1), (39, 7), (39, 37), (13, 5), (35, 3), (33, 1), (9, 45), (9, 15), (35, 47), (33, 43), (9, 43), (13, 47), (33, 45), (35, 37), (9, 5), (13, 7), (35, 41), (39, 43), (35, 11), (33, 3), (13, 37), (13, 41), (35, 7), (9, 3), (39, 45), (13, 11), (33, 5), (39, 15), (35, 1), (39, 3), (39, 5), (13, 1), (9, 47), (33, 47), (13, 43), (9, 37), (35, 45), (35, 15), (33, 7), (33, 11), (9, 7), (35, 5), (13, 3), (39, 41), (39, 11), (39, 1), (33, 15)]
def r1sG : List Nat := [0x9, 0x9, 0xd, 0x23, 0x21, 0xd, 0x27, 0x21, 0x9, 0x27, 0x27, 0xd, 0x23, 0x21, 0x9, 0x9, 0x23, 0x21, 0x9, 0xd, 0x21, 0x23, 0x9, 0xd, 0x23, 0x27, 0x23, 0x21, 0xd, 0xd, 0x23, 0x9, 0x27, 0xd, 0x21, 0x27, 0x23, 0x27, 0x27, 0xd, 0x9, 0x21, 0xd, 0x9, 0x23, 0x23, 0x21, 0x21, 0x9, 0x23, 0xd, 0x27, 0x27, 0x27, 0x21]
def r2sG : List Nat := [0x29, 0xb, 0x2d, 0x2b, 0x25, 0xf, 0x2f, 0x29, 0x1, 0x7, 0x25, 0x5, 0x3, 0x1, 0x2d, 0xf, 0x2f, 0x2b, 0x2b, 0x2f, 0x2d, 0x25, 0x5, 0x7, 0x29, 0x2b, 0xb, 0x3, 0x25, 0x29, 0x7, 0x3, 0x2d, 0xb, 0x5, 0xf, 0x1, 0x3, 0x5, 0x1, 0x2f, 0x2f, 0x2b, 0x25, 0x2d, 0xf, 0x7, 0xb, 0x7, 0x5, 0x3, 0x29, 0xb, 0x1, 0xf]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x212121010101]
def goalM : Nat := goal_353 &&& dom_353
def NN : Nat → Nat
  | 3 => 3
  | 4 => 29
  | 5 => 50
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc3b79358b67ca8af225f6dd2
  | 4, 0 => 0xfc2b8010fb8df353f69ad881eb4b6122e2bc9b18e1614cd3d2dfd480cf86a902c6fcc112a79f07e09dd6d219995a8055976fa73384fd13dc827db3bf7fb51aa3795e765d71028bc76281a9c75e9daef74df96d4f44324c8e359ddac82dca07202c02db0828fbbf491a7add4916b0f0d213e824e5
  | 5, 0 => 0xf6cc6fe7f1eb1df6e83497eae11ffe15e06ff5fed4a527b6d2fe3400d1ef13fecfe89268ce0b192ecbf6cd80bbc50ae9bb88f691bafb94aab39fb6c5b3022a08aca05fa3a49151f59d454c529cbcf1e29c9c0c9b98c8fa8e94e9822b8ca455ab861e5b097e58625c79dc109875fc98356afb5d8a69731e4a6537bd7f5fa55994591191e1578a15765495401d50ceb70a4c57a0b24a8634543fb65a7739f1ea74349936252df5cbb729abc76021cabb601df178af16558be61394161711d93a2206fbb99a027f67d6
  | 6, 0 => 0xedc5cc93e9497acfe56a026cb9f39e8ba95f54ab8a726ab564149658426b9e37226f943f0c0976d2
  | 7, 0 => 0xf9dfd4ec
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2785639df50e77cc3
  | 4, 0 => 0x9df6d0465124349df70649e57ce47dd44347d938344491c349df71247d838349e37d949df44449e67d149dd44949d938948df70349d54494
  | 4, 1 => 0x9d8389470e24349ce24749df70d49df5ce495f44349df60b49e57cf49e47dd481c44249e579149e544949df44a4
  | 5, 0 => 0xa6771125409e57d1481f7110d647dc44359df71101407d94434a677dc39689dc44959dc449216789f7115a687dc45677de70e59df6510d677dc38959e479c456791c4495
  | 5, 1 => 0x9df799456a9df7115a5f7110d677d94495a277d945677dc38350278df711f79c44357dc4490d687dc443502770e252791f65157dc4d10d678df7115a6779c45677dc4455
  | 5, 2 => 0xa677db45677dc44850277dd45277dc4d1501c4490d009df64e4a277da45409d12474a2791f716781f7115a677d945699df71050277d839007dc38349dc4490d677dc4415
  | 5, 3 => 0x7dc44309409d94494
  | 6, 0 => 0x9df79c45677dc4495a277dc456791f71150277d945007dc44349df7110d409dc44940277dc39299df7115
  | 7, 0 => 0x9df7114
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88800000880022220000222222220000220022200000220022000000220002020000222200aa000000aa00aa0000000000a0000000a0002200002222002200000022000a000000aa00000000aaaa00000000aa000000000022220000000000aa
  | 1 => 0xaa000000aa00aa0000000000a8a800008888a0a00000a0a0a0a00000a000a0a000008080a0a0000000008a8a00008a8a8a8a0000000088aa000088aa88a8000088a8888a000088aa88880000aaaa8888000088aa888800008888888800008800
  | 2 => 0xaaaa0000aa88aaaa0000aa00aaaa00008888aaaa00000000aaa80000aa88aaa00000aa00aa880000aa88aa8800008888aa8800000000aa200000aa20aa000000aaaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7000d204000c81173e1ae37ba6de2e7c35c6f74db850d82b0ccc9270a1b056199924f173e1ae37ba6dfd793ea7999b6c7af27d4f3336d87000d204000c81173e1ae37ba6de061020409104842f2144d3330980a1b056199924e14360ac333249c286c15866649380000000000000
  | 1 => 0xa1b056199924e00000000000001d183ca3908b243c04eb32880e647809d665101cc8e001a408001901c0034810003207bfb7dcf77f7dbf5e4fa9e666db1ebc9f53cccdb61d183ca3908b247af27d4f3336d87e7bf7efdbbedee8c1e51c845921d183ca3908b243a307947211648
  | 2 => 0x1ffffffffffffffffffffffffffffaf27d4f3336d8f5e4fa9e666db0fcf7efdfb77dbde86f5d96667b3bf3dfbf7eddf6f7460f28e422c90e8c1e51c845920286c158666493850d82b0ccc927
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa14e140c1f00d4a86354c5c1b65440c009898224a881801313044951020024220810aa803508500a6053a47a6c701f8800080010200410069088a1c01c208823504180b4411046a083016882740f4c8c03b00efc1fd99817645428028100200891006a002014802740f4c8c03b00
  | 1 => 0xb16e164e3f81de205c048c7d0336aff95ef5feb3f437b4d50f9ce74807612207388e905ec2542e719d000d80881ca22a7de7baef8fb3eb100e00461e0193dfbffb7bbefdeabf7b76f77cf3d77e7fececfbb6aefcffd9d9f76d5df9ffb3b3eedaaaf3956747c93550a70a060f806a
  | 2 => 0x177fcaffeff5bfec5f859b9fe27fddff2bffbfd6ff103e02667e89bb77fcaffeff5bfec5f859b9fe27fddf72bef9fd2efbbee57df3fa5de205c048c7d0336d5fa79bbfe67ffff7ffefdffbef
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2440800081000001840800061010001840000051020001440000021040000840800021010000840000000040000000c0000002000000040000000
  | 1 => 0x5000881134082001123081044062040d12080828062020a008808180220200130410004910200120408000e10400028410000a10200028404000a100
  | 2 => 0x34408204d0124813400520451038811400a204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 43 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 43 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 43 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 43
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
  | 4 => 76
  | 5 => 123
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc855ccebc8521f74c30e1e51bfd975b7bea5d14cbdb917acbc0464e8b4f05f25ae0f0f36adef6fe3aa179a46a95f54ab9fdd6bbf9bb675039784c80a9374f8e492cc72648f0104438d12321a8b0ff7728a726ab5861e5b09857f4fe3855bcac07e8953937d78e6b87c4e8c1b7808990e7788be12774dac6c74f0fab1669d8bcd6269a81f5c7138e558ffc5e458e4b53d585172834b6e2c664aa4ef134412b5de426b9e373fc7adeb3bb9334f3964888d365620633058a3612f81f1942f46dfee2cea2e332ca4d5b726adbbe724bb6dc4226f943f1e96bf4f1bfbc72f1a479e721611e5ac144bb5a5137e7bc40f4ad5f60e0b7c8108ffb5510644e0f702e2631b
  | 4, 1 => 0xfe9ab557facf48daf9dfd4ecf15dbc0fe851d6e3e6ef0d31e6bb16a3e49e0939dbe0dd3adad33ee2d29b1bc4ceaa2454
  | 5, 0 => 0x8693e4c9857f4fe38437330e834e693182a29d4b8258f14f7f69d0f67e7a32957b449d567a0452b0774dac6c75e3c42a74e8f5c671c7e2246de3e7546d592a9d6cf73f926b6127a36a3cb311690cf64a6639da1e6414965863525f39603e14885cee10055c26098d521c4db550efd80f5013f4b24ef8febf4b4e47714a40a91944825c154435507c43c66fd8438e0740426942ee3beb0e14365195de33eb53c733da8bac332de2152fc843e32a1480a029b57a32299a4d1a289b2a62266575af264d42d625581e091dca83d11d6ad2bf17267a921596e16d14ec200c137f9ff1111a8fa90f06654e0df9c1bf0d3b17460a15813706f2324102e2631b0174f7f6
  | 5, 1 => 0xfe895a83fdebc066fbf692cafba98731f9dfd4ecf6a875cdf22c2409ef1e5b7deed1cce5ee4caba6ebbbf652eb271597ea19773fe9497acfe6f62849e6bb16a3e65d876ae4e0eb17e45e64e8e2835ddee1c4b365dfa1edf9dd53f78fd9cab89ad8e1fce2d60af604d0900adccb5535afc7709d74c731cafcc6ff98d0c2ff1fb0c2d647c5b3ecf0eeb24c609db2437f8fb1d6ad25add00ed9ab761289a9f09676a8d1f2c4a844e106a7038ed8a6cb0067a4f4dc83a2bb3141a02704ef9fc60d989c5521cc9c123fee94c82e44935513ef91c3ec1c8c8928938be5ab328b9d07628b94c4788b2e39ca86cef66f
  | 6, 0 => 0xfbf692caf9dfd4ecc189b7ecbe6668f6a29b4c4c7e73cf855e3f371c493822d13ac29fe636de07ab21b0e9c61dca83d117b24b3d146246ba02c27e26
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x18209a0c108619b09766469061b1dc51d82200248d6614510c205238b6e34c20506d260d31248e20c38544708748e31f
  | 4, 1 => 0x19a10b31e84d699243
  | 5, 0 => 0x813cd0002ca0834960c73404833430d41cb34a4920123472c300e4820c659204000048f0cd1c049559535200f34d003
  | 5, 1 => 0x24080c454d0523c23474c708e2c100a54d48005649038d04a0d549234e3c04073521c104008248d412282007
  | 6, 0 => 0x1020820820820021c0082
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_203 roots_203 5 s ws hint
  | 1 => checkCutEntry dom_273 roots_273 5 s ws hint
  | 2 => checkCutEntry dom_306 roots_306 6 s ws hint
  | 3 => checkCutEntry dom_327 roots_327 4 s ws hint
  | 4 => checkCutEntry dom_347 roots_347 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_353 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_273 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_306 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_327 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_353 goalM u ys) : RunD dom_353 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_353 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
def RootG (s : Nat) := ((roots_353.map (· &&& dom_353)).sublists.all
  (rootCheck dom_353 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_353 roots_353 goal_353 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_353

theorem low_353 : Lower dom_353 roots_353 goal_353 8 := S_353.noCircuit

def dom_354 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_354 : Nat := 0xaa20aa20002088aa
def roots_354 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_354 : Lower dom_354 roots_354 goal_354 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_353

def dom_356 : Nat := 0xaaaa0000aaaa0000
def goal_356 : Nat := 0xaa20000000200000
def roots_356 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_356 : Lower dom_356 roots_356 goal_356 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 21, 23)] (by decide +kernel) (by decide +kernel) low_212

def dom_364 : Nat := 0xaaaaaaaa
def goal_364 : Nat := 0x2088aa
def roots_364 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_364 : Lower dom_364 roots_364 goal_364 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 17, 21)] (by decide +kernel) (by decide +kernel) low_318

def dom_365 : Nat := 0xaaaaaaaa
def goal_365 : Nat := 0x2088aa
def roots_365 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_365
def pairsG : List (Nat × Nat) := [(9, 11), (17, 21), (13, 15), (9, 1), (29, 21), (17, 1), (27, 11), (23, 7), (23, 21), (13, 5), (31, 15), (19, 3), (9, 15), (9, 5), (17, 5), (27, 15), (13, 7), (13, 21), (19, 11), (25, 11), (23, 15), (17, 3), (25, 21), (9, 3), (19, 7), (29, 15), (13, 11), (19, 21), (25, 1), (31, 7), (23, 3), (31, 21), (19, 1), (29, 5), (13, 1), (31, 11), (23, 5), (27, 3), (19, 15), (25, 15), (17, 11), (17, 7), (9, 7), (9, 21), (29, 7), (25, 5), (13, 3), (19, 5), (25, 3), (23, 11), (27, 7), (27, 21), (29, 11), (31, 3), (27, 1), (29, 1), (31, 5), (23, 1), (17, 15), (25, 7), (29, 3), (27, 5), (31, 1)]
def r1sG : List Nat := [0x9, 0x11, 0xd, 0x9, 0x1d, 0x11, 0x1b, 0x17, 0x17, 0xd, 0x1f, 0x13, 0x9, 0x9, 0x11, 0x1b, 0xd, 0xd, 0x13, 0x19, 0x17, 0x11, 0x19, 0x9, 0x13, 0x1d, 0xd, 0x13, 0x19, 0x1f, 0x17, 0x1f, 0x13, 0x1d, 0xd, 0x1f, 0x17, 0x1b, 0x13, 0x19, 0x11, 0x11, 0x9, 0x9, 0x1d, 0x19, 0xd, 0x13, 0x19, 0x17, 0x1b, 0x1b, 0x1d, 0x1f, 0x1b, 0x1d, 0x1f, 0x17, 0x11, 0x19, 0x1d, 0x1b, 0x1f]
def r2sG : List Nat := [0xb, 0x15, 0xf, 0x1, 0x15, 0x1, 0xb, 0x7, 0x15, 0x5, 0xf, 0x3, 0xf, 0x5, 0x5, 0xf, 0x7, 0x15, 0xb, 0xb, 0xf, 0x3, 0x15, 0x3, 0x7, 0xf, 0xb, 0x15, 0x1, 0x7, 0x3, 0x15, 0x1, 0x5, 0x1, 0xb, 0x5, 0x3, 0xf, 0xf, 0xb, 0x7, 0x7, 0x15, 0x7, 0x5, 0x3, 0x5, 0x3, 0xb, 0x7, 0x15, 0xb, 0x3, 0x1, 0x1, 0x5, 0x1, 0xf, 0x7, 0x3, 0x5, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x111111010101]
def goalM : Nat := goal_365 &&& dom_365
def NN : Nat → Nat
  | 3 => 2
  | 4 => 12
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e5c03792fec7423
  | 4, 0 => 0xfa5f9300c0115fd2b4da41d6b3f1162d91b640c657a4bcc44c30ef9c42df3125376b63fd3676c531333da5920f251e9f
  | 5, 0 => 0xf43a18afd059df28984091d4837b063574f301eb5f0415b5496982333df5b50b00e9e40e
  | 6, 0 => 0x8a055743
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb97364104
  | 4, 0 => 0x64204b8744b6324ba84485404b9544b85349640486304b6414cb964b5424
  | 5, 0 => 0xb86405db86450b8544086404cb8645b986450b96440b86340b6424
  | 6, 0 => 0xb8644
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaaa00aaaa8888aaaa0000aaa0aa00aa88aa88aa00aa00a8a88888a0a0a0a0a0a00000888888882222222200aa00aa002200220000aaaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3fffffffffffffffffffb3fbfb7ccdf2ffff67f7f6f99be5effdf2fbdb6edf77dfffe7fffefdfeef9fd7caeb6cbb65de7fd20f7d6291ba14ec9407b984c1e529d9080d710802c8636e8079e9148dc03922ff0c2dd6e47e180a0d4524d1268820001800010201100004c040483320d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20d04e4472f4aab9c3f5fe8efff9dd7001010011084022410682722397a555ce1babf433dece62841201c8061c9445387ebfd1dfff3baeb432fb4aad4fde580040400442100891c3757e867bd9cc5c791502f3084c675efb7f8dfe78daeeb1e4540bcc21319d7ff7f7ff77bdfeed
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10261025102210200040003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 14 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 0 = true)
def wireS (i : Nat) := if i < 14 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 14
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
def CN : Nat → Nat
  | 4 => 24
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd59dffbd04dc0d9ccc1d3b7ca8f5190c6055f29c2afbc218c25fea78bf3db278a055743821062bb820fb36b80800dff60deb8c64b608c2347931ede43f9c86243743d0237d323c72c2f4e690d819adc0d5ad65d06d0854f04a0d592020dcdb4
  | 5, 0 => 0xfba2d681ea054d15cf21da35cc8fb037cb190020bfc1524fb6a67d209ad2bbd28a05574350af99ea4e1d6fec3f0f3c542f48d929168477900dbd509e0b2b26a00419f397
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2681664075108173362885
  | 5, 0 => 0x22223502422003222
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_215 roots_215 4 s ws hint
  | 1 => checkCutEntry dom_279 roots_279 4 s ws hint
  | 2 => checkCutEntry dom_318 roots_318 5 s ws hint
  | 3 => checkCutEntry dom_337 roots_337 4 s ws hint
  | 4 => checkCutEntry dom_364 roots_364 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_365 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_318 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_364 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_365 goalM u ys) : RunD dom_365 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_365 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_365.map (· &&& dom_365)).sublists.all
  (rootCheck dom_365 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_365 roots_365 goal_365 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_365

theorem low_365 : Lower dom_365 roots_365 goal_365 7 := S_365.noCircuit

def dom_369 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_369 : Nat := 0xaa20aa20002088aa
def roots_369 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_369
def pairsG : List (Nat × Nat) := [(51, 59), (29, 61), (49, 53), (9, 41), (49, 57), (9, 11), (27, 59), (13, 45), (17, 21), (35, 43), (55, 63), (25, 57), (33, 37), (13, 15), (31, 63), (39, 47), (33, 41), (9, 1), (29, 21), (17, 1), (27, 11), (39, 7), (23, 7), (23, 21), (55, 53), (39, 37), (13, 5), (31, 15), (35, 3), (33, 1), (19, 3), (13, 61), (9, 45), (35, 59), (25, 59), (51, 63), (33, 53), (9, 15), (27, 63), (35, 47), (33, 57), (33, 43), (19, 59), (49, 61), (9, 43), (29, 63), (25, 61), (9, 57), (17, 57), (39, 63), (17, 53), (49, 59), (23, 63), (13, 47), (33, 45), (35, 37), (23, 53), (9, 5), (17, 5), (27, 15), (13, 7), (35, 41), (25, 41), (39, 43), (29, 57), (55, 61), (13, 21), (19, 11), (49, 21), (29, 53), (35, 11), (31, 61), (33, 3), (25, 11), (39, 53), (29, 45), (55, 59), (51, 57), (23, 15), (17, 3), (25, 21), (13, 37), (13, 41), (35, 7), (31, 47), (9, 3), (39, 45), (51, 43), (19, 7), (49, 41), (49, 37), (29, 15), (27, 43), (55, 47), (13, 11), (19, 21), (51, 53), (31, 59), (33, 5), (39, 15), (27, 57), (35, 1), (55, 21), (39, 3), (55, 7), (25, 1), (31, 7), (23, 3), (31, 21), (19, 1), (51, 3), (55, 37), (29, 5), (39, 5), (13, 1), (31, 11), (23, 5), (49, 1), (27, 3), (25, 63), (17, 59), (9, 59), (35, 63), (19, 63), (9, 47), (33, 61), (9, 61), (33, 47)]
def r1sG : List Nat := [0x33, 0x1d, 0x31, 0x9, 0x31, 0x9, 0x1b, 0xd, 0x11, 0x23, 0x37, 0x19, 0x21, 0xd, 0x1f, 0x27, 0x21, 0x9, 0x1d, 0x11, 0x1b, 0x27, 0x17, 0x17, 0x37, 0x27, 0xd, 0x1f, 0x23, 0x21, 0x13, 0xd, 0x9, 0x23, 0x19, 0x33, 0x21, 0x9, 0x1b, 0x23, 0x21, 0x21, 0x13, 0x31, 0x9, 0x1d, 0x19, 0x9, 0x11, 0x27, 0x11, 0x31, 0x17, 0xd, 0x21, 0x23, 0x17, 0x9, 0x11, 0x1b, 0xd, 0x23, 0x19, 0x27, 0x1d, 0x37, 0xd, 0x13, 0x31, 0x1d, 0x23, 0x1f, 0x21, 0x19, 0x27, 0x1d, 0x37, 0x33, 0x17, 0x11, 0x19, 0xd, 0xd, 0x23, 0x1f, 0x9, 0x27, 0x33, 0x13, 0x31, 0x31, 0x1d, 0x1b, 0x37, 0xd, 0x13, 0x33, 0x1f, 0x21, 0x27, 0x1b, 0x23, 0x37, 0x27, 0x37, 0x19, 0x1f, 0x17, 0x1f, 0x13, 0x33, 0x37, 0x1d, 0x27, 0xd, 0x1f, 0x17, 0x31, 0x1b, 0x19, 0x11, 0x9, 0x23, 0x13, 0x9, 0x21, 0x9, 0x21]
def r2sG : List Nat := [0x3b, 0x3d, 0x35, 0x29, 0x39, 0xb, 0x3b, 0x2d, 0x15, 0x2b, 0x3f, 0x39, 0x25, 0xf, 0x3f, 0x2f, 0x29, 0x1, 0x15, 0x1, 0xb, 0x7, 0x7, 0x15, 0x35, 0x25, 0x5, 0xf, 0x3, 0x1, 0x3, 0x3d, 0x2d, 0x3b, 0x3b, 0x3f, 0x35, 0xf, 0x3f, 0x2f, 0x39, 0x2b, 0x3b, 0x3d, 0x2b, 0x3f, 0x3d, 0x39, 0x39, 0x3f, 0x35, 0x3b, 0x3f, 0x2f, 0x2d, 0x25, 0x35, 0x5, 0x5, 0xf, 0x7, 0x29, 0x29, 0x2b, 0x39, 0x3d, 0x15, 0xb, 0x15, 0x35, 0xb, 0x3d, 0x3, 0xb, 0x35, 0x2d, 0x3b, 0x39, 0xf, 0x3, 0x15, 0x25, 0x29, 0x7, 0x2f, 0x3, 0x2d, 0x2b, 0x7, 0x29, 0x25, 0xf, 0x2b, 0x2f, 0xb, 0x15, 0x35, 0x3b, 0x5, 0xf, 0x39, 0x1, 0x15, 0x3, 0x7, 0x1, 0x7, 0x3, 0x15, 0x1, 0x3, 0x25, 0x5, 0x5, 0x1, 0xb, 0x5, 0x1, 0x3, 0x3f, 0x3b, 0x3b, 0x3f, 0x3f, 0x2f, 0x3d, 0x3d, 0x2f]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x111111010101]
def goalM : Nat := goal_369 &&& dom_369
def NN : Nat → Nat
  | 4 => 12
  | 5 => 92
  | 6 => 156
  | 7 => 65
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc5120acec07951bdbb2a7f19b4aa139da13995c48118aa9a77c750945a18ab9d50c751974cbe610931d9e3c316cf9a00
  | 5, 0 => 0xb83c3bbdb1744ab0ac807eecaa6c0573a90c7900a7c2edada5d3a540a48c8dc79c37efae9027488b8f4cc05f8d35ef168ab4602c8a9201f2855d10df80427ea67a483e8077a656ad7126f65370274e6d67dda61d5ee737535d3ba3285c8711995c78fec05c0635695a783373561ec60555e305e955798edf55747b0b53cebaae500d02524a393dda4a054e5946e573dd421c5e144194817a3a5a49cb39d26d313731583133f1fe37337834762f6f43e82ee609452e5e2cab28b9f05f23fb036222d5ba7f22bfaf3820a3b3ec18965fec15049063148ac6a2136542001227100b0e5d7f510d09671a09904fdd0916861c07a06a2407314edf02e5abb702c24818
  | 5, 1 => 0xfdf438f9fdb1e2a6f74292c5f33e3a3deb1fc182e93b2afbe5018c43e21c81d6e0314fe2dec44568de4a7ba7ddc91513dc3c12dcdbc2491bd7b9588dd64a5fc0d3681ff2d2ee5631cebeede4cbb1f893c9e2472fc95a6a95c764fc32c6eb3271c3dfc822c379fb9bbd4ea508bcd4db47
  | 6, 0 => 0x647ab7ca6425243d6332134262e177555fe456a15fcbb6cf5e7754d55d57de2159262f1c59067744582110a25792e09b576d36cf5563ba99536204f852e3f9e652da5e5e52ca670652934d4d527aa16a52509d45515516fb4de448e14b0852bd4a8e88fc49bfae35462234984504efc83f9412373f1a48763e3a75ba3ca1a3583aadf41239e1084c37f11f9937bb194a36f9674e367f9d8d3529176633b5a5003023d5772d46551f2c49924124af94f1231b30a6225093f3206c5dba1fb509671ec1c3381e7eba8c1e4de2e41c2e5edc1b5154a116b9f9d81310f6970f5ba8ab0cc4cc6f0c98f2fd0c6f38e20b2b8bfa0af9ba07088e2b74035496cb02352017
  | 6, 1 => 0xdb35211ada905021da3173a5d96decf6d86dea1cd5aa31fcd5a46ab8d28a691ad0e9f49cd05c593dcf466dc2cb4c43a9c77c54f0c68164b2c35bfc82c2e232c1c18d5e87bfabd2dbbf9d75d4b7270e54b1ff4e18afd6fbfdad19a5f4ab9eab70aa7f34bca66e1973a62b10c7a271a4ae9c07c94098aa5fce9543cf3b94ff2bc1933f658292dfa7b9922c4663921c25588fd6a7c38bffb3ce86a77f98858808e48518763484152f6e837f35bf7dee7f5d78a66de27820206e779843d4760896877603ce3f758eccc6752132f9714bacd16d351a8b6c565ef36c3ccc136ba611276b2c47666aa38b9e68f5ea5a68c8c627684efc66672f85b264ffb4d164def349
  | 6, 2 => 0xfefb295dfddbb2a9fbac199dfb9ab4c4fac4b60ff9e38a7cf84afc47f48d320af402b52ef3526762f302eaccf2d89da1f289210bee876506ee6c493ded525280ecb5171cecac0b0ce9e231bee7780d0ae588c450e48fe17ae2ea025ce2844146e0eeb9fddf437bf3dec9b232dcce618f
  | 7, 0 => 0xf5af9535ed9cd2a0eadf7c97e547cb9de1a0a9c6e0377b51de7b4196caf64111c737ba45c59e79d0bdc5fcc5b3c9a4e2b0838466ae75a304adc55538ad4b8b77a71ef8e2a2408e6da1eafae0a0a74df89ea4da6495033df79127db9b9040780d8e31a2fe8c9862898a9336bb88ce296088545f9f86c5563b83e80b3b7c004c5d7a1063aa74bf3df174457430734055b66e033efa6de9ac1a662797d160e10749609dfe9d5e25604c5ab3574b596d5bc75218ac62411a6d6e3ffaf6ba325308ad2a7aedbf27a808611eeda5a01d54652b1c5da3521a94383218faf7bd1733c399136a415b0e71ac760e222fe0070f37ad057b4093050176d20121d32500a80964
  | 7, 1 => 0xfa62c107
  | 8, 0 => 0xc8e49a4cb022830ba3ed6e748fde83055cb37c435b1a3bce4341173642c74d75209a85a71c41183908bc17b4
  | 9, 0 => 0x5e605c4a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7a5c78447eb4a0048cfd69e47eb4b85490fd69747ef8b8f47e5c78647cb4b8445a5c30448cfcb8f47eb4b8048cfd6964
  | 5, 0 => 0x119fb85a6d403d5a6c604500fdead2e3d40467e9cd8f500fcd931e01403f5a6498050119fb562b540467e98d8f500fd6a3406d40467e7cd8f500fd11b1e01403f5a88c80500f4d8f181140007ef4b8f400f4c8f1611403f6e647865
  | 5, 1 => 0xf5b991e11403f7a6ca8f5011a0ad446d404a7ecd69b5010519b1e01403f62b51805011a09b263d40467ec5693500fd1991e01401b263c304500b4c930c1140467e6498f5011a0a2363d40467ec56a25011a0a3363940467e88c8f5
  | 5, 2 => 0x129fad4c6d404682b519950119fad3649403f363c5805000233f5a5d00467eb4d91501056a336014046828cc8f50119fb1463d40467eb5198500fcc931e194023323c30450109fbd5a5d404682b4d9350119fb25a9d40447ef56975
  | 5, 3 => 0x119fb45a6d5fad466c480600fdb2d360140467eb4d8c50119fb6566d403d324c784500fdead4a6d403f526c78050001fbe5a5d00467eb4d8850119f9b1e31404680b519b500fdea5363d40467e6478b500f4f9b1e1140467eb518a5
  | 5, 4 => 0xdcd8f0c1140375a6430450119fb7323d40467eed69b500fd21b1e01403f5a90c8050119fad506d40467ee58ad5011a0a9363d40467ec56a950119fb6363d40467ed9699500fd9ad36014029363c304500fdb9b1e01403f6eb4c805
  | 5, 5 => 0x119fba5a6d403f5a9cd80500fd6a63601403f4680d8f50119fb65a69403f7ac8f8f5011a0ad526d40467edd8ad50001ead2e1100467eccd8f50119fb35a6540467eb4d875
  | 6, 0 => 0x7a8d09b1e11803d363c58458afdeb75a6da2bf7aa919b67eb96a33601a0bf7ab519968cfd6ac466da1bf7ac918f68cfdbad363d9fbd5eb519b67ef5bad3625a33f6ec969b686fde9b1e2da33f5a8ce1b67ef5699263d9fbd646c98f6
  | 6, 1 => 0x8cfd6ab446d9ead4684d8467ab4d8f1611a33f466c78e688fde9b263da23f7ab4c9367ef592d460d80467eb539b500fd69b260140467eb531b580fdead466d803f5a88d8057ef509b263d80007ef569747ef56a33605a33f6ab559b6
  | 6, 2 => 0x8cfd6a33639803f466c78058cfd8ad466da4c67eb4d93600fd6a33201633f5cb519b67eb55a3360180467e6c98f50119fad324d403f7a6c78c58cfd6ab364d803f7a6478b50119fa2363d40467eb511957ef56a1364d9fbd5aa4d826
  | 6, 3 => 0x8cfd69b263d9fbd5a6c98967ef569b1e31a33f64b4d9368cfd6a936019ead466c48467ef56991e2d9fbd646c78b688fdea3323da33f5a88d8f686fdeb7363da33f62b55a368cfd92d446d9fbd6eb4d8269519fad364d803d526c7845
  | 6, 4 => 0x8afdead364da5467eb519969319fa3363da1bf7ab518960119fa3323d5ead526c78467eb519b1e01803d6e6c784500f5bad32115fb25a8cd80682fdea9363da33f568cd8f68cfd6ab4665a33f64ad19b67af192d3611803f7ab4d8c5
  | 6, 5 => 0x11a0ad466d61bf7ac9523600fdeb7323d623f7a6c78b68cfd6a336419fbd78c8d8f68cfd6a3323da33f648cd8f67add69b1e11a0bf7ab549b67add92d36119fbd6eb4d8368cfdbad36018046828cd8f50119fb15a8d65467e8cd8f6
  | 6, 6 => 0x8cfd6a3426d803f5aa4d8058cfd69b1e2d9fbd5a8cd8d69319fb25a8da1bf7a6c98f67ef569b26099fbd6eb4c8f67ef5bb2363da33f4684d8f60119f9b1e2d5fbd5aa8d9367ef519b1e35a2bf7a8cd8f68cfd82d466da1bf7add92d6
  | 6, 7 => 0x7ac969b261180467ea4d8f582f56a33609a0bf7a6c98f600fdbad3601633f5aad49b67ef569b260d9fad4670d80694fd6ab466da33f5a6c98067ef56a332099fbd5a8ce9b600fde9f363d623f7aa4d8f600f4d931e11403d5a649845
  | 6, 8 => 0x8cfd6a33201803f5a90d8058cfdbad566da3c67e8cd8f686fdeb25a4da33f78c969b600fde99263d633f5a8cd89600f51991e115fbd5a8d08969519fad526d80467ed969b57ef569f363da23f7adcd8f688fdeb75a659ead364c7846
  | 6, 9 => 0x7ab51991e119eb2466c78469519fb75a6da0bf7a8cc8f69319fb75a6d80467ecd69b57ef519b1e0da0bf7ab4d9368cfd6a9363d80467edcd8f58cfd19b1e0180467edd6995
  | 7, 0 => 0x10dfbd64b51b0000fdea3323d403f7ab4d931ec01fbd64b4d93688fdead466c13807ab519b1e11803d64b519b08c020bf7a8cd8f600fdead466c1b000119fb75a6d40467eb519b00d0dfbd5a8cd8f70001fbd364c7a8000fdead324d40007a8cd8f08a0003d5a8cc845
  | 7, 1 => 0xfdead363c5b0088fdea3363d80447ef56a332c021bf7add69b60001ead526c228000fd6a3360140008cfd69b26a01fbd4684d8f60001fbd363c5ac586fdead466dc0008cfd6a236afdeb25a8cd8f70111fbd5a6c9b007ef56a3323d803f7ac919b1ec020bf7ab519b6
  | 7, 2 => 0xfdebc64b4db008cfd6a3363d803f7ab519b12c0233f64b519b67ef592d466c4b8000fdea9363d404a8cfd6a336c024c67eb519b688fdead466c7bc47ef592d466de1bf7ab552336e000467e8cd8f5000233f5a8cca8000f5bad361140467eb55a336c01fbd5a8d09b6
  | 7, 3 => 0x233f5aa4da8086fdea3363d803f7ab519b04d1623f7ab519b70111fbd5aa4db007ef56aa466d80007ab4d9308a021bf7ab4d93600fdeb75a6c7b007ef5bb25a6da1bf7ab519b06e022bf7ab519b68afdeb25a8cdb807ef56a9363d80007ef5b9b1ea0003f7add6995
  | 7, 4 => 0x223f7add69b6
  | 8, 0 => 0x3f7add69b500fdead526d40467eb519b588fdead466d9fbd5a8cd8f67ef592d466d803f7a8cd8f500fdead4665403f7ab4d93500f56a3361161bf7ab519b6
  | 9, 0 => 0x3f7ab519b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00aa00aa00aa00aa00aa000000aa00aa0088008800a800a800a800a800a000a000a000a000220022002222220022002200220022000a000a000aaaaa000a000a000a00aa0000aaaa0000aaaa0000888a0000888a00000000aaaaaaaa00000000222222220000000000aa00aa0000000000220022000000000000aaaa
  | 1 => 0x88a888a888a888a8888a888a888a88aa8888888888aa88aa888888888888aaaa888888888888888888808880888088002222222222222222222222222222220022202220222022202220222022202200220222022202220220202020202022220a0a0a0a0a0a0a0a020202020202aaaa020202020202222200aa00aa00aaaaaa
  | 2 => 0xaa00aa00aa22aa22aa00aa00aa00aaaaaa00aa00aa00aa00aa00aa00aa008800aa00aa00aa000000aa00aa0088008800a8a8a8a8a8a8a8a8a8a8a8a8a8a8a800a8a8a8a8a8a88888a8a8a8a8a8a80000a8a8a8a800a800a8a0a0a0a0a0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0000088aa88aa88aa88aa88aa88aa88aa0000
  | 3 => 0xaaaaaaaa00000000aaaa2220aaaa2220aaaa0000aaaa0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa88aaa8aaa8aaa8aa00aaa8aaa8aaa8a8a8aaa8aaa8aaa88888aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aaa0aaa0aaa0a0a0aaa0aaa0aaa08880aaa0aaa0aaa00000aa88aa88aa88aa88aa88aa88aa888888aa88aa88aa880000
  | 4 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa2220aaaaaaaaaaaa00aaaaaaaaaaaaaa0000aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa22202220aaaaaaaa00aa00aaaaaaaaaa00220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xad32e9eda7c8f55aa5df0f9a73e99715ad32e9eda7c8f55aa5df0f9a73e99715ac32e9eda7c8755aa1da0f9a73e196150c12e9e9a1c8744aa192048a53e08601001289c8204054028112000003e08400f324000446268114166d9b31a40b31bca120000406008110044d0b1020091114ff246025c7aea15c36ed9fbbf40b33bdad2060258788a15824cd0f9a70091315f60600ac406e0544b2e293b3b623b2a8a40200ac00480540a0c20392322192005bdd3e12d937caad5f35f465ccde69ea5385020048278a255625f025840e29aa091028008100c0080515040040c8010001000000000080000405000000080100520400004026000412209021840220a8
  | 1 => 0xc5afdfbb1d874caa99204ca5bf0c641ad7afdffb7d8f5daaddf0fda7bf9d7550d5afdfbb1d8f4caad9704ca5bf8c7415e5efdfbf1fe74cebbb294ebdff2e6e90c5afdfbb1d874caa99204ca5bf0c641005a9dda30505482891200400bf0c440f3a502044e278b35566dfb35a40f39bef3a502044e278b35566dfb35a40f39be5285020048270a255220f025840628aa5285020048270a255220f025840628aaf3a502044e278b35566dfb35a40f39be52050000482608251220b021840620aaffe0623597a9a3586ecddfff701b1b7df3a4020446278314566ddb35a40b39bcf3a4020446278314566ddb35a40b39bcff36e9ede7eef55eb7ff9fbbf7ebb7bd
  | 2 => 0x53cd161258378aa55e25f0658c1e69ea52cd161258370aa55a20f0658c1668ea52cd161258370aa55a20f0658c1668ea00c9161218110aa1480060440814484200c9161218110aa14800604408144842004814121010008008000040081040400c5ffdfbf9de7cefb9b224cadff4e6c30c5ffdfbf9de7cefb9b224cadff4e6c30c5bfdfbb9d87ceba99224ca5bf4c6430c5bfdfbb9d87ceba99224ca5bf4c6430c12e9e9a1c8744aa192048a53e08601521f9dca68765ca79332b0218fe6e4aa001f9dca68565ca7913220008fe4e482001b9dca28505ca3811220000be4c402ad7afdffb7d8f5daaddf0fda7bf9d755ad7afdffb7d8f5daaddf0fda7bf9d755
  | 3 => 0xa422c1ed26c83552a0ca0b9a332196155bfdff53ffb7fabf5f3dfc6dcdde6dff09f9ff53bf91fabb4d1d6c4c49dc4d575edffffbf9ff7eeffbb2f4efdff6eeeb5edffffbf9ff7eeffbb2f4efdff6eeeb5edffffbf9ff7eeffbb2f4efdff6eeeb0cdffffbf9df7eeff9b264cedff4eec30cdbfffbb9d97eebe99264ce5bf4ce4352df9fda78775ea7db32f0658ff6ecea52df9fda78775ea7db32f0658ff6ecea00df9fda78575ea7d93260448ff4ecc200db9fda38515ea3c91260440bf4cc4200db9fda38515ea3c91260440bf4cc425edffffbf9ff7eeffbb2f4efdff6eeeb0cdbfffbb9d97eebe99264ce5bf4ce430cdbfffbb9d97eebe99264ce5bf4ce43
  | 4 => 0xffffffffffffffffffffffffffffffffadfbffffbfd9fffbeddf6fde7bfddf57ffffffffffffffffffffffffffffffffadfbffffbfd9fffbeddf6fde7bfddf57adfbffffbfd9fffbeddf6fde7bfddf57feffffffffff7ffffbfafffffff7fefff6efd7ff7eff3ff7faeafbffbf37feffac7afdffb7d875daa9da0fda7bf1d655f6a7c3ed6eef3f77f2eafbbfb727bebfad32e9eda7c8f55aa5df0f9a73e99715a522c1ed26c8b552a4cf0b9a33299715
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x77ffe5852b85341784001077ee1104000090418403043401840010038411040040cd81052a852011840010536010040053ddc5852b85341784001057e4110400139545850b04341784001007e411040037b2658403043407840010278e11040037b2658403043407840010278e1104007f6fac4928c3481e0000207c7a202000776fa40128810016000000746a0000907fefac7ffecb48fee012a17e7bb2a8906c6fa879b8c348982012a0787aa220007f7fecc929c35c1e0000207cfe2120003732648001001406000000248e010000777fe4812981141600000074ee0100003732648001001406000000248e0100007f6fac4928c3481e0000207c7a2020
  | 1 => 0x9fdbddcffdbbd77c9fbe36fe5ff4f7659fff6fae79b8d3489e3a36ee7c7ae6619fff7feef9b9d35c9e3a36ee7cfee7619fff6fae79b8d3489e3a36ee7c7ae6619fc84d8a79b8d348983a36ee5870e6619f88000a78905248883a36ee0810e6616037b27586472cb767c5c911a78f199e6000905186472cb761c5c9118385199e6013905586472cb767c5c9118785199e6000905186472cb761c5c9118385199e60242230024428836041c901a00b089a6037b26584430cb607c44811a78e1186036c6ab252a4b349e0099706701b0a79007f6fbc4b2ce3497e0181207c7b2838003722340204200166018100240b0818007fffedcd2bc77c1f8400307ffe3124
  | 2 => 0xffbf327efad57adfee7bffefac9feffbffff6fbe7bfcfbcbfe7bffeffc7beefbff88001a7ad47acbe87bffef8811eefbff88001a7ad47acbe87bffef8811eefbff80001232d43883e07bffcf8001cedbff88001a7ad47acbe87bffef8811eefbffdbddcffdfbdffe9ffe7effdff4f7e7ff88904bfcd35efe89fe7eff8b94f7e7ffc8ddcbfdfbdffe99fe7effdbf4f7e7ff809043b4d31cb681fe7edf8384d7c7ffd3ddc7b5fb9db697fe7edfd7e4d7c7fcffffeded7bcffe1ff668f9fffef5a6fc93954dad5b4cb61ff668f98fe4f586fc809041a4530cb601f668d98384d5869fffffeffdbbd77c9fbe36fe7ffef7659f809043b493143481be36de0384d745
  | 3 => 0xff80801336d63ca3e1ffffdf8301dedf6f93905786473cb767dfed5f87855ddf6f801053800134b7011fed5e81844d57ffdbdddfffffffffffffffffdff5ffffffc8dddbfffffffff9ffffffdbf5ffffff88905bfed77effe9ffffff8b95ffffffdbdddfffffffffffffffffdff5ffffffc8dddbfffffffff9ffffffdbf5ffffff9b955fffdf7effffffffff8ff5ffffff88905bfed77effe9ffffff8b95ffffff93955fbfdf7cb7ffffffff8fe5ffdfff88955bffdf7efff9ffffff8bf5ffffff809053b6d73cb7e1ffffdf8385dfdfffc84d9a7bfcfbcbf87bffefd871eefbffc84d9a7bfcfbcbf87bffefd871eefbff80001232d43883e07bffcf8001cedb
  | 4 => 0xff88905bfed77effe9ffffff8b95ffffffc8dddbfffffffff9ffffffdbf5ffffff939057b6d73cb7e7ffffdf8785dfdffff7fff7b7ffbdb7f7ffffdff7efdfdfff809053b6d73cb7e1ffffdf8385dfdfffc8cd9b7ffeffebf9ffffffdb71feffff88801b7ed67eebe9ffffff8b11feffffc8cd9b7ffeffebf9ffffffdb71feffff939057b6d73cb7e7ffffdf8785dfdffff7fff7b7ffbdb7f7ffffdff7efdfdfffb7b277b6d73cb7e7ffffdfa78fdfdf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288000000008420000000420c000000210500000010818000000840800000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488400000024418000001220a0000008108000000408300000018420000000c20c0000006105000000308180000018408000000c2000000005108000000288300000014414000000a2060000005102
  | 2 => 0x2488300000124414000002420c0000011106000000708400000038414000001c206000000e102000000708000000034420000001a20a000000d103000000688100000028420000001420c000000a105
  | 3 => 0x4808300000234420000011a20a000008d104000004688180000234408000011a200000008c10800000460828000013440c000009a204000004d10000000260840000013041400000982000000049108
  | 4 => 0xc0490280006014800000300441000018022060000c011028000600880c000300440400018022000000a46102800022308140001098410000084920800004249030000212481400001a220c0000091106
  | 5 => 0x14029040000a014818000500a40a000280220800014011030000a008814000491840a000244c208000122490400009124814000311a40a000188d2020000c4610280006034814000301a4040001809208
  | 6 => 0x1c011010000e008800000689240a00034092080001a049028000a234814000511840a000284c20800014249040000a124818000509240a000280d20500014049028000a018820000500c40c0002806205
  | 7 => 0x1c249028000e028820000701440a00038092080001c049028000e018820000700c40a00038062030001c031010000e018800000700a41000038052050001c029000000e008820000700440a0003802203
  | 8 => 0x240290000012008818000891a404000448c20800022461028001113082000088924100004449205000220510400011028814000880c404000408d20000020031000000e130820000709840a0003849208
  | 9 => 0x2a2490300015048818000a81440c000500a20600024469028001223480c000911a404000488d200000242490300012034814000901a404000480a206000240490400012024814000900c40c0004805206
  | 10 => 0x1182490280055024818002a1a240c001500a206000a24610280051038820002881c40a0014409208000a204902800500348080028014410001400a2050009a0290000016344818000b09240c0005490206
  | 11 => 0x12a0110300094048818004a00440c002444c20800122029000009100880c004801a40a00234492050011a031018008d018800004680a40a00234052000011a011028008d00880c00468044040023402200
  | 12 => 0x22a0110300114028818006892040c0034449206001a224900000d1028818006881440a0034409205001a203103000d1014818006880440c0034049208001a024902800d0014820004a82440c0025410206
  | 13 => 0xc9202498306490028c18324800c60c19150d13060c8a80518306416124c182c0481c610151400a3050a8980498405412234c002a0909260a00454492060022a0710300115028818008a81240c0045408206
  | 14 => 0x4c0246898316416344c18b06892060c58058093062c014689831600a048c18b00500460c540280e3052a01401182868d1240c18342a1a260c1a124d13060d0920918306849008c18340a89260c19250d1306
  | 15 => 0xac004249834640e124c1a320701460d19038063068c81c029834640e008c1a32051a260d18024d13068a01402982c5002124c22280109260a99150d13064c82c0298326405344c19320282460c990140a306
  | 16 => 0x560d1124c1ab06880a60d5802805306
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 75 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 75 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 75 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 75 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 75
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
  | 4 => 12
  | 5 => 317
  | 6 => 981
  | 7 => 316
  | 8 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe6c9badf644f0c0f2cf8a0af2c387cecbcf8b0dc6e7f7af941402b887d62ad9537be14825be620c22e7c754225093f3
  | 5, 0 => 0x34925b6a33b5a5003300db2b323422e731ba59263110f2782ed350252e34036f2e269f602d46551f2b15d67a2ae53e952abb0d0029ee575727a80861273fa0c1272eebae271f74af26a5aaee2671ef2624b1cc7f249b278c248b2760243dbdf524215dcb2372cabc22c4314b215bb26520a4b5d61e7eba8c1e04f0cb1afdaea018ecb41e18608e8d181c962b174fa5a11679a5a71511d93413b40b1113a06ae1133a4150121aca9c11ad464a10dcad2310ab22f5103159341012a3b30f765ac30e71ac760e6cd46d0deecf1e09b6aa46096be24c08f2188b08e90eac086f44eb0833a25c057b4093050176d20478e32002bc6ed0027e25850121d32500a80964
  | 5, 1 => 0x665a422f665020c2662797d165bf5344657631d264def3496437c5c9640bccb66353cbcd60ff22e8609dfe9d602434dc5ff0d3815e605c4a5e1f87b05d2337095ca96d485c9c7e6e5ab3574b5aa4809859c79d3c58eb89ae5848d0fc5731f4625706c2ab568cf8ea551e1de055197f4854a4541f52c484335118ee885011ee464fcf81cf4ecf52a14e6450e74e1747e74d5367fb4d2690394a91b48c49bfae354945e474491880b548266dc047393bfb45dfddd445b1fe604504efc8421a56364169fb523d4f5c9f3d4866983d02f5a33c2245653b9345ad3b89331c3b0f695b3a7ca57a399dffa0381256a537e29b2937a53f1f374aeb113578ffc335263d58
  | 5, 2 => 0x9ab04cea99578e2798710c1097f98f3d977fc57c96c398309657f5e1964ea60b957d07d595033df79400e084933f658292e695a8922c466391d72af990d6229190cc3e718f45d44a8f14bc418f10c9238d1f1d888bf414a68b469381893056e888ce296088545f9f87d1427186c5563b84c96c2d83ea524a8370888981b9b205813fe844809576e67ee4d7097e3849137dbe7f527d8c8eca7d1511f77c9f089e7ba4531c7b1018957a02cf65796d46b77960daf2794b279c7820206e779843d4755c54b7749cc15c73f1840f7370968372a0471f703d62f46e2f91026e033efa6de9ac1a6d6a22f76ba611276aeec6e3690c7e4f6905d50468f79ac46845d54d
  | 5, 3 => 0xca79f3e8ca76290bca63dce5ca04a2deca002a27c8e0b373c77c54f0c6934983c60a6f77c5d7a248c4fbb2dac4d20537c2dc72afc28917b9c2181223c213874ac1e5f6d5c14a55dbc136c8c3bef7414cbed19ac8be9b86b1bcdc963bbcd29393bbb64305bb09b728ba55afeab9ee692eb9c8078db8f8cdf6b82c36d0b7c4466bb59af17db5569f68b4bfe701b1773af5b1332351b0b95990b09c4ce9b03c82ddb03055e5af9576a2af4497d1adc55538ad4b8b77acc2f7c5ac6820f5abe3461baaeb2a63aacc1429aa65195eaa173594a8a40979a62b10c7a5b14706a412c406a1ee164da1bd5127a18b6898a1119ed7a064fd359f934a869dd988e29c5c53b4
  | 5, 4 => 0xfdc3a384fdb78e66fd74ce26fd08aaf2fcfb0465fc3dfc0ffbc4324efb9c652ef9e38a7cf904a29af8cf8dcbf8bbed9bf81afc3cf8072333f7e9b92ff7cbf94bf6e3614af5e0a1acf5af9535f3526762f19660eff172f80ef10d7982eff22b88ee876506ee049166ed920744eb27110ee953977be79d29bce5bca009e59938fce542d648e2c6ba1fe2a45e70e29b9a04e29050e0e2844146de7b4196ddb048b7dd367ef6dd32cc5edcca741bdc50aa5adc170842dbdcd4a4d96f9d60d8f5d39fd780d713d5ee346ed574f4fed5746aadd4e74ca1d4d2e674d454f3f9cfdf2c15cf5a6c70cee0a2afcebc03cbcd5e549bcaa04e51
  | 6, 0 => 0xff968510fee1a690fd100f30f80032a0f5e5e9d0ef37e750ecdecec0e9deae80e35f2bb0e222fe00ddcbbad0dd4f2ce0db4f9370db357ba0d5a3e000d462aa70d0ed6030ced8f400ceaab500baec1de0b967b720b7fb2c00ab97b2a0aaa5e8709e6724b09ddd6db09736a240922086908bc17b408ae4fe208a90915087197940829b388080ef65007f8f6c90768ee0c0652fb9a061475da05c70b0e05993fac058bcba3056867c9053716f405140e32050f12b504bfe8e104aefb650489d4fd04461f2003b3fd23038bbdb703812828036b4241033a3362031f6fe10314b0ef02a311da023b5a6e01f6515c01bb56560148db74010e462b00dbe51d00d68263
  | 6, 1 => 0x1d1ceff81cd2227d1c4dd4f81c433f691c4118391c0dbd4c1bc735f51bb5a0041bb2abc91b7284f21b3bd6431b28930c1b2659be1ae5060c1ab0c4861a98f25b1a9438321a5454b31a1551ef192e2bd9192939bd1914838f18cd654918c72c111894133a184567841843097e17c93fbd17b4fa971766c425175d4123173574031733c39916bc66a716bbaa4216b755bc16997b4416429ce6161fb18316075213156036f2152254aa14af84561488f8911415524113f809d913d1e8ea13b40b11139fa089138943e41374057a1344ddcf133a415012ccfb9b128f60291280fc95121aca9c1179b08110ffe6c010e848861083533b106b1d5e10628299104773a6
  | 6, 2 => 0x2d65399e2d62f02b2d4ba6be2d26701e2c6866c62c37d6152bee9d052be7131b2bdf71ee2bca68092bc7df0b2b8f12dc2b8d2fa92b82abf02b4f9aa42b408be52b0d5f7d2aec158e2ad5d0e32acc82da2ac4668f2952d51928dc9a2728b031aa27aa500d272dbbf026df6f18269ef7d42618ff1b25e0845325c9a39b25c48d7b25b5be7b2589927524c77827248b27602470d91f2461e7e5245fa697240853c023cd94f62397c488232f8cef21c06a0521188fac20f83a4820eb4e0620cc82b2209a85a7204333f6202b054d1ffff9411f80ed961f4c47991f0ba4b91eeda5a01e5b56ed1e1591e91e0ee8af1df92e351de18d2c1ddd27331d7f64741d4bec3e
  | 6, 3 => 0x3cdfaf193cc081e73c811c813bcfcb4c3b8c42c63b6dbda03b61a5cd3b492d853af3f3df3aa1d99a3a6c46cc3a6b8cad3a44dccc39cb130b399dffa03944b24b380dc0a63801b59937cdbbfa37b4dbbf3784af3b375b53a1370370a336d0fff03656840036476e29363585f536347b85356ddb98356b990c353bc1bd3535f1b83490ab00341a30f73402bc6d33eaaa4d3329e4ca329ff9e0326671cb325308ad325169d83226301f31f9a21231d69ad031be8c8d31ad943a31269727312111a530a7d910307b845d306c8ec1302207663001ba9c2fa83da52f9420cf2f0e989b2ed350252ec017a52ebfaff52e6dfbd52e68ed092e1520a12df57e9c2d8f7929
  | 6, 4 => 0x4d840f3d4d6f98e24d5367fb4d15467c4cf92bc74cddd1a14bd199944bc777244b511a354b46ee294acda62a4abbb9534a2f8bec4974f0eb4925815f4914c3b048ff340548d87b1e483024044804dfe347edc47247b5e010472b044a470660e446ef518146e7241f46b795dd46b13a8946aee54f46351b8e462750df454f91e34547f87445332acf44e9a12e43fbdf3b43f5869643db899643cf76be4341173642c74d7542bbacea42998cc1423eb9c342049e1f41c8c72a41a1424d418ad45e41793127411a6d6e40f3ae903fefd3313fc72b0e3fba6ca03f901e333f5ef9613f4d614d3f1d67ea3f19758d3ec93eba3e5d40203de3765f3d42fb4a3cfae642
  | 6, 5 => 0x5d41d9815ce331725cc0d5c35cb8626f5cb37c435c75d43c5bfc0a7b5be446ad5b7dc42b5b757e4c5b2419415b1a3bce5aca9c4a5a3cb5b35a01e530597d5ebb596676c8592388fb59215a8858f7538558dbaab8586ea1b35827789057cfa52d57b0135557adaecf57a746e156cf87e556b28ac156a87830561c9fee54c0d4c854806a625465389b536c6a455320faad52a3f44f526a30255249447e52408ae25236ab7b5222b5b75206c98c51c35b85510cc4ea50cd7d06508ade205076f300505b52365046c67c5045826c5028da5a4fccfcbb4faff0144f565bc44f5026084f3a54104f31ee334f11434b4f08978a4e9eeb7d4e24995a4e2133fc4dfdd8fe
  | 6, 6 => 0x7007ffe96fabb69b6f9fbd566f23b3e26f1cc6436e6d41176e6c1cc36e5d5d606dfb363f6dcfa6f66d274fdc6c868b776c723bee6c5b191c6c4f90e06c2c09fe6ba5c5946b7a974a6b660b906b32a6f76af8c2bc6abd1e7e6a6133736a3ad90a6a13d3a969ee97b569c10f4968d2272d688ad35b68585d6c6845d54d6786ec4e674ceb9b6715b10f65362c3b652c681c64a096ab6444c6736437c5c9641134ff634f691862d5252462aa0222626f668561f3f2dc61d6daf16178eca960f1a54d60e1074960c6f724609dfe9d60673d886044b148602434dc60214a5c5f757e7b5f084b035f06f7ef5e8809e75e605c4a5e32d4555e171c505dddbe845d7cf669
  | 6, 7 => 0x8344fe37829fdd5481b8019b809576e6808f1fb880661d05802387f88022bb997fa8f1d87f6ea0b07f307a137ea29c0a7e3deeb07df8437c7d8ac0b97d6ba9d67c9831bd7c0caf977c004c5d7bd4ea4a7bbeec067bbd43b17b80695f7a1063aa796a2f2279123c687906c889788cfec87877233578611e9578427c1d783795bc77e0f0a877e01ad77745816976dd936c767faad3762731ae761142487603f0c275c55e4875af19907597788775354fcf7501d79974e5dfb374c1a97f74a7693874880dd8745322507413fc377403c05373faefcc73f92ac4737d215073689724722607bf71e0e59f71b7d4da71aa60d171671bde713e0b1970c8c56c703d62f4
  | 6, 8 => 0x91bd1d7b9192857b912335d690ce5ea490b7e676909a08e58fde83058f83a7558f45d44a8f1ea6018f0e8f518ec1edbf8ebfe8cc8e86eb4b8df2a8a58dea66e08da0f3728d14be048c37f0a38c317e068c2e6d8d8c1fb37c8bdceda98ba095a88b85ea0d8b4a892b8b2a39e78afaabef8acafbaf8a2d7ddd8a0755338990f972898c862b8989c93a88e4b51388d6fd0088673aa6884694f08804c3ea87dedd8487d1427187c9c54e8747283a86f0711e86cbb5cc86c620ca86792a648651ec0b86084a0085ade7c5858e803f8548a2b8853318bd851d305d8515f814850e3f238501295b848b21f58428988c841e52218416dfd88400431083ea2537839dd27c
  | 6, 9 => 0xa2e90a62a2beeb03a292e4d3a2408e6da2101792a1dcc94ba1068529a0123b65a00b509f9ff9c4819f8165b59f67d2d59f3d97359f09975e9ee0efa59e6d81389e6725e49e1837409ddd3c3a9dbf22689d5cf0329d14f5369cd8f7199cd746af9c5fe9bd9c33ade69bf3cce99bb9e4259b8562199b10ef749af1340a9ae9e9189a8782379a396f679a0db87699b8d557995d33c499578e2799572da8992fd4cc9908119198e105bd984500aa983e0a169832b789983106799830960d97a5be8c9747c548973d61f1972e9f67972bf4ab96c3983096aa51e2964cd7fa9623b2df95e40c4095d30e39956a1b399497018b94916c3593c62eb792ec9c2092dc942f
  | 6, 10 => 0xb5976f89b5735a45b537a3e5b5118fd9b43cd9f8b3cf258eb3c9a4e2b3905124b333af86b318d451b2ece220b2dceca6b2a32e0ab2780944b25ca705b2453115b1d2e445b1bcc1b4b1b06f23b0f31dbab0d745e3b0afc6feb090f86fb023cbebb022830baf5d323caf168689aecc7714ae75a304adc55538ad3b6a6cacab7e0dac7dd875ac73ce62abf567a5abb94df9ab7d8e8faa65195eaa123652aa056afba9dc5217a9bcb4e7a9af42b3a8c03886a8b83957a8b13721a84f2975a83e629ca82cde5ba7fcb1d7a7c54056a782e816a73ef890a71ef8e2a71359baa5eb8fc6a5b3c459a571c605a539fa98a3ed6e74a380aa49a3244b76a2fcd984a2f32a51
  | 6, 11 => 0xc8e49a4cc8e44eb9c87eb0c7c8097a7dc7e08c27c737ba45c6e35105c6289bc9c622081ec6079af1c5a36b13c5859251c5317b66c518363dc4e818b7c4dd3b37c49e6c7cc4452b52c4254359c3f0f0f0c3e2ed38c37ef5c8c31bf6ebc2e4856ac2aeae17c29e6958c22313a5c1734e62c14a55dbc13bb017c11140b6c10db773c09a4906c083cdc9bfb007a5bf64e692bf02d6f6bdb229e7bd8d3979bd2f5ca6bcfc0e5fbce40b3dbcd30d36bcaaadacbc6cb7b9bc6a417cbbfdbf37bb3789f4bad974cebac62db4ba4c501bb9ec9b1db9d2865ab98cc64cb8cd67e0b87ce27fb8437cf6b8308b29b7989246b77b98c8b70d2cc6b61f0773b5e17f13b5b1ee75
  | 6, 12 => 0xd889a9c8d8873169d7f1d8a7d75aa1b4d6f4c3dcd6f4b0ffd67afa1bd67a96b8d5da4115d5ae2ed7d5607754d5147f88d3ab7d0ad3886d01d37dd772d356652fd331b349d2e5296fd2dc9b6ed2cb920ad2ac1ae5d22305c2d2147e56d203c3cbd1ba208dd17708fed14afd4ad1340052d0d1d79ad0bcb3e4d0986b8ed042ea23d02495a3cfc03783cf763ee1cf4f2872cf21573ecf1be8cecea78d7dce1358b7cde6f350cdd3a71acdc2731ecdb9dc1dcd8422f8ccfbe81eccdc06c8ccb6de65cc634676cc526865cc0c0c7fcc02ebcfcbe97cb5cb854ee9cb65454bcb5be107cb4f9af9ca59a629ca39ee51ca2979a5c9b0f45ac98fff21c9606eafc9372a99
  | 6, 13 => 0xe9c3f3ffe9a9a955e8d92131e8c899ade8b33c65e85ba9aee82c23e0e8113fb3e7d62379e79775f2e785bdc4e7478a20e6c353b2e6848a5fe5c2887ae5c24f52e5be01a2e59938fce5553fa6e548beb9e53bf3abe4db75e5e4d4efcae4af4435e4aec2e1e485b15fe47fb3c3e3dacdc0e3d6576be32f3258e2773d89e2029ecee1cb2df2e1b28e97e1a96885e16301cbe147e0dde0d8ac60e0cf12d7e01af7eedffc804bdfa56846df94c8dfdf647066dec25174de9940afdd704320dd52698edcfe8e13dc81292bdc3357dbdc2cc09ddbe34019dbb98e1adba312dddb88db0fdae064b1dacf4cb9da9cd647da9a1766da43b14cda230c86da168660d91b8d78
  | 6, 14 => 0xf9903f42f956b70cf8cf8dcbf8ba1f8af854c066f8433cfff7ff2cd9f7e9b92ff7daf6a5f7d13286f78468b5f775e379f75b57f0f7529ceff70ee9b2f6dd2836f6d00a1df6bb7ff1f6a82023f5ffa9c5f5c90372f543406cf4b5a107f48ee274f428940ff415d518f40f012ff3ad21a1f368f315f2e97bb2f26974b9f247300df1cd664cf1bb3855f16ec0b2f14948aaf13fd6abf10d7982f0b1fe2cf033c49ceff22b88efea1d52ee75aa43ee165244ee02c355edefb7f4edead71eed88f994ed155344ed0a6e74ecd9b1b5ec964e12ec4cece6ec35167cebfdd1a0ebf11caeebb7b0a2eb70d9ceeb254256eac54514eaa6655fea9583f5ea79b184ea5299ae
  | 6, 15 => 0xffce61f6ffc5c0f8ffa51fa2ff2b55e1fe5aa0b1fdf53e7bfde0d6f0fd7a95b5fd70da22fd61e8e8fd34c88ffd332adbfce00524fc311532fbb74b71fbb4fdfefb8027f5fb3695a4faf148b8fa03adaff9b823c3
  | 7, 0 => 0x33ecaa5d33624e92325ff4493254b91731dbabbb31b8c05830a628a630220766301706cb2fa83da52f3497552ed350252c98f5952a12c3892944321727f4ef9426ce06f226b5c086269ef7d4265baf1f250987da24f217cd2277ace420b884c020565c081fdf2df51fdd4e0d1fa91a111ed342371ea06d3c1dc256ee1da9d4e91d5a9f821c1576e71ac464b61a7c36721979e5c518ea2dbd1899dac917505a461603d81a13d9649e1374057a12a6d5170fb51e2f0e828a870e1bddba0e08c0c60d6675210c4770990b7fb2c0092208690750bf77071d16b40644876a05a3df700575f73803e7dec1034b68f4033084c702a311da00e1cd8e007484ba00054878
  | 7, 1 => 0x7346bda4723b72276f847daf6d5fcff66b660b90691d1e1266e6bc38654ed10063a09bbc634f6918632424f7624a495e61ce2a635fb6ab5d5e605c4a5d23e3335cb37c435b1ff6565ae670225a7e3e755a624d8f59e883ce597c8534581a2b5656ef1060568d02b4556421e052a3f44f51f04504505b06d1505536cc4f407da94f0f45924f09ef614e4929de4dd8d92b4dbf3ef44d85b6df4c3f98b64b9ac9714b414c7a4ab365e3499ee2ae49946c734988321d48ce810147fb2bfe4787abda466edfb84308022f42e024f13f901e333f812cf93a3a3e6f397a9c01392e2dc33918734938fc6c47386b31523762847d36d4e5183647d82035b64bcb3466741e
  | 7, 2 => 0xa54cc2f1a4b72a7da306aa21a2666d4ea221c6c6a16d69aca1278f14a0353d289f47dda09f096a4b9de71c899d96473d9bfd06c89b42cd0c9b4200ad9a8de5c49a3baadf99c1e11e98aa05cd97fcac9096ff66be969fae7396876998956626499489743694260d9d9264c67d91c7c26c9130875c90ce5ea490211cad8f186fd88ee16cc98d002ab38cd719ee8b8469c68b44c5708abf026a89944514891a7b53884694f0876ed5f486c50aa8855a1e1e8525054884dfe7108423e23083f16c4183aa186f8103dfed7d8d01b17d18f02c7d1337f07cbf73357be63c387bbd43b17b63f65c7a536c56795219697842aeba77951950773a01e575212a4473d4b29c
  | 7, 3 => 0xd79e58b5d7832962d71d044bd631b0e3d5e572c8d56b952fd50be031d3fd8b05d39c2793d1c5bfb5d10c691ad0c14dffd0929f59cdfc31bacd497df8cc4cc1eecc3a1349cbb03d83cb316674caa0d2d4ca2a6d80c99825ffc9666c4bc81e1258c7cd2bd6c7525ccec69cd3a3c6096948c5a57cc7c31bf6ebc10ad4dac0d3096dbfaa04cabe2bf3a8bdde3017bbbdb9a0bb318079ba0034b9b752f2fab5a6c74bb56f92fcb3d718ebb3ae0fecb35d4f2ab2c7ae3cb25ca705b24de47bb214cf77b1c996f6b1bf0167b16c1d0eb142f7f3b12e6dc7b089604dacdc628fac3317baab3d88f8aa65195ea9a6305fa8f49b7aa7246903a6ffb95ea6bfdabca6640a84
  | 7, 4 => 0xff651a0bff34ed87fe5c6d36fe4e776cfd9bad12fcec0009fcc8ad99fb52bf94f9e1749cf7e17249f7529ceff642b922f6192b55f5bc1b5bf5a5bce8f59d07e4f50f214df47feae0f21408f0f1de8118f0f98629f04540a3eecac21eee9d1c86ee75aa43ed2308dfec317a63ebdbf8f8ea7ece27ea6e6d86ea409c52e9329dcbe8e58db2e7828b8ae6d916aee5f2b4fee5c2887ae5bf26fbe548beb9e4d0396ee425e686e3799afce347bdb1e2ffd13be2d8d158e13f90e3e0c2b027dffc804bdf7bce55dde28de0dca6c648dc3357dbdc2cfc87dba312ddda842ba6d94b38bcd91c69d7d86c1c0bd8035051d7f2524a
  | 8, 0 => 0xfe98e010f7c60b5cf38b611fec2bae2ee76c0702e485b15fe128ae5cdac949decef65dffcde6f350ccde467bb55aeff3a4b38a289f43274498ac46c5758192a35e605c4a4f85b9324b414c7a29a1cf9b1dc256ee1161fe3600e1cd8e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5dbd90af614b5c1eba6abd9b2ff
  | 5, 0 => 0x743710e5458a959a2b41c04b83b5e210b6b47f1f4e21a422dddc3a591b090e14d3a8de336ea6908995a0ecd2b623165083a3e9c40a05663edb49a5bac8c44d1c98498791d22d288e
  | 5, 1 => 0x1d8098e992fc01f0a54002958e93b8195020063d55a541e24ca8232a2c4f0f6380e9063a0b944760f729e0eb004188906f5248a1d2c3531dd523a4cb796eb20c3a9b08c2a1d91878
  | 5, 2 => 0x11abcbeb759388787f1e178e8f97a939ecb607bc1d08f2a1d9322865315d897622dd60672211df867221d13457250a072aa423d5f2e0382542e324d38d6090512f0f0f341a68bef1
  | 5, 3 => 0x34214301222961b64e150eca8f654bd42e854d3adbeb6012280ab77a9e9ee9a1100d84c4738a1063c3391078890b208c066219fd52833ea693e991dbad62984d081fafa5e1cc2e4a
  | 5, 4 => 0x3c1c9a164453c1b8b90240b99305c1db91acf524b18ca8a4694de4ee3cbd584222a151dab1170f1b6817a244fc7242add647c051889a0b313dc9aef5b9410677378c074ab
  | 6, 0 => 0xd174fe16042d86e1538a8820554200c72224b148e6175b2701e860007c0691160543407028000674020a0ac5d1a0a56e0219994045f211dc005d1c9bd4a9a2d9d808091a02074a4
  | 6, 1 => 0x641101e65168f81e652b8ec841513014683b4a069089a58048b479198acfa71538e4527d69088e2655b83964171c8e94a490a8a41e2241ac19a28071d096920f85814020d0a87207
  | 6, 2 => 0x1380d30220b8d01684520a82a7f0f8e844732e8581c1504841066502850549c11a650c1c212c0503b0b855901a0a8a0e8220285930030ca6cfe8367888ba6132844bab7210816467
  | 6, 3 => 0x403c1cb6291f43e3b38a9c76080b02850741c810ca142fac02a650108c465649010ba5a0200c764e110882ed207838622e5ba8006303e9a8446159930c87b668e872032e800be39
  | 6, 4 => 0x210a474153c8ec72160783d7e042e8e4ee140d0216c1503880ca0714800ce4211038e6280a8e81283190ecca21068486c2a3b8e01e6f4216c4430300ed3e1525a604e5a0b8253422
  | 6, 5 => 0xa814442410980963a1726c0e1e4c81d6c161c9ecac0e110a16e1703ac81e23500ed240f148543e044809c1e4e5a800fea45b2e408304319c52082201132893c8ecf23e038544c65
  | 6, 6 => 0xf924fa27139801e02248c09c14358ec2c39112192e155c09c76543e88d62172482c52791728c2827370a01004628140e092d0c02c1f4e93958152e82844033f8e83e06320d4004f
  | 6, 7 => 0x3c81008140f980c61605058085a020c0f04b011f53a3913ab02eac0a9c4ca42080000a033c8882e0f00b00c04e1115096b1310547239268e83e095f18012501d1f4fa1f389c41e29
  | 6, 8 => 0xa8f01ec70b96880600b83c76b903981484f110ec04331d858dc4807810fa36051f4127b0c008761a1110c627301324ec390a89072153289c8430150ec2a39440402e163a258ec14
  | 6, 9 => 0x64854b4ca0b088645a1c8e8282b0b0ecc06225870dc045a8d8fe0418058700a301ac74a43eb04e20f020c0120715858105a04050681a0485cb87d05854f0153c9c02ab4038a45215
  | 6, 10 => 0x1a928da394c891a2140c0ed68480a809420811054b4302785cc6d00982422992f1986a793d8e8720c1127cf00f0a1e476220b8e4e83a0d189924d012b84e7d301c4964117014120e
  | 6, 11 => 0x17a7812102d1987217048d02a1a148100e481885c4e3a1b0c522c92a8c196b41d0e4fe5a2e1d808160c16874020418094d30792c2a272105c441707068604818009480b02ae01227
  | 6, 12 => 0xe09c76283c08ce07410068182230000c617258e816c90409d0e1513a184ea42a180944b528882c5d2a29162151fad02a48028e97a163e8c06a2a38888080101038665c2a290ecb1
  | 6, 13 => 0x3a9012150a87c4465011082aa7418112839418ccd48e002cc76a41486c4e363685c54391383c40980ba10743a262d0dc033a1d056050d1d19c3b1b0391ca40a8102e1f0382c7204
  | 6, 14 => 0x5287c561511071263b0709cfe023fb38e82a1c87d48000b1fcfe791386930151d968727d388a412300f86930221d89da8073b805926f138802e8658008ba3a0589c2a1f52008509a
  | 6, 15 => 0x1100881c162e828ba29138cd503a0b02934870c0214816
  | 7, 0 => 0x60a8102a040ec08161e8280008010e47a20018e4001d1b0547a121d8b84a14140481a36138541000010f424021a00010340a880000c150d82a2801848001700000102e0a8b47a1f
  | 7, 1 => 0x1d874000f180b80412080e4002e040940c28108f430001003006081c8a804141704818341183c10200400c3a3d0c8944616090d42003040946803000205c121d814602e170003a20
  | 7, 2 => 0x150582c27128405c000189c481608074040210030521d1000c481d000b806250c0e83418000a854000b0a82c0a07808103a0008c2c03050f4403d060d41e02090104a080c0947220
  | 7, 3 => 0x100000035018200625048442e3505824402011074401f1e8742a000001410151006854180b880000006060042a1b080400c1100c1c1d0008052000f80000200400c3025128f41202
  | 7, 4 => 0x40887a030f8800a1d1289010151000c442312874521702844301d018002e180b8487400088a87a08110801c3a0e880680c0a80000090a80040220609c04200b85c300b
  | 8, 0 => 0x140a03018140000018141005028080405028180a02028000008
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_217 roots_217 7 s ws hint
  | 1 => checkCutEntry dom_260 roots_260 4 s ws hint
  | 2 => checkCutEntry dom_280 roots_280 7 s ws hint
  | 3 => checkCutEntry dom_307 roots_307 7 s ws hint
  | 4 => checkCutEntry dom_328 roots_328 5 s ws hint
  | 5 => checkCutEntry dom_353 roots_353 8 s ws hint
  | 6 => checkCutEntry dom_354 roots_354 9 s ws hint
  | 7 => checkCutEntry dom_356 roots_356 5 s ws hint
  | 8 => checkCutEntry dom_365 roots_365 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_369 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_260 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_280 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_307 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_328 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_354 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_356 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_369 goalM u ys) : RunD dom_369 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_369 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 92 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 92 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 156 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 65 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 17 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 65 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 0 = true)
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
def RootG (s : Nat) := ((roots_369.map (· &&& dom_369)).sublists.all
  (rootCheck dom_369 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_369 roots_369 goal_369 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_369

theorem low_369 : Lower dom_369 roots_369 goal_369 10 := S_369.noCircuit

def dom_370 : Nat := 0xffffffffffffffff
def goal_370 : Nat := 0xba30ba301030ddff
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_370 : Lower dom_370 roots_370 goal_370 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_369

def target (x : Fin 6 → Bool) : Bool := (13416428005529542143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [8, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_370.testBit r.val = true →
    roots_370.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_370.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_370, Avail mask256 roots_370 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_370 hfan 0 roots_370 roots_370 rfl hsup0
  set out := (execN C.gates roots_370).getD C.output 0
  have hout : out &&& dom_370 = goal_370 &&& dom_370 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_370.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_370 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_370 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_370).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_370)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_370).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_370 &&& mask256 = dom_370 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_370 = goal_370 &&& dom_370 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_370, hd63, hout]
  have hncT : ¬ IsConst dom_370 goal_370 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_370 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_370 roots_370 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_370, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_370 roots_370 0 roots_370 from rfl) hwsD
  have hL := low_370 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126969__k11_aux

theorem PEqualNP.Outside.V_meta_126969__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416428005529542143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416428005529542143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126969__k11_aux.upper, PEqualNP.Outside.V_meta_126969__k11_aux.lower⟩
