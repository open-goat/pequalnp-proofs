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
namespace PEqualNP.Outside.V_meta_127182__k11_aux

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

def dom_279 : Nat := 0x88008800880088
def goal_279 : Nat := 0x80000000800088
def roots_279 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_279
def pairsG : List (Nat × Nat) := [(51, 55), (19, 23), (39, 55), (39, 7), (35, 3), (19, 3), (35, 55), (19, 55), (51, 23), (39, 23), (35, 7), (19, 7), (39, 3), (51, 3), (35, 23), (51, 7)]
def r1sG : List Nat := [0x33, 0x13, 0x27, 0x27, 0x23, 0x13, 0x23, 0x13, 0x33, 0x27, 0x23, 0x13, 0x27, 0x33, 0x23, 0x33]
def r2sG : List Nat := [0x37, 0x17, 0x37, 0x7, 0x3, 0x3, 0x37, 0x37, 0x17, 0x17, 0x7, 0x7, 0x3, 0x3, 0x17, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_279 &&& dom_279
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb98bfc1a10becfb5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800000000880000008800008000800080008008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf75da9a3120cedf3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc543c7cfcf3030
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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

def dom_280 : Nat := 0x8888888888888888
def goal_280 : Nat := 0x8880080088808888
def roots_280 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_280 : Lower dom_280 roots_280 goal_280 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 19, 27)] (by decide +kernel) (by decide +kernel) low_279

def dom_292 : Nat := 0x888800008888
def goal_292 : Nat := 0x80000008888
def roots_292 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_292
def pairsG : List (Nat × Nat) := [(35, 43), (47, 43), (39, 7), (35, 3), (47, 15), (39, 43), (35, 11), (35, 7), (39, 15), (39, 3), (47, 7), (47, 11), (35, 15), (39, 11), (47, 3)]
def r1sG : List Nat := [0x23, 0x2f, 0x27, 0x23, 0x2f, 0x27, 0x23, 0x23, 0x27, 0x27, 0x2f, 0x2f, 0x23, 0x27, 0x2f]
def r2sG : List Nat := [0x2b, 0x2b, 0x7, 0x3, 0xf, 0x2b, 0xb, 0x7, 0xf, 0x3, 0x7, 0xb, 0xf, 0xb, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323030303, 0x272727030303, 0x2f2f2f030303]
def goalM : Nat := goal_292 &&& dom_292
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x75531ade
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000880000008800808000008080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe6096f36
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8dcb99594
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_292 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_292 goalM u ys) : RunD dom_292 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_292 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_292.map (· &&& dom_292)).sublists.all
  (rootCheck dom_292 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_292 roots_292 goal_292 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_292

theorem low_292 : Lower dom_292 roots_292 goal_292 4 := S_292.noCircuit

def dom_301 : Nat := 0x8888888800000000
def goal_301 : Nat := 0x8880080000000000
def roots_301 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_301
def pairsG : List (Nat × Nat) := [(51, 59), (51, 55), (39, 55), (35, 43), (47, 63), (47, 43), (35, 55), (35, 59), (51, 63), (39, 63), (39, 43), (47, 55), (47, 59), (51, 43), (35, 63), (39, 59)]
def r1sG : List Nat := [0x33, 0x33, 0x27, 0x23, 0x2f, 0x2f, 0x23, 0x23, 0x33, 0x27, 0x27, 0x2f, 0x2f, 0x33, 0x23, 0x27]
def r2sG : List Nat := [0x3b, 0x37, 0x37, 0x2b, 0x3f, 0x2b, 0x37, 0x3b, 0x3f, 0x3f, 0x2b, 0x37, 0x3b, 0x2b, 0x3f, 0x3b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2f2f2f2b2b2b]
def goalM : Nat := goal_301 &&& dom_301
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c66200b289a455b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000000880088000000000080808080000000000808080800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x210318309e3461cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbd7f7b94b56b4a9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_301 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_301 goalM u ys) : RunD dom_301 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_301 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_301.map (· &&& dom_301)).sublists.all
  (rootCheck dom_301 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_301 roots_301 goal_301 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_301

theorem low_301 : Lower dom_301 roots_301 goal_301 4 := S_301.noCircuit

def dom_319 : Nat := 0xa0a00000a0a
def goal_319 : Nat := 0xa0000000808
def roots_319 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_319
def pairsG : List (Nat × Nat) := [(9, 41), (9, 11), (35, 43), (1, 3), (33, 41), (35, 3), (1, 41), (1, 11), (33, 43), (9, 43), (35, 41), (35, 11), (33, 3), (9, 3), (1, 43), (33, 11)]
def r1sG : List Nat := [0x9, 0x9, 0x23, 0x1, 0x21, 0x23, 0x1, 0x1, 0x21, 0x9, 0x23, 0x23, 0x21, 0x9, 0x1, 0x21]
def r2sG : List Nat := [0x29, 0xb, 0x2b, 0x3, 0x29, 0x3, 0x29, 0xb, 0x2b, 0x2b, 0x29, 0xb, 0x3, 0x3, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323030303]
def goalM : Nat := goal_319 &&& dom_319
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7707a8746f86fb7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000a0000000a008080000080820200000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d3422030c24f3db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4755cfd7fbae0451
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_319 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_319 goalM u ys) : RunD dom_319 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_319 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_319.map (· &&& dom_319)).sublists.all
  (rootCheck dom_319 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_319 roots_319 goal_319 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_319

theorem low_319 : Lower dom_319 roots_319 goal_319 4 := S_319.noCircuit

def dom_320 : Nat := 0xa0a0a0a0a0a0a0a
def goal_320 : Nat := 0xa000a000a000808
def roots_320 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_320 : Lower dom_320 roots_320 goal_320 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_319

def dom_324 : Nat := 0xa0a0a0a
def goal_324 : Nat := 0xa000808
def roots_324 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_324
def pairsG : List (Nat × Nat) := [(19, 27), (9, 11), (9, 25), (17, 25), (1, 3), (19, 3), (17, 27), (9, 27), (1, 11), (1, 25), (19, 11), (17, 3), (9, 3), (19, 25), (1, 27), (17, 11)]
def r1sG : List Nat := [0x13, 0x9, 0x9, 0x11, 0x1, 0x13, 0x11, 0x9, 0x1, 0x1, 0x13, 0x11, 0x9, 0x13, 0x1, 0x11]
def r2sG : List Nat := [0x1b, 0xb, 0x19, 0x19, 0x3, 0x3, 0x1b, 0x1b, 0xb, 0x19, 0xb, 0x3, 0x3, 0x19, 0x1b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303]
def goalM : Nat := goal_324 &&& dom_324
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
  | 0 => 0xac6910862421dbde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x62cde7cfddf3220c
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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

def dom_334 : Nat := 0xa0000000a0
def goal_334 : Nat := 0x2000000080
def roots_334 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_334
def pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (39, 7), (39, 37)]
def r1sG : List Nat := [0x5, 0x5, 0x27, 0x27]
def r2sG : List Nat := [0x7, 0x25, 0x7, 0x25]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x272727070707, 0x272727252525]
def goalM : Nat := goal_334 &&& dom_334
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfeac27c245643d6f1653f57f
  | 3, 0 => 0x45643d6f334df0b81653f57f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd2e0ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000008000000080200000002000000000a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_334 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_334 == dom_334) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_334 goalM u ys) : RunD dom_334 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_334 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_334.map (· &&& dom_334)).sublists.all
  (rootCheck dom_334 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_334 roots_334 goal_334 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_334

theorem low_334 : Lower dom_334 roots_334 goal_334 4 := S_334.noCircuit

def dom_335 : Nat := 0xa000a000a000a0
def goal_335 : Nat := 0xa0002000a00080
def roots_335 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_335 : Lower dom_335 roots_335 goal_335 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a00000, 5, 21)] (by decide +kernel) (by decide +kernel) low_334

def dom_345 : Nat := 0xa0000000a000
def goal_345 : Nat := 0x200000008000
def roots_345 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_345
def pairsG : List (Nat × Nat) := [(13, 45), (13, 15), (47, 45), (47, 15)]
def r1sG : List Nat := [0xd, 0xd, 0x2f, 0x2f]
def r2sG : List Nat := [0x2d, 0xf, 0x2d, 0xf]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2f2f2f0f0f0f, 0x2f2f2f2d2d2d]
def goalM : Nat := goal_345 &&& dom_345
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa8f85a297a15ba9e4da3c5ef
  | 3, 0 => 0xa8f85a2964c2ddfc4da3c5ef
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000080000000800020000000200000000000a000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_345 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_345 == dom_345) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_345 goalM u ys) : RunD dom_345 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_345 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_345.map (· &&& dom_345)).sublists.all
  (rootCheck dom_345 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_345 roots_345 goal_345 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_345

theorem low_345 : Lower dom_345 roots_345 goal_345 4 := S_345.noCircuit

def dom_346 : Nat := 0xa000a000a000a000
def goal_346 : Nat := 0xa0002000a0008000
def roots_346 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_346 : Lower dom_346 roots_346 goal_346 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a0000000, 13, 29)] (by decide +kernel) (by decide +kernel) low_345

def dom_353 : Nat := 0xa0a00000a0a0
def goal_353 : Nat := 0x202000008080
def roots_353 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_353
def pairsG : List (Nat × Nat) := [(5, 7), (13, 45), (5, 37), (13, 15), (39, 7), (39, 37), (47, 45), (47, 15), (5, 45), (5, 15), (13, 7), (13, 37), (39, 45), (39, 15), (47, 7), (47, 37)]
def r1sG : List Nat := [0x5, 0xd, 0x5, 0xd, 0x27, 0x27, 0x2f, 0x2f, 0x5, 0x5, 0xd, 0xd, 0x27, 0x27, 0x2f, 0x2f]
def r2sG : List Nat := [0x7, 0x2d, 0x25, 0xf, 0x7, 0x25, 0x2d, 0xf, 0x2d, 0xf, 0x7, 0x25, 0x2d, 0xf, 0x7, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727070707, 0x2f2f2f070707, 0x2f2f2f0f0f0f]
def goalM : Nat := goal_353 &&& dom_353
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3842753b
  | 3, 0 => 0xcfa3eae721d197ec
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000080800000808020200000202000000000a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf0f0f0f00f0f0f0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9966669999666699
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 2, 0 => 0x69dabfb3
  | 3, 0 => 0xaabd8aad69dabfb3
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
  | 0 => checkCutEntry dom_334 roots_334 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_353 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_353 == dom_353) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_353 goalM u ys) : RunD dom_353 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_353 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_353.map (· &&& dom_353)).sublists.all
  (rootCheck dom_353 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_353 roots_353 goal_353 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_353

theorem low_353 : Lower dom_353 roots_353 goal_353 4 := S_353.noCircuit

def dom_354 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_354 : Nat := 0xa0a02020a0a08080
def roots_354 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_354 : Lower dom_354 roots_354 goal_354 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 5, 21)] (by decide +kernel) (by decide +kernel) low_353

def dom_361 : Nat := 0xaa00aa00aa00aa
def goal_361 : Nat := 0xa0002000a00088
def roots_361 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_361 : Lower dom_361 roots_361 goal_361 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 17, 21)] (by decide +kernel) (by decide +kernel) low_335

def dom_365 : Nat := 0xaa000000aa
def goal_365 : Nat := 0x2000000088
def roots_365 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_365 : Lower dom_365 roots_365 goal_365 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a0, 33, 37)] (by decide +kernel) (by decide +kernel) low_334

def dom_371 : Nat := 0xaa00aa
def goal_371 : Nat := 0xa00088
def roots_371 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_371
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (19, 23), (17, 21), (1, 3), (19, 3), (17, 23), (5, 23), (1, 7), (1, 21), (5, 3), (17, 3), (19, 7), (19, 21), (1, 23), (17, 7)]
def r1sG : List Nat := [0x5, 0x5, 0x13, 0x11, 0x1, 0x13, 0x11, 0x5, 0x1, 0x1, 0x5, 0x11, 0x13, 0x13, 0x1, 0x11]
def r2sG : List Nat := [0x7, 0x15, 0x17, 0x15, 0x3, 0x3, 0x17, 0x17, 0x7, 0x15, 0x3, 0x3, 0x7, 0x15, 0x17, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303]
def goalM : Nat := goal_371 &&& dom_371
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7218e5bf34a784f5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000a000a0880088220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb86c04833024cfdb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x62cef3cfddf5220a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_371 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_371 goalM u ys) : RunD dom_371 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_371 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_371.map (· &&& dom_371)).sublists.all
  (rootCheck dom_371 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_371 roots_371 goal_371 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_371

theorem low_371 : Lower dom_371 roots_371 goal_371 4 := S_371.noCircuit

def dom_375 : Nat := 0xaa00aa00aa00aa
def goal_375 : Nat := 0xa0002000a00088
def roots_375 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_375
def pairsG : List (Nat × Nat) := [(51, 55), (5, 7), (49, 53), (5, 21), (19, 23), (39, 55), (17, 21), (5, 37), (1, 3), (33, 37), (39, 7), (39, 37), (35, 3), (19, 3), (35, 55), (17, 23), (1, 37), (33, 53), (5, 53), (19, 55), (5, 23), (1, 7), (1, 21), (17, 53), (49, 55), (35, 37), (5, 3), (51, 23), (49, 21), (33, 3), (39, 53), (17, 3), (39, 23), (35, 7), (19, 7), (49, 37), (19, 21), (51, 53), (39, 3), (51, 3), (1, 23), (17, 55), (5, 55), (33, 55), (1, 53), (35, 23), (17, 37), (33, 21), (33, 7), (17, 7), (19, 53), (35, 53), (49, 23), (51, 37), (39, 21), (49, 3), (51, 21), (51, 7), (1, 55), (33, 23), (49, 7), (19, 37), (35, 21)]
def r1sG : List Nat := [0x33, 0x5, 0x31, 0x5, 0x13, 0x27, 0x11, 0x5, 0x1, 0x21, 0x27, 0x27, 0x23, 0x13, 0x23, 0x11, 0x1, 0x21, 0x5, 0x13, 0x5, 0x1, 0x1, 0x11, 0x31, 0x23, 0x5, 0x33, 0x31, 0x21, 0x27, 0x11, 0x27, 0x23, 0x13, 0x31, 0x13, 0x33, 0x27, 0x33, 0x1, 0x11, 0x5, 0x21, 0x1, 0x23, 0x11, 0x21, 0x21, 0x11, 0x13, 0x23, 0x31, 0x33, 0x27, 0x31, 0x33, 0x33, 0x1, 0x21, 0x31, 0x13, 0x23]
def r2sG : List Nat := [0x37, 0x7, 0x35, 0x15, 0x17, 0x37, 0x15, 0x25, 0x3, 0x25, 0x7, 0x25, 0x3, 0x3, 0x37, 0x17, 0x25, 0x35, 0x35, 0x37, 0x17, 0x7, 0x15, 0x35, 0x37, 0x25, 0x3, 0x17, 0x15, 0x3, 0x35, 0x3, 0x17, 0x7, 0x7, 0x25, 0x15, 0x35, 0x3, 0x3, 0x17, 0x37, 0x37, 0x37, 0x35, 0x17, 0x25, 0x15, 0x7, 0x7, 0x35, 0x35, 0x17, 0x25, 0x15, 0x3, 0x15, 0x7, 0x37, 0x17, 0x7, 0x25, 0x15]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_375 &&& dom_375
def NN : Nat → Nat
  | 3 => 16
  | 4 => 60
  | 5 => 94
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf35ab998d8181e94cdbf8237cbecc1c8b25c7063b253c7197990b2b57111f6c46f01b43563dee125386250e137106d5732f2e99825dbbc081cf83a531959eee9
  | 4, 0 => 0xf5aa3327f590683af4f9f654f4849c8cf2c8e587e7fcec27e50359d6e170744ede319341da0ca092d9355c58d8181e94d364d415cc8803f4c2ca7348c16bdfe5b79ed0f5b6d63264b342cc37b1871532a178bb409b1f0f95972d98ed8a07be9688b767a380ff6da1710a5f397030488b6c51402869b756ca67b101985e5bcef1562ecc6c523334345084fe2b4b02fa444a8996ac449ff96a434e7d9a410a1f183a7293703a6afbe53a56d2df39a0125d3803a23537b4986234e76b962f3567f42ea54a252d53ce552b0f6fd327b80912201bccce1eecbc511e9c4f7b0777130006187f9d06071b4e0553c1a20300af09
  | 5, 0 => 0xa3a0b945a36d3d3ea295f904a18ca04b93f6d2fa8d728df98c508cd78c2b0ff48afaf3748ad36d9a8acc7c918aabe9a188cb30a785a9f6b784228b4382a5ad75822cb93380ff6da180e7ec3c7ca368e373131e0d6f6355076df7bfbd6babd8c86ad4948e6801e0525ec09d865e7a1c9f58f86bf757fd1078528da92f4dccc9a4493e092b4887b979452acaa4441e90ef3ffe1f463c5f7de33c52cde93b8839a939f82433385b96973850f98d37faab153467c58d34291c61338afeee3339761d2f301b5f2b0f6fd327cea472251d50992379dce022ac67b91dbe335119f1ae4618299e47178a549613ea3358129290fe11a3ed2705b36a950530cccf019f16c4
  | 5, 1 => 0xf984c592f7b2de2bf784ea38f4700c7ff164e256ef8ab7e8eba4677fe87b75dde84b83f0e5c31f06e5c03291e5a87cb0e33db735dc28cee2d5450e8ed5171a9bcf3d93a0c411f14dbf0acfd3be947aa7bcaea809b99b688ab4a05a7fade7183aad413d37aa751a4daa61bc0aa7922feda76064ada52a8573
  | 6, 0 => 0xe18a3af3d280c698c1137ad7af09195c9ea5ab3a989e304c97468df28d728df97747b4e66aed3cf755b1298348c5ee4128213a3223fd74ee12268aed0d7f2d9b05b36a95
  | 7, 0 => 0x12268aed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x32909303290a3024701303191a303258e3031916303290c303190a3024280303290830247003032594303291a381a50f402c91a30329163
  | 4, 0 => 0x3291f7100c9538d403281a3900ca370e402c8142d2c81c50f502c920290081a513403291c2900b2068e402480a110070e1c4402181c390081a512402c8163900b2489c4
  | 4, 1 => 0x2c9205900ca47144021714010081d500403281b5100cab91c4020694012c81c506502c38a1d00ca050b4ca07143d40ca480a4000c6470c0cac91c402070e0100b2488a4
  | 4, 2 => 0x31b247100b2480c4014287110086050a402038a1100b24808402c9152900b242874000ca470c081c14440206941100b20594402c915350081c3844032b24290091c5444
  | 4, 3 => 0x2050a0100ca470d402c9185500b24595402c9161d00920704403291c3900caa91c402c80a1500ca038a402880a110003290a3
  | 5, 0 => 0xb207144d40b2480a4c2c81c456c7141c45ca0714496eb2070e5b1c5111d6c81c3845b2038d29607dc384502c70e1d2c81c44e5b20714094081c504481c504097281c6945
  | 5, 1 => 0x81c50e116c92070d5ca07144d6c81448a5b207140d72b2070e502050a112ca207045ca07dc396c81c6545b2781c516c92070e5b2a920716ca20711581c5040d6eb2070d5
  | 5, 2 => 0xb2381c394081c3844cb081c5140b247154b2481c296ca207185ca0714017281c50e5a20714116c70e3475032814293081c5045b1c6141d6c81c5005cac81a516c81c60e5
  | 5, 3 => 0x2c81a5100ca070e402881c1130b2050a5b1c5121d40b2070e4b2050e29407141c44b2481f7160714444502181c512c81538d5b20712396db2070e5b20714416ca207175
  | 5, 4 => 0xb2050a116070e344502c50a1d00b2038a4020714012ca2681c5b2481c5140ca06944ca0714116ca2050a5ca0714456c7dc3875b2881c4940b207054bac81c516cae481c5
  | 5, 5 => 0xb2079c3972b2050a5ca070e3540b2481c4c2c7141d6fb207145b2071a517281c6145cf281c516c81c5d45b2581c5140b2880a4b2981c516c7143875
  | 6, 0 => 0xb207185172b20714502ca20712c81c504502c7141d2c81c511502c81c392ca207145c2c81c516c81c50e502c8142900ca07144b207dc3940b207144b20714494081c5044
  | 6, 1 => 0x2c81c38d5
  | 7, 0 => 0xb207144
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x220022002200aa22002200220022200020002000200a008a000a008a0a000a000a00aa0a000a000a000a0a000a000a00000a0002000a00020000aa000000aa000022000000aa0000220000002200000000aa00aa00000000a000a000000000880088000000000a00aa000000000000aa
  | 1 => 0xa200a200a200a2a200a200000000a000a000a000aaa000a000a000a0a000a000a00080a000a000a00000a000a000800080a000a000000000a0008000a00080a0002000a00020a0000000a00000880088008800888800880088000088008800000000800080008000802a002a002a002a
  | 2 => 0xaa00aa00800080aa00aa00220022aa00aa00200020aa00aa00000000aa00a200aa00a2aa00a000aa00a0aa00a000aa0000aa008800aa0088aa008800aa0000aa008800000000aa008000aa0080aa002200aa0022aa002000aa0020aa000a00aa000aaa000000aa00aaaa000000aa0000
  | 3 => 0xaa00aa00aa0088aa00aa00aa0000aa00aa00a00000aa00aa00880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3927be116bef079c724f7c22d7de0f380000200020a00457ffffbfffbebff75ff7fff7d7fffe7bffeffeefaefafcd57ddff55f5dc5792abfb7dbbcb9eba35598937a86cceebf543006740091dc0e28600ce80123b81c52406571484fda1da000008000828011480100050002080412032b8a427ed0ed040015000475018a
  | 1 => 0x39a7be93ebef1fdc63462125c40838902200aa0a23a86d50040044144140caa008000828000184001000105000030800200020a00006100040004140000c2000800082800018400000100010500228000000000000000636c20f74a087c31c6d841ee9410f8630da0838d280170840200020a00006107fbfffbebffff3df
  | 2 => 0xb7f351d6f604bc4b7fefffafffdf7fbedfcd675bf8b2f57dbf9a8eb7b025e257fefbffbfbff5ffecfd91bf77672b3fd9fb217eecc4563af3fe62ffdb88fc75e7fcc5ffb711f8eb4fe083ad6c0170959fb217eecc4563abfb7dfbcbdffa3df676c8d793b3941bffeffeefaefafcd55bdb2bde4efed0efb3b642bc9988a055
  | 3 => 0xf7ffd5fff715fcebefffabffee2bf9d6dfcd475bd812f12fbfda8ff7b0a7e35
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7dfa1fdedce7f9d85b340e14b1c2b330b6681c29638566128300c6a42035022506018d48406a04020003029000c40000000000000000000000000000000006546819d4c427f04ca8d033a9884fe090102004010085405bd3a1d7bc70b55ab6a7422e30e108b46a4c871eb0c2d448941806352101a81128300c6a4203502
  | 1 => 0xfefffe7eb7ff9dfe90b178a10e3d2a97fffffffffffffffff7fff3f5bffcefffefffe7eb7ff9dffb5f3fce56f7f2bf5f1fbf97a5dfe75ba42c5e28438f4aa5bebf7e6eb3fd88ffb5f3fce56f7f2bf66ae5f98acef603e9e932fc7ad38f53318205e02123180621000380004210084f099783849c6219e1ecd0f8f6c73bcc
  | 2 => 0x7c7efe5e977f9d6f95b378e14f3d2bb72b66f1c29e7a576a42c5e28438f4aa5fefffe7eb7ff9dfffdfffcfd6fff3bff6be7f9cadefe57edfdfbff7fdfef57f9ab97e62b3bd80fa1030788106390096fafdf9bacff623fed7cff395bdfcafddaf9fe72b7bf95fb3772ffc7f77bc5f6fefdffbfeff7abfcd5cbf3159dec07d
  | 3 => 0xffffffffffffffffb5f3fce56f7f2bf76be7f9cadefe57ebebf7fefefbfffb7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa1030a1020a10109102061030610206101051010210302102021010000400003000020000100000
  | 1 => 0x8d10249101481030e102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 52 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 52 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 52 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 52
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 76
  | 5 => 148
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd0054e58c8328a4da178bb409965eb04325fc334
  | 4, 0 => 0xe0ef9208d0c76bf7caf4e2c3cac166bcc7723950c411f14dc11b1262bd8cdf32b99b688ab1778a0bb0549696af09195ca97444f6a3a0b945a36d3d3ea295f904989e304c8d728df98c2b0ff48acc7c918614c7048500500e81bad0907ca368e37ae7b1de7a03388a749098a7706f71bb6d5140106c20220f6661c14a6408894562381bdc607473715bed5e42567df6f9529540ba4f7563b0495dfd1f48c5ee41473e2c374582753242e519c941cec4ee408347b440130de93c52cde92e09d54c2ba099a22b97f0582a185ea429e4e29d290d9e6328ab240728213a3227af0b0022fc9f971d8b7c241b29db8c13ea335812268aed114421f00a6abbc405b36a95
  | 4, 1 => 0xfba32bf5f8b2dba6f85b2ddef4700c7ff09f35f4edcdbab9ec5d3c43eb9b29b5e9284c85e65ef951e53842e5e2c074ec
  | 5, 0 => 0x6f33631a6cdd90406aed3cf76818f340663e37e75df609465a9cd8425946980456ea7a1955b12983521e43fb502ac15b4f7563b04bbd31524b527f1d4a7759c14946d73b48c5ee41478b203645ab23a3434be8bf40c50bf83ff5e1213f4f435e3e2d06ed3c61a5403b137d2c3a2043f4382f942437e3da7b36d8c8673580bebb34e728a1348a8352301173ae2dac2aea2a037a6728213a3223fd74ee23bebd3621b1ec381e63db2d1db8b7fb1bbcf1311946971a18d0a441178ae015174b9cde174141da12268aed0d7f2d9b0cb359e60c159f870b9d81bd0b05d4890a521f34092029ec07f8f21d07cfcb6605c241ec034be7d5019030d0010c0d43002d503a
  | 5, 1 => 0xd76e2f68d4debe4fd4b221cfd4328c5dd280c698d250d4abcde5f146cd6a4707cd539f00ca8dc663c9c38e1ec60da640c503c8a1c4167969c2121abec1137ad7c048914fbe97ebcbbb5fbd63bb3aa898b8676434b59efa66b0549696af09195caeb7775bae98df91adf45b32a8e947c4a8b171e2a8684f46a6c44bc0a643a1c9a2a4d05ba26cb4efa02e76449ea5ab3a9e9bde649e72bf3f9e07441b9b81d848989e304c977bfc0397468df295f9949790c99c7b9048f2848d42642b87b7718484567c2381814cbe810e44f880683d8a7fde59757ecf3b997e97eae17cdc33dc7ba275467747b4e676b31dab750e2c6672d4e1a271942d036fd0cb776f7af1ff
  | 5, 2 => 0xfe9f49d9fdbf5a45fccd4fcaf9d7da2ff94f2194f6d8c77df51d1078f2a0faeaf293b7f2ef00d26ae867a455e6ec18d0e6b3ca03e6394003e5956967e18a3af3e02e772eda75a98dda40a9abd90c1843
  | 6, 0 => 0xa26cb4ef90c99c7b81814cbe521e43fb434be8bf05c241ec034be7d5019030d0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb39c63
  | 4, 0 => 0x89227916478864c5c4ef719ef590673c86892de138df188cea7bcf18c5a739e277c66f5ace713cf0
  | 4, 1 => 0x580e700c6303d60
  | 5, 0 => 0x41200cb21802718cef1846d08c032ac64585a32140800ca4220e3184644888028c800a40308c81
  | 5, 1 => 0x8c600802500d2418c23094a11b46300c210925218c6418c881c82f08465684e118ce788c2d1a407
  | 5, 2 => 0x8ca17bde002063000e040c8b
  | 6, 0 => 0x1842108c63
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_279 roots_279 4 s ws hint
  | 1 => checkCutEntry dom_335 roots_335 5 s ws hint
  | 2 => checkCutEntry dom_361 roots_361 6 s ws hint
  | 3 => checkCutEntry dom_365 roots_365 5 s ws hint
  | 4 => checkCutEntry dom_371 roots_371 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_375 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_335 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_361 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_371 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_375 goalM u ys) : RunD dom_375 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_375 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 94 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 94 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 0 = true)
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
def RootG (s : Nat) := ((roots_375.map (· &&& dom_375)).sublists.all
  (rootCheck dom_375 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_375 roots_375 goal_375 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_375

theorem low_375 : Lower dom_375 roots_375 goal_375 8 := S_375.noCircuit

def dom_376 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_376 : Nat := 0xaaa02a20aaa08888
def roots_376 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_376 : Lower dom_376 roots_376 goal_376 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 17, 25)] (by decide +kernel) (by decide +kernel) low_375

def dom_380 : Nat := 0xaa00aa00aa00aa00
def goal_380 : Nat := 0xaa002a00aa008800
def roots_380 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_380 : Lower dom_380 roots_380 goal_380 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 43, 47)] (by decide +kernel) (by decide +kernel) low_346

def dom_383 : Nat := 0xaa000000aa00
def goal_383 : Nat := 0x2a0000008800
def roots_383 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_383 : Lower dom_383 roots_383 goal_383 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a000, 43, 47)] (by decide +kernel) (by decide +kernel) low_345

def dom_392 : Nat := 0xaaaa0000aaaa
def goal_392 : Nat := 0x2a2000008888
def roots_392 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_392 : Lower dom_392 roots_392 goal_392 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 33, 41)] (by decide +kernel) (by decide +kernel) low_365

def dom_396 : Nat := 0xaaaa00000000
def goal_396 : Nat := 0x2a2000000000
def roots_396 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_396
def pairsG : List (Nat × Nat) := [(35, 43), (33, 37), (33, 41), (47, 43), (39, 37), (47, 45), (33, 43), (33, 45), (35, 37), (35, 41), (39, 43), (39, 45), (47, 37), (47, 41), (35, 45), (39, 41)]
def r1sG : List Nat := [0x23, 0x21, 0x21, 0x2f, 0x27, 0x2f, 0x21, 0x21, 0x23, 0x23, 0x27, 0x27, 0x2f, 0x2f, 0x23, 0x27]
def r2sG : List Nat := [0x2b, 0x25, 0x29, 0x2b, 0x25, 0x2d, 0x2b, 0x2d, 0x25, 0x29, 0x2b, 0x2d, 0x25, 0x29, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727252525, 0x2f2f2f252525, 0x2f2f2f292929]
def goalM : Nat := goal_396 &&& dom_396
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9b0ae2f6110bbdd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a0a000000000888800000000222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028bc38ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeeed59b20449fbb6
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_396 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_396 goalM u ys) : RunD dom_396 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_396 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_396.map (· &&& dom_396)).sublists.all
  (rootCheck dom_396 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_396 roots_396 goal_396 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_396

theorem low_396 : Lower dom_396 roots_396 goal_396 4 := S_396.noCircuit

def dom_397 : Nat := 0xaaaa0000aaaa
def goal_397 : Nat := 0x2a2000008888
def roots_397 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_397
def pairsG : List (Nat × Nat) := [(5, 7), (9, 41), (9, 11), (13, 45), (5, 37), (35, 43), (1, 3), (33, 37), (13, 15), (33, 41), (47, 43), (39, 7), (39, 37), (35, 3), (47, 45), (47, 15), (9, 45), (1, 37), (1, 41), (9, 15), (1, 11), (33, 43), (9, 43), (1, 7), (5, 45), (5, 15), (33, 45), (35, 37), (13, 7), (35, 41), (39, 43), (5, 3), (35, 11), (33, 3), (13, 37), (13, 41), (35, 7), (9, 3), (39, 45), (13, 11), (39, 15), (39, 3), (47, 7), (47, 37), (47, 41), (47, 11), (1, 45), (1, 15), (1, 43), (13, 43), (9, 37), (35, 45), (35, 15), (33, 7), (33, 11), (9, 7), (5, 41), (5, 11), (13, 3), (39, 41), (39, 11), (47, 3), (5, 43), (33, 15)]
def r1sG : List Nat := [0x5, 0x9, 0x9, 0xd, 0x5, 0x23, 0x1, 0x21, 0xd, 0x21, 0x2f, 0x27, 0x27, 0x23, 0x2f, 0x2f, 0x9, 0x1, 0x1, 0x9, 0x1, 0x21, 0x9, 0x1, 0x5, 0x5, 0x21, 0x23, 0xd, 0x23, 0x27, 0x5, 0x23, 0x21, 0xd, 0xd, 0x23, 0x9, 0x27, 0xd, 0x27, 0x27, 0x2f, 0x2f, 0x2f, 0x2f, 0x1, 0x1, 0x1, 0xd, 0x9, 0x23, 0x23, 0x21, 0x21, 0x9, 0x5, 0x5, 0xd, 0x27, 0x27, 0x2f, 0x5, 0x21]
def r2sG : List Nat := [0x7, 0x29, 0xb, 0x2d, 0x25, 0x2b, 0x3, 0x25, 0xf, 0x29, 0x2b, 0x7, 0x25, 0x3, 0x2d, 0xf, 0x2d, 0x25, 0x29, 0xf, 0xb, 0x2b, 0x2b, 0x7, 0x2d, 0xf, 0x2d, 0x25, 0x7, 0x29, 0x2b, 0x3, 0xb, 0x3, 0x25, 0x29, 0x7, 0x3, 0x2d, 0xb, 0xf, 0x3, 0x7, 0x25, 0x29, 0xb, 0x2d, 0xf, 0x2b, 0x2b, 0x25, 0x2d, 0xf, 0x7, 0xb, 0x7, 0x29, 0xb, 0x3, 0x29, 0xb, 0x3, 0x2b, 0xf]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x232323030303, 0x272727030303, 0x2f2f2f030303]
def goalM : Nat := goal_397 &&& dom_397
def NN : Nat → Nat
  | 3 => 3
  | 4 => 222
  | 5 => 405
  | 6 => 91
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xce481029b12b5bf86d4cc671
  | 4, 0 => 0x4e77d4184ba2d066482ec7a1481a081147ad6ebb3f6450503d917f163ce852573bd9584e3b3e82793ae7fe8c3a97ba6836dffbf535ab027234c37dce33fe435832a65a7031ca390a3058a3612f962d622f81f1942f5051dc2f46dfee2dba2aa32cea2e332a522f5b2a23fac92a2102da275874da25e814c5248d25fc22ab5eb721d8e7aa2037cecf1f9f084e1ef72f0d1ee4cefb1dda80d81c716f191a7add491926b899183fa09716d490fd15f25c1515efa499155de7fa155db5a4151ce67e13b9707a13442bfa12583f391251608f1192e52710e196360f4ad5f60cd0e8b608fd2935079dfc41042f5d6f02ebfdb4026b341701fd81ae00b0a20d000a4517
  | 4, 1 => 0x9ccecbd49c0119ce9b607a7a9a3e58c498c204a5989a88529854c47a9784c80a95bca80b95a9239b929017779233f6b4914337d68f2d4b208d07be3d8c8427a689dbbe2087f04adb8500f83884b8626e834db02f831585f082eecb0a827db3bf82755992813df21a80d8fdd3802455677f5458f77d89032c7c30736d7b516ece7840d6c47788be1273c5b4157296d12d71be2e6e6caf4c5a6abb90fa6a00582469a4376168125783659d66bf632779bb6281a9c7622d8344603f725b5f584eff5e7910705d211c5c5c52f1055abdf0dc5a5f0bb75a59f85d59f63f4a59f1798b5953ecce58e862b458e8305e57d69f415579ed8652d144784f3d7b3a4ef8febf
  | 4, 2 => 0xd93e8f6fd78a9d43d53cbbbdd520de68d3ce3070d2d6375ad1ef13fed035a20ed02ec023ce5d2088ce09836dcddb8957cda03d35cc2a2154cc24904bcba374aac855ccebc5f990bec56c734ec490d921c348fb45c293f26ac151c3f8c12a47a5c11f882bc0e6684ac0a97227c014875dbfd975b7bde53e4fbcc626f2bae4c524b8ac60afb7f3f718b7b74b14b7098431b661baf4b3e94d64b358e16ab3022a08b2efd3fbb26b7d73af89c4d6af456d0fae13a8f5ac606a0eac49b3b5ab0d7312a9cdb16da93425e1a8cde1e4a7e4184aa758adf1a70ca6c8a54bca04a467f61fa430e805a40b79cca3a54c64a2026fe69fdd6bbf9dd93cfc9dc078739d80ba04
  | 4, 3 => 0xff35a5d2fed437c0fb8df353fb26ac92f8c56161f73cf986f6ecdfdbf6535028f62ffc88f4b9e0a7f3647699f2bb1a66f25c3541efeae4c8ed030b93ecf66d63ece586ceecce28a7ec8d272beb23b1bde976279de921d353e869350ae851d6e3e7dd4ba5e6f62849e235e53be1f9c027e0470a67d9db74c4
  | 5, 0 => 0x2fc843e32f8b78ed2f81f1942f7e2dba2ec5c8272df5cbb72d8bc1312d4749bf2c2288da289b2a6227d8f34327250e81267b7fb9266575af25ea17f1253498e623f45b082356b79b226f943f21d8e7aa216dc62d200923cc1f5c2f3a1ef72f0d1dca83d11cc299321cb9b11a1bc0cf931a7add491a02b5ba183326ae17ff18f517b24b3d17ae1ad017618c3817267a9216fdec2f167a10ff13b6d4ea12d1def81140be720f4ad5f60f0f6a260eed46bd0d8541e30d46a7330cee243b0c7b43570c3d64070b6e84050abe07b7096318ee0908f01f084d03e207c22eb106f2324106ee6e67063608d404c89e9a035292be025a77ed01789a17012c9eda000a4517
  | 5, 1 => 0x5cee10055cba14615cadd93c5bbda1685b01dcce585803365810521e56bb977156858b0a56830e97523ab100521acc0b51672a5e51635bfc512ae9b5510fbc9d50df9d284fb4cdd44ef8febf4e353b7a4dc458394d38d74a4ce70a384be066764a5a7ab349b5cd7948feadd9488184f8471523ce459b98ab44825c1543c52e15433b9aa74242df8d4155ffb240e4d35840420a903fb639e53f89e48f3f7864ea3f24654a3dc68dc93d76eda43d0da76c3cf2060d3c58df5b3c23d56a3c08a8523aadb98939f1ea7438df4d8a38b52366387e51a5379624a13721924e36c88fac364e762e3425c7a733fe4358334dc70a332de21532b6657c32466921309eda9e
  | 5, 2 => 0x84e09cc0841e65a1836a80df8326dab182058c3081a1513480a01171809e0b458039cd668035fd247ec66d647bb9ab607aac0d087aaa8b5e797f976279646a4a78866a3e7844ba9e7788be12774dac6c771c9baf7716eac074e7600574d8d199742955587315f3a7725967eb72458ccc723cb3f571c7e22470f9897a6f77af4e6dc062316dbfd5176c45b7136c3508736c1dc6936b8a22e26b5415146afb5d8a6af902416ad29ee06a4d0b03697492ab682e9b11682e68bb6741c54b66cee99a66564d1c65d0b93f659d66bf6537bd7f64c31ae764ba664c6492764062d1e0d06281a9c7616a61c9610e10f8603e14885fd1bd4e5f584eff5dbe0c755db3a711
  | 5, 3 => 0xa844e106a7abaf10a79081f8a709f1e8a7038ed8a6e821afa6cb0067a579c41aa5653dc1a5186d2da4f4dc83a4ba443da399edbaa26bcfeba2485590a2049fb7a1dccb76a1dc99209fde3c8e9fdd6bbf9fc60d989f22e71a9ebdbc139e8c57889e73837d9de85ff99d6890ec9cf130bb9bff62f59bc5ad3a9aa6955699e35f339998f6fe989a88529833805798307ede976c3cda96f8837b96403de095eeab8395e8e9f095557efc94edd6b69293e88c923503679202dd9d91c3ec1c8fb19fa98dcabc978dc77cd28d4a259f8d47eb0f8ca455ab8c8928938c6ca7358c155d268b2e39ca8a726ab589fa211c88cdd3db88617ca186cef66f85cd5a47857dcf58
  | 5, 4 => 0xcda82c80cd849bd6cd4a0390cc4218f1cc09eeb2cbe333ccca2b5b13c9cc75eec8c15705c8b6c442c855ccebc8559a95c816f48ac7338cfdc731cafcc6ff98d0c63e95bac5d50ba5c52bcbeec38737a9c2f8673cc2b73b39c23eaeafc1b1b5d0c158b9e1c0c03e31c07d26d4becffd33be6668f6bde53e4fbda2a5b1bd79417ebc9e46d4bc6bf146baa71669ba53ab6fb5c72eafb42cc6b5b429fb65b42483cbb3dac0acb3022a08b2e21d89afada9a1af23a41caea00b49ae96c2ffae5d199aadd785bdad705c13ad552efbacc6f261aca05fa3ac72f570abfa4032ab761289ab47522bab3e711dab2a43c2aae8b0a2aa954b83a9f09676a95f54aba92dca98
  | 5, 5 => 0xf2851ff8f282f027f25c3541f1eb1df6f172f667f171944af13ff884f0010f8af0005cc7efc34c50efc18a4fefa3675bef8f5823eed1cce5ee9b14aaec7185ccec129313eb8edf03eb88268feb46fa8ceb271597eabed905e9bb2cf0e8d1d481e8b0ff1fe6f62849e6cda5bee6bb16a3e45e64e8e418b5e4e2fd98dde2ad61d4e25117dbe1492d3cdc38df47dadc1ff0da666c78d9cab89ad9ac70bad994005fd99143a2d83654d9d821b3e2d77a85c4d727330ad65fce2cd53d33f6d5301ef6d514f1ded4b418a5d45905a1d437dee9d3d7117ed3ce3070d3ba0315d382d1f3d337334bd2fe3400d28055c9d1ef13fed11e43f7d0d4a059cf5abfbace09836d
  | 5, 6 => 0xff41e6b6ff311d25fe9ab557fd5a589efcddb626fb8df353fb5fe635f9ae034af9492857f91fca2ff8de06daf8bd8363f87e2d98f7b4761ff6676fbaf425cca5f40ba9e7f401dbd4f3e4f502f345ef97f2bb1a66
  | 6, 0 => 0xb3022a08b0523d8fab761289a95f54aba7038ed8a2bb3141a29b4c4c968143f39204f22f8ca455ab8c8928938b2e39ca8a726ab586cef66f808a8d637e73cf857a2b71ee71c7e2246f77af4e6afb5d8a6721e056662b543664b538556414965863525f39629e7a776055f4fa5f6dc6fe5e3f371c521acc0b4b4ee0af493822d148feadd946e7effb45dafcfe44825c1543c66fd843a54920433b9aa7426b9e3740420a903cf2060d3cd95dc438f4c58934993625332de2152a1480a0253498e6226f943f1dca83d11d44eff41cc299321aabdb5419c9091b17b24b3d1679049816558be6146246ba11d93a220e2034b00df9c1bf0cd00db8045b40ed039b7f2b
  | 6, 1 => 0xfe895a83fbf692caf9dfd4ecf751825cf53ac47ef1f39a31efdc8a71efa3675beb6038adeb271597ea19773fe6f62849e56a026ce396bf8fe37e1746e2835ddedf997f0bd8e1fce2d1ef13fecdf01046cb2b0b9fc3a075cac07d26d4c06dc29dbe6668f6bd1dbe1ab4c4ee32
  | 7, 0 => 0xfbf692caf9dfd4eca29b4c4c226f943f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x802e233802823384762c3
  | 4, 0 => 0x44230b0545d57342c48034130a4803e2309480622316480231b0a4806248234804944234807b402348062442948062231447a44230548078442348066231748062481f45d4423054
  | 4, 1 => 0x807a3e23473623e234805d3b344805d3e234807c422342317100547e4823054803e230a4807d2a234807a231b4805d34134806223194806a3e234805d231b4805d3c23480763e234
  | 4, 2 => 0x803e230b480704434462341b0547e44230548023170a47d54230548048340a4807d422348042340a4806648234807623174807d512348023170947d342c05484807d2c480624e234
  | 4, 3 => 0x7d2c23054805d43234805d3b2345d573e3448023170b4805d23134807d2b234802c230648062342548068442348023130a45d3e34314807a2317480624c344624623054805d23174
  | 4, 4 => 0x62231b1345d5734174805d482347d3e34054623413054807044234805d4223480372310444231005462231b054623c230548048230a48042230a4442306054624723054623417054
  | 4, 5 => 0x803e2310462231705486623e234806227234803e23064807a2b234805e23174663417054807d52344623e231348076442345d3e31234623e2305480623a234805f40234806240234
  | 4, 6 => 0x7a3e3405480792c23462483e2346b44230547d3e230546144230546223130543e340a0545d44340d47644343148062230f4807d402348040340a4663e23054624523054604423054
  | 4, 7 => 0x80624f2345d341705480622318480603e234807a523445d57443447d231705434170a05480713e23462482d054662317054807d5223462481f054624323054802623174804a3e234
  | 4, 8 => 0x76443123480231e10462442d0548040230a487807d2c44b4423054807a5434462441f054806246234654423054806b3e23480613e234624823054794423054806223124624223054
  | 4, 9 => 0x806b231748062231548076342c4806123174806f442345f442305480623f234624423054845d442247a3e230545d3e23054806023174845d3e234805d402345744340b43e230a054
  | 4, 10 => 0x8062231b4804b3e2348036231745d2317054724423054804434084807a522345d57442348076542348069443447d482305423170a05448340a054807d2c23480793e234664823054
  | 4, 11 => 0x644423054806229134803e231148062412347d4423054805f3e23480623e2348077443448062231a4804b341e4664423054807a5423476443405484764434480622917480231b114
  | 4, 12 => 0x807a2c23480663e2345d4823054805d341b480763e344804423084806944234807d231b448230a05480341b0a4805f2317480622317480723e23462502305480762c234807844344
  | 4, 13 => 0x8062231c4803e2307444230a05480623b234807744234807223174804b231e4634423054764423054847644234442309054807d3e234806223134624023054
  | 5, 0 => 0x8072443423500805d341746244341e055848062441e5803423170a58062232017500807d23174008034170a480624d4434587807d4434580623123175805b44340b562443e2305580622c2317580795d44235005d4423054
  | 5, 1 => 0x8062443431580623e231b562442317055624844340558066443423500804b44234805b44230a580623e392358062524423500806248234806244340d580623e2f235805d3423175008079442340080624223480766244235
  | 5, 2 => 0x80622f2317500805f442340080624423400807a3e234804423220a5625b48340556244230504500805d3e23480625444235807d44342358962443e2358462442305500803e230a480624424235805d5b4423580623723175
  | 5, 3 => 0x8062583e34580755d44235008023170a480624d4423587807d44235878044340a580725b342c5807d7644235805b442c0a580623417055806239231758480623417562442305025878062442c5805d442322580625744345
  | 5, 4 => 0x8480623e23500623e340548062403423580625a44345807d443431589624423055807d5d442350080624034480623e231758062231710500805d231746244231e055625b44340550080724423481806223175805d5b442c5
  | 5, 5 => 0x807d44234805d54443455d5b574434562443422055806244312356248442305584806244225625d574434580764434235805444340a500806644234008076443448062442c2358044342309580623e23055623e3423055
  | 5, 6 => 0x806244230058480622317500623417054665b4434055806257442358072442c2358044340c0a5807a44342358073624423580624434325805d443423580625b341b58b8044340a5807d6254235804434230a5806239231e5
  | 5, 7 => 0x8044342c0a580622a23175804434230b5625b442305587805d442358062583e235806d624434580622317135878044230a58980623e23580623e231e580625b3e34500806250234805d44340c58062231705562342317055
  | 5, 8 => 0x805444230a5805b342c0a50080764423462443534055807d622c235805d4434315807d44232050080442309400623e23054805d44342c5807d4431235804434310a580623e3422500806240234807d442c23562442305015
  | 5, 9 => 0x805744340a5818062442358062564423580625b3923580623e2b2358980622317580623e231d5008044230a462442305035805d5444235805d5b342c562442322055806244231b58062443c2358062231e17580342317105
  | 5, 10 => 0x80625b342a5807d54342350062231705400624834054806e5d44235898061442356662442305580623422175625b442c0557562442305500807a4423480624432235805d57443458062443e235806223170e500805d44234
  | 5, 11 => 0x807d4434055807d443923584807d44345008044230b4624434240558c805d44235806d624423580625144345807d442f2355d5b443405580625b433455b44340a0557d62442305580625b3e2358062482305562483423055
  | 5, 12 => 0x8062443023562443523055805d44312350080231710480624423055624434230558880624423584805f442358480624423500624434054805d442c235804431230a580623e23225806244231756254443405580442c230a5
  | 5, 13 => 0x807d623e235005d57443448062442a2358062523e345807d342c235807f5d44345805d443e3458a8062442358062442302500807d342c46244340c055807d443e235806244231358075623e23580443e340a580625b23175
  | 5, 14 => 0x806234231b580623c34235806257342c500624823054008062341b4805d5b3e34500807d542348762442305580624443235868062442358062232217580625b342b5806254441e580443423065805b3e340a580625344235
  | 5, 15 => 0x6244343105580664423055664434230558075622317589806244235625d4423055804434170a500664434054806239340c5806d5d443456244342c0558062543e345848062442c56244230a05580443423105807a5b3e345
  | 5, 16 => 0x625b342c055807d44230557d443423055806244422358044340a055806244230e584807d4423580623e34235805d4434175007d4434054848044340a58062443323562442423055878062341750080623e34480625144235
  | 5, 17 => 0x8062442b235806762231756e62442305580443e230a5625744340558062443d235805d5b341758079624423580623e340c50062442305480725b44345805b34170a580624844235807d6223175807d443023562544423055
  | 5, 18 => 0x8062573934580625d3e2358c624423055807d44231e5807d44342158044341e0a500804423064807a443e23580623e230a58062523e23580623423175805d443e2350080623417400807d2c23480665b443458780623e235
  | 5, 19 => 0x806d5d4423562442c230558062543e235807d3e34235806144342358062342313500807d3e3440080623413400804423104807a623e235008062231b40080623c23484806240235805d44341e580623e34315898044340a5
  | 5, 20 => 0x4434230a0558062573e34562442320055625b3934055805d4423175007d4423054848044230a5806c6244235838062442350044340a054878062231750080623e234807d443422562443123055804423170a500664423054
  | 5, 21 => 0x80625423175807d34231758062343117580625d231758062442303562443e34055805d4423055806e623e2355d44342305584805d4423580624334235005d443405480625944235806223170a580745d442358044230a055
  | 5, 22 => 0x8280624423580623e38235807d44232158044231e0a5805b44340a500806044234806257341758062483423580625244345008062231748079443423500806248344008062423448c80623e235805b4434095625b3e34055
  | 5, 23 => 0x807a5b44345008061442340080622313400803e340a480624434245806223170c580625044235804b443423562442f23055805d44231e580623e31235805d5b44345898044230a562443417055806e622317580623e2c235
  | 5, 24 => 0x44230a054807a3e34235807d442322500807a3e3448c806223175804434220a5625c4434055805d3e34235625b341705500805d3e34400806b4423489805d44235803e34230a56244392305580623e2320500807d3e234
  | 5, 25 => 0x858062442358062444023500806243234805d4434225805f4434235
  | 6, 0 => 0x80624423400806254442350080625b342c500807d44342350000807d4434480624434312360080624434315806244342c2360080625d4423500806244342c500806244230a58c80624434236008780624423580625b443405600806244340c5806e624434236
  | 6, 1 => 0x805d44342350000805d4434480625b554434600804434230a500806244232050080625b393450000807d4423400008044340a40080624431235008062442c2358062443934236806244342f236008c80624423500625b443405500806e62442350080625744345
  | 6, 2 => 0x806244341e5008062443e2350000805d4423400008044230a40080625b34175806244342305684806244342360080624434055008062443923500848062443458062443423176008062442f23500806244341750080625b3e3458062443e34236008062443e345
  | 6, 3 => 0x62442305400806244342250080623e34235000080623e344008980624423500806244231e50080625b4434580625d5b4434680625b44340a60080624423055006244342305500848062442350000624434054008062442317589806244342360089806244345
  | 6, 4 => 0x80622317400878062443450080625b442c580625b4439346008075624423580625b44342f60080624423225000080623e23480625b57443460080625b44235807d624434236008062342317580625b4434316000080623417480625b44342c68c80625b44346
  | 6, 5 => 0x8b806244345008062443423500008062443448062544434236008062544434580625b443e34680625d443423600805d5b4434580624434230a600805b44340a500807d6244235
  | 7, 0 => 0x806244342350080624434480625b4434500806244234
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80a0000080a08080000080802020000aaaa02020000020200aa0000aaaa00aa000000aa00aa00000000000a0000aaaa000a000000aa000a0000000a00000000aaaa00000000aa0000000000a0a0000000008888000000002222000000000a0a
  | 1 => 0x2020000022222020000020202020000000000a8a00000a8a0a0a0000aaaa0a0a00008a8a0a0a00002a2a0a0a00000aaa0a0a00000a0a0a0a00000a000a0a000008080a0a000002020a0a000000000a0200000a020a000000aa000a0000000a00
  | 2 => 0x880000008800808a0000808a8080000088888080000080808080000000002a2a00002a2a2a2a000022222a2000002a202a0a00002a0a2a0000002a0028280000282822220000aaaa222200002222222200000000222000002220220000002200
  | 3 => 0xa0a000002000a0a000000000a0800000a080a0200000a020a02000002020a02000000000a0000000a000a000000000008a8a00008a8a8a0000008a0088880000aaaa888800008888888800008800888800008080888800000000888000008880
  | 4 => 0xa2a000002200a2a000000000a2220000a222a2020000a202a0aa0000a0aaa0aa000000aaa0aa00000000a0a00000aaaaa0a00000aaa0a0a00000a8a8a0a00000a2a2a0a00000a0a0a0a00000a000a0a000008080a0a000008000a0a000002020
  | 5 => 0xaa0000002200aa0000000a00aa0000000000a8a80000aaaaa8a80000a8a8a8a80000a800a8a80000a0a0a8a800008888a8a800000000a8a00000a8a0a8000000a800a2a20000a2a2a2a20000a0a0a2a200002222a2a200000000a2a00000a2a0
  | 6 => 0xaa8000000000aa220000aa22aa2200002222aa2200000000aa200000aa20aa200000aa00aa2000002020aa2000000000aa0a0000aa0aaa000000aaaaaa000000aaa0aa000000aa88aa000000aa22aa000000aa00aa000000a000aa0000008800
  | 7 => 0xaaa80000a8a8aaa00000aaaaaaa00000aaa0aaa00000aa80aaa00000aa20aaa00000aa00aaa00000a0a0aaa000008880aaa000002220aaa000000000aa880000aa88aa8800008888aa8800000000aa800000aa80aa800000aa00aa8000008080
  | 8 => 0xaaaa0000aa00aaaa0000a8a8aaaa0000a2a2aaaa0000a0a0aaaa0000a000aaaa00008888aaaa00008800aaaa00008080aaaa00002222aaaa00002200aaaa00002020aaaa00000a0aaaaa00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8079c0132cb622e00018001128002020c7e7c0ae97ff03df80e5c02204ff02c6dfffc3ffffff3bffdb79c353efb63af1987803536c203aa0c7ffc0bfbfff23ffc379c013afb622f18079c0132cb622e04787c0ac93df015f048600ac1049010e4702008c9300011900000000000000004787c0ac93df015f0085c02000df0046
  | 1 => 0x4787c0ac93df015f4702008c93000119000000000000000098fdc3736cff3ae6c7ffc0bfbfff23ff80fdc0332cff22e6c7ffc0bfbfff23ffc3fdc033afff22f780fdc0332cff22e680fc00332c6922a6807800132c2022a080fdc0332cff22e6807800132c2022a080e5c02204ff02c6048600ac1049010e0084002000490006
  | 2 => 0x20003c000000c400b879ff536cb6fee038003f404000dc0038003f404000dc0038003f404000dc00c7ffc0bfbfff23ffc7ffc0bfbfff23ff478600ac9349011f84ffc0bf3cff23ee048600ac1049010e471a009dbb002139c7e7c0ae97ff03dfc7e7c0ae97ff03df8060000204200280478600ac9349011f048600ac1049010e
  | 3 => 0x3c023fcc5000dd0838003f404000dc003c023fcc5000dd0867023c8c9300c51967023c8c9300c51920003c000000c40024023c8c1000c50820003c000000c400b8fdff736cfffee620843c200049c4067f9ffffdfbdffd7f38183f516800fc2038183f516800fc2038183f516800fc2038183f516800fc2038003f404000dc00
  | 4 => 0x3c863fec5049dd0e38003f404000dc00e7e7fcae97ffc7dfa4e7fcae14ffc7ceff7bffdfffb6fff9fb79ff53efb6fef1b8783f536c20fea07f87ffecd3dfdd5f7f863fecd349dd1f7f023fccd300dd197f87ffecd3dfdd5f7f023fccd300dd193c023fcc5000dd0838003f404000dc0038003f404000dc007f023fccd300dd19
  | 5 => 0x24863cac1049c50e20843c200049c40620003c000000c4007f9ffffdfbdffd7f7f1a3fddfb00fd393c1a3fdd7800fd287f1a3fddfb00fd3938183f516800fc2038183f516800fc207f023fccd300dd1924023c8c1000c508ffe7ffeed7ffdfdfff623fced720df99ffe7ffeed7ffdfdfb8603f424420de807f863fecd349dd1f
  | 6 => 0x38003f404000dc00e7e7fcae97ffc7dfe7e7fcae97ffc7dfa0603c020420c68067863cac9349c51f24863cac1049c50e67023c8c9300c51920003c000000c400a4fffcbf3cffe7ee6787fcac93dfc55f67863cac9349c51f24863cac1049c50e6787fcac93dfc55f24863cac1049c50e24023c8c1000c50820003c000000c400
  | 7 => 0x7f1a3fddfb00fd397f87ffecd3dfdd5f7f863fecd349dd1f3c863fec5049dd0e7f863fecd349dd1f3c863fec5049dd0e7f023fccd300dd1938003f404000dc007f863fecd349dd1f38003f404000dc003c9e3ffd7849fd2e38183f516800fc2038183f516800fc203c863fec5049dd0e3c863fec5049dd0e38003f404000dc00
  | 8 => 0xbcfe3fff7c69ffaeff7a3fdfff20ffb9ffffffffffffffffff7a3fdfff20ffb9bc7a3fdf7c20ffa8b8783f536c20fea0b8783f536c20fea0b8783f536c20fea0ffffffffffffffffbcfe3fff7c69ffaeff7a3fdfff20ffb9b8fdff736cfffee6b8783f536c20fea0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x764322a3c0702464764322a3c0702464bff0b7bbb29cab470900100820040202b6f4afb79a9ab9d524a40e36988238d10004080408021090b6f0a7b39298a94524a00632908028412400022280002040b6f0a7b39298a9459250a1810218810480b0851012888901b6f0a7b39298a9450000000000000000364022a380102044
  | 1 => 0xc48440d035098000c48440d035098000c48440d0350987fe336bbf0f42e67fff3b7bbf2fcaf67fff3b7bbf2fcaf677f4332abe07426667fe336bbf0f42e677f4332abe07426665b433089607406267f4332abe0742666490310086064062249031008606406225b43308960740626db53b189627c87265b43308960740626
  | 2 => 0xd253a18142788524a4b087329288a941b6f0a7b39298a94580b085101288890100000000000000007f4f7aefed7776fe490f584c6d6756ba5b4f78cd6d7756be7f4b72ebe575666e5b4b70c96575462e764f6ae7cd7374fcbffcffffbf9ffbdf090c584c2d07529a090c584c2d07529a090c584c2d07529a090850482505420a
  | 3 => 0xc48440d035098000c48440d03509880b8c5501789c909801cc9440f0bd198000c48440d035098000c48440d0350988018c1400709c1080008404005014008fff3b7bbf2fcaf67db53b189627c8726f6f3a7b3d2f8ad65f6f3a7b3d2f8ad65d253a18142788524c0b3851052e88d214003000040600420d2f3a59152f88d25
  | 4 => 0x90c584c2d07529a090c584c2d07529a891cd94c2f0fd39a8918d148270dc30aa4bccf769f8bf9d924ac4e769d8378d9000c48440d035098b6fceff79f9bf9dd92fcedd51f9bd99db6fceff79f9bf9dd80bccd541f8bd99980bccd541f8bd999801cc9440f0bd19880bccd541f8bd999801cc9440f0bd198000c48440d035098
  | 5 => 0x490b50486565462a5b4b70c96575462e490b50486565462af6ffeff7dffbfdfdf6ffeff7dffbfdfdd25fe9c54f7bd5bcc0bfcd545febddb9f6ffeff7dffbfdfd400f48444d6354b8d2ffedd55ffbddbdd25be1c14779c52c89bcdd5c3f8fdb9b89bcdd5c3f8fdb9b090c584c2d07529a090c584c2d07529a89bcdd5c3f8fdb9b
  | 6 => 0x490b50486565462adb5ff9cd6f7fd7be490f584c6d6756ba490f584c6d6756badb5ff9cd6f7fd7bedb5ff9cd6f7fd7be490f584c6d6756ba490f584c6d6756baff5bf3ebe77de76efffbf7fbf7fdef6fdbfbf5d977fdcf2ffffbf7fbf7fdef6fdb5bf1c9677dc72edb5bf1c9677dc72ec91bd148676dc72adb5bf1c9677dc72e
  | 7 => 0xffffffffffffffffffffffffffffffffdbfffddd7fffdfbfdbfffddd7fffdfbfdb5ff9cd6f7fd7bedb5ff9cd6f7fd7bec9bfdd5c7fefdfbbdbfffddd7fffdfbf490f584c6d6756ba490f584c6d6756bafffbf7fbf7fdef6ffffbf7fbf7fdef6f490b50486565462adbfbf5d977fdcf2fdb5bf1c9677dc72ec9bbd55877edcf2b
  | 8 => 0xdb5ff9cd6f7fd7beffffffffffffffffc9bfdd5c7fefdfbbc9bfdd5c7fefdfbbc91fd94c6f6fd7baffffffffffffffffdb5ff9cd6f7fd7bec9bfdd5c7fefdfbb490f584c6d6756ba490f584c6d6756ba490f584c6d6756ba7f4f7aefed7776fe490f584c6d6756ba
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841400061040001840c00051030001041000021050000841000021030000840800000060000001400000040000000c0000002000000040000000
  | 1 => 0x2300520300230414004c1050012441400481040012040c000e10500028414000a1040002840c000a102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 141 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 141 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 141 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 141 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 141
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
  | 3 => 8
  | 4 => 248
  | 5 => 425
  | 6 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xdebcc0438891348385d454c58589171878d67cd35be7dc1e5046bd8029c11a26
  | 4, 0 => 0x35c59f4c351ffef734663eff344fc9c133c331b233a677223363f4e032b6657c31667ff730c42d7b3016dc5e2f2afa552e95045d2d662db22ce2f6122beeaa402bad8d862a41852528d76b0b25bd3bfe255f56672356b79b226f943f1f66bbbf1f5cba391f1daf681dc0d01b1b7f0e451ad697751aabdb5419f9496f167a10ff16436c211501bfc314e72e511458930413d560561378e40313283ba91261853111d5eb0b10e163e0108f35b51086da6b0d46a7330cee243b0c4194270c33be7b0b6e84050ad4358d0a26a6290a169b1d0802268d07c22eb107871d0b07066e0f06f2324106c09289061025e5052a6b5005168dd2035eeaed01943b7601914387
  | 4, 1 => 0x8583e9a284ef177b83d0aabb8326dab182c43a9f80a4668e7e7ce7757b84b2b67a1e395279664780774dac6c7673d846762dfcc07554333775497da974f0fab1725967eb723330c66fc505276f77af4e6afb5d8a68c8c89f64b82bbc63f46853634f19fd62d1e0d05f608b885e3583665c7138e55c28a31b5bd79c9d5a971b5e5a347b4c588cef8757bab9a8579496145572b56554f943d951672a5e4fa7ee114f54b8014e84890349c9a89849a37173492e6f1b48abf9a647267ea247013b2046e7effb44f38a1d441f8d07433b9aa7426b9e374039094c3d76eda43d0da76c3a42217d39f1ea7439a6d6b539a48526386daefa36c88fac3669803735e9511d
  | 4, 2 => 0xca2b5b13c9f330d4c9cc75eec8cf33adc8c15705c8812a33c8559a95c75b2575c751e762c455c77bc37ebf5cc23eaeafc22f19b2c0921400bf4d8c52be6668f6bd5791cebd4e39e1b7297003b474e894b270e5b6b22e3a27ad7ed6ceab3e711da9a67ca5a99fdc57a95f54aba93d7beaa8d4141aa79f00d0a634fcf0a579c41aa4944251a313b557a03197b29fc60d989fc5db429f0397999ebdbc139e6f456d9d69d16b9ab93bf29a0bd2fb99f2f3a999aeef5c98adf807988fc8d89819b2d4963bae1195557efc952fc9799436679f925505d190c4d8378f6437c58d47eb0f8cc30fab8bded9508a726ab5875f90af86fa058386cc716d86c542b986b5adbc
  | 4, 3 => 0xfec8b587fe9ab557fccf9714fc8a49e7fac6f848f9dfd4ecf9492857f6ccfae6f6676fbaf6550fa8f54ac185f53110c8f425cca5f3e1afc6f282f027f246d822f1eb1df6f1698a1cf096f946f0926bdff045b62aefafe144edea51acedb3acceed629cc2eb29b127eabed905e9c1a13ce7ff7662e6bb16a3e63d284ce4b6e7e0e45e64e8e2e3bf29e06d69e2df326f5edf09df77dd677c38dd04a7e7dcdd33cedb9f9e1cdb00a509da5c3e61d96dc25bd77a85c4d644786dd60af604d2fe3400d296ed3fd22f9baad1cd3b3dd1a4003fd12f4a30cc146e75cb960d52cad4b746
  | 5, 0 => 0x2b0f27292ae8c5982a1480a02a04b74929b57a3229abc76029aaf1ad299a4d1a284fddd5271919d626ad2d0b2527475524a917f7243946842371da31230609c52250c7b5202023aa1f5560eb1d64d4e91d44eff41d1247901d0bd9581c62492b1bfc90391b36b0851b356ec21adb83641aabdb54195d203f1937448316558be61606cae615b556f814e72e51146246ba13941617137f9ff1121dfa3611d93a2210c4573d0f06654e0df9c1bf0dbeb6db0d73a31c0d70aa6a0d60e63c0c0976d20b9608540a26a62909b6a9ce09afbd68097c0fbe0871c08406d662e905e3b6e204b78a6c0490f9e20462c5f7045b40ed034f644601c37b990184c14d0071a21e
  | 5, 1 => 0x4e8cdc5c4e872b6d4e7d13054de7dd5c4c9f055d4c57a0b24be1aa544b9175924ae087084a8634544a108a9849f0686c49c9a89849bd0ee6496df8b1495feac349549e5b493822d14869ca27470f744a46e7effb46cf477846009f4e45d4af474556b430453015c44435507c43c66fd843a54920438e0740434a6da742fa638f42c455c1426b9e37426942ee3f9edbbe3f84cdc63f6eb7773ed839d93eb205f83e968a393e10f65c3c335b943c0f5f443c02b6ed3beb0e143ac29fe63a42217d384ce22e371c9ac336de07ab363637c1352e4d223523e7be34993625342a550e32a5408a32721d7b2e2bd81e2df34f442db21b672d20b9352ceb00402b4ebea5
  | 5, 2 => 0x75fc983574867c54747169a772e6d27372be05f772a049eb7287ed4e7273e9ea71539fe0710937ab70d10d6c6fa3c1046f9f339d6de3e7546d5eec306d592a9d6cc50fcf6a0429396a018ccc69a5441469731e4a696a643a691c8b47690cf64a684619ca683ecb94682aed9a67fe76ca6721e05666690e886639da1e64fbf58164f2681764b82bbc647acd676414965863c279d063859dd363525f39629e7a7761a619a86158d25c6087bb005fdd62595f6dc6fe5ee155315e3f371c5cb7147c5bdd330e5a971b5e5973f94a578a157655653c8d53f9e87d53de7df8537884eb523b86b3522a0c6d521c4db550efd80f503bf2da50168fe04ff21d844edd0229
  | 5, 3 => 0x9cbcf1e29c9c0c9b9c10a3be9b03a93d9af7785699aeef5c9960ccbf9921f67d98c8fa8e975637e696a5c90c9673a6a794e9822b940e878193f0e6f693dc31f39344d602921b0d4a92175716919cb59d90ce8ae790ad642f8fdfe5d78f768e038f1bf04c8ec999718d725f408cc5df578c5239238c31126b8c2ea0e38b936f9d8b23741389e891af8938641089177a5388f3292388b4686c883518e78693e4c986104bf6860703ac8546d3cf8476d75f8437330e83e3361d82a29d4b8048c4248019d4c97f1befbd7f0b3d847f04e4957e7a32957e73cf857e58625c7d24ff707bfdc04e7b449d567a2b71ee79dc10987976914f78a3b405770cd258762dfcc0
  | 5, 4 => 0xc2ff1fb0c2556c84c22f19b2c189b7ecbfe5f739bea3d277bd57ed97bd567283bbd49555bbc50ae9bb88f691b9f39e8bb9c15888b86fa52ab694b1bcb5aa58bfb3ecf0eeb3712997b24c609db1d6ad25b1c82363b15706acb11cb167b10482c1b104410cb05a7a48b0523d8fafa69586ae9773b7ae08da42add00ed9adb94732acad74a3ac75e20dabde2884abc9464eab325c9ea9efb608a91440eca8d88377a81d5399a7f99049a79afcd7a739a1b0a6e9f23da49151f5a48d7fa1a3d45ca9a2bb3141a29b4c4ca2901c19a22c60d4a20650a2a1a4d4e0a03197b2a02704efa015dec19ff16ae09f8735379f3fd5ed9daad77e9d454c529d1f859e9d163ba7
  | 5, 5 => 0xe56a026ce4e0eb17e4d126e9e4b6e7e0e454ca3ce396bf8fe2835ddee0ec506bdfe20131dfbd448fdf326f5ede46a396de3a1812dd53f78fdcf50ae8dc7cb041d9e6c5ffd9944214d8e8dac4d8e1fce2d89cdf87d7e4c3cad6b22763d6a15dd2d6490685d5ad935ad4a527b6d4976955d41f38e8d24fba19d20b643bd1c2b237d0900adcd02667dccffa86f6cfe89268cfaab85acf559de9cd211148cc7da3ddcb960d52cb7bea94cb5535afcb2b0b9fcabc2027cab63044ca349433c9f330d4c961828dc8e1d4f7c8a59e14c7cf9540c7709d74c60b5557c5af44f1c54cb135c4e4e11fc4d25fadc4a06311c4052081c3e1c679c382d3c0c36752b4c30fee8d
  | 5, 6 => 0xff4933f0fe895a83fe3d52adfe1d6db8fdebc066fd34e709fbf692cafb649bb5fac6f848fa764a72f9dfd4ecf8cec5eff87851bbf83a77adf7e55d3cf6ccfae6f6cc6fe7f53ac47ef4d51596f482883df429f1c7f3dd90ccf3311040f16fc850f0a78530ef6f59a2ef1e5b7dedea51acedc5cc93ed621f00ec94dfd4ebf71207eb6a8dd3ea421fa5ea27a0adea19773fe9497acfe65d876ae636a0c9e5e631d6e5ab4ee9
  | 6, 0 => 0xedc5cc93e9497acfe780c04ae4a68574c36752b4c189b7ecbc0a5c69b9f39e8bb268fb6dad16b84da744d1e3a4b20a2a9d1f859e8e2579cc7c422fcc6a452f4c62af15eb3beb0e143ac29fe636de07ab272f46e51d4d6e631b36b0850c0976d206faae7c0184c14d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xd1f5039c50
  | 4, 0 => 0x62529324e9344f111c68148683a1493b4e23dce84848b024fa224e4381866889511c526c18110c42
  | 4, 1 => 0x310c840627408c411e0649e0841db51244e1484318921419004a483b2528c9c299892419a1a10441
  | 4, 2 => 0xb0c474212649889185af6244368132193026051210461224e8ac92821c5042d223204731e90320ed
  | 4, 3 => 0x72448196cca86024c102ab428404640c5161092301c2e4990c11e4e8dab10a4e742492
  | 5, 0 => 0x4812830c20100020a020204400004c00c23219281048130cc84980112523690294a1082042048c8e
  | 5, 1 => 0x20869ac8064c880210604044318c40104686052208cc110021389681906400062099214984689c03
  | 5, 2 => 0x30002424441586140c46404c2b312348c0010c682092619906690604202400c844c1004824600588
  | 5, 3 => 0x2488909101a8c493050e03248430823204243004424682000271124088604982070a290101120102
  | 5, 4 => 0xa806340503012c31256318da140cc4b2006119a01a111418400a0e0300090006048c7620cc265460
  | 5, 5 => 0xc82485241b44340d884242018cc10000020c8c709201901221a2005503209278b9094812409842
  | 5, 6 => 0xd00006001a30140042451100010990408463024f6a8d23ab103
  | 6, 0 => 0x630004401000000600080418c4019044
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_292 roots_292 4 s ws hint
  | 1 => checkCutEntry dom_319 roots_319 4 s ws hint
  | 2 => checkCutEntry dom_353 roots_353 4 s ws hint
  | 3 => checkCutEntry dom_365 roots_365 5 s ws hint
  | 4 => checkCutEntry dom_383 roots_383 5 s ws hint
  | 5 => checkCutEntry dom_392 roots_392 6 s ws hint
  | 6 => checkCutEntry dom_396 roots_396 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_397 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_292 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_319 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_383 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_392 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_396 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_397 goalM u ys) : RunD dom_397 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_397 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_216 : ∀ i, 216 ≤ i → i < 222 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 216 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 222 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96))) (range_split (range_split z4_120 z4_144) (range_split z4_168 (range_split z4_192 z4_216))))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 405 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 405 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 (range_split z5_360 z5_384)))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 91 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 91 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 4 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 0 = true)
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
def RootG (s : Nat) := ((roots_397.map (· &&& dom_397)).sublists.all
  (rootCheck dom_397 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_397 roots_397 goal_397 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_397

theorem low_397 : Lower dom_397 roots_397 goal_397 8 := S_397.noCircuit

def dom_404 : Nat := 0xaaaaaaaa
def goal_404 : Nat := 0xaaa08888
def roots_404 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_404 : Lower dom_404 roots_404 goal_404 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 17, 21)] (by decide +kernel) (by decide +kernel) low_324

def dom_407 : Nat := 0xaaaaaaaa00000000
def goal_407 : Nat := 0xaaa02a2000000000
def roots_407 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_407 : Lower dom_407 roots_407 goal_407 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_301

def dom_408 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_408 : Nat := 0xaaa02a20aaa08888
def roots_408 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_408
def pairsG : List (Nat × Nat) := [(51, 59), (51, 55), (5, 7), (49, 53), (5, 21), (9, 41), (19, 27), (19, 23), (49, 57), (9, 11), (9, 25), (39, 55), (13, 45), (17, 25), (17, 21), (5, 37), (35, 43), (1, 3), (47, 63), (33, 37), (13, 15), (33, 41), (13, 29), (47, 43), (39, 7), (39, 37), (35, 3), (47, 45), (19, 3), (47, 15), (35, 55), (13, 61), (17, 27), (17, 23), (9, 45), (9, 27), (35, 59), (1, 37), (51, 63), (33, 53), (1, 41), (9, 15), (33, 57), (5, 53), (9, 29), (1, 11), (33, 43), (19, 59), (19, 55), (13, 31), (17, 29), (49, 61), (5, 23), (9, 43), (1, 25), (1, 7), (5, 45), (9, 57), (19, 31), (1, 21), (17, 57), (39, 63), (17, 53), (5, 15), (49, 59), (49, 55), (5, 29), (33, 45), (35, 37), (13, 25), (13, 7), (35, 41), (47, 61), (39, 43), (51, 27), (5, 3), (51, 23), (13, 21), (19, 11), (49, 21), (35, 11), (33, 3), (47, 31), (39, 53), (49, 25), (47, 55), (47, 59), (51, 57), (17, 3), (39, 23), (13, 37), (13, 41), (35, 7), (9, 3), (39, 45), (51, 43), (19, 7), (49, 41), (49, 37), (19, 25), (13, 11), (19, 21), (51, 53), (39, 15), (39, 3), (47, 7), (51, 3), (47, 37), (47, 41), (47, 11), (1, 23), (5, 61), (1, 45), (1, 27), (17, 59), (17, 55), (9, 59), (35, 63), (1, 15), (19, 63), (1, 29), (33, 61), (5, 31), (9, 61), (1, 43), (13, 63), (17, 61), (5, 55)]
def r1sG : List Nat := [0x33, 0x33, 0x5, 0x31, 0x5, 0x9, 0x13, 0x13, 0x31, 0x9, 0x9, 0x27, 0xd, 0x11, 0x11, 0x5, 0x23, 0x1, 0x2f, 0x21, 0xd, 0x21, 0xd, 0x2f, 0x27, 0x27, 0x23, 0x2f, 0x13, 0x2f, 0x23, 0xd, 0x11, 0x11, 0x9, 0x9, 0x23, 0x1, 0x33, 0x21, 0x1, 0x9, 0x21, 0x5, 0x9, 0x1, 0x21, 0x13, 0x13, 0xd, 0x11, 0x31, 0x5, 0x9, 0x1, 0x1, 0x5, 0x9, 0x13, 0x1, 0x11, 0x27, 0x11, 0x5, 0x31, 0x31, 0x5, 0x21, 0x23, 0xd, 0xd, 0x23, 0x2f, 0x27, 0x33, 0x5, 0x33, 0xd, 0x13, 0x31, 0x23, 0x21, 0x2f, 0x27, 0x31, 0x2f, 0x2f, 0x33, 0x11, 0x27, 0xd, 0xd, 0x23, 0x9, 0x27, 0x33, 0x13, 0x31, 0x31, 0x13, 0xd, 0x13, 0x33, 0x27, 0x27, 0x2f, 0x33, 0x2f, 0x2f, 0x2f, 0x1, 0x5, 0x1, 0x1, 0x11, 0x11, 0x9, 0x23, 0x1, 0x13, 0x1, 0x21, 0x5, 0x9, 0x1, 0xd, 0x11, 0x5]
def r2sG : List Nat := [0x3b, 0x37, 0x7, 0x35, 0x15, 0x29, 0x1b, 0x17, 0x39, 0xb, 0x19, 0x37, 0x2d, 0x19, 0x15, 0x25, 0x2b, 0x3, 0x3f, 0x25, 0xf, 0x29, 0x1d, 0x2b, 0x7, 0x25, 0x3, 0x2d, 0x3, 0xf, 0x37, 0x3d, 0x1b, 0x17, 0x2d, 0x1b, 0x3b, 0x25, 0x3f, 0x35, 0x29, 0xf, 0x39, 0x35, 0x1d, 0xb, 0x2b, 0x3b, 0x37, 0x1f, 0x1d, 0x3d, 0x17, 0x2b, 0x19, 0x7, 0x2d, 0x39, 0x1f, 0x15, 0x39, 0x3f, 0x35, 0xf, 0x3b, 0x37, 0x1d, 0x2d, 0x25, 0x19, 0x7, 0x29, 0x3d, 0x2b, 0x1b, 0x3, 0x17, 0x15, 0xb, 0x15, 0xb, 0x3, 0x1f, 0x35, 0x19, 0x37, 0x3b, 0x39, 0x3, 0x17, 0x25, 0x29, 0x7, 0x3, 0x2d, 0x2b, 0x7, 0x29, 0x25, 0x19, 0xb, 0x15, 0x35, 0xf, 0x3, 0x7, 0x3, 0x25, 0x29, 0xb, 0x17, 0x3d, 0x2d, 0x1b, 0x3b, 0x37, 0x3b, 0x3f, 0xf, 0x3f, 0x1d, 0x3d, 0x1f, 0x3d, 0x2b, 0x3f, 0x3d, 0x37]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x131313030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_408 &&& dom_408
def NN : Nat → Nat
  | 4 => 10
  | 5 => 109
  | 6 => 249
  | 7 => 119
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa1c0648dffa65ecc5b9c404c11feeb8ac2e4de989449fd087b22db670fa1f12578b911b2fd26222
  | 5, 0 => 0xa7193c65a62045929e3c40d89d1e2bc599e2d36a980d103795c422b99341fa658ee88cf78c40f7bd8bf03cdf87377a31839e23f880ab94197ea8f4897bc145f475a1eef372313af7718c6dc569c3751168db18b265d8b5e56512854464cd672f60b144f55c7c2cbb5859052152a323e84e7b211a4dc47f184b41f1144ac255fd49ca4a394728ffc445ec5a6344f47fcf44b92eab439287713e9ad2893c51e50b37dc1850337834762fb2ef71285842fb27f4ebde278cd31024bbbbd8243c20c11e32f96f18600f241755c5b91639c110150e115412fc584b1203f3dd110e21740ffcf5c60edf8df50c4962e90a862087069b8931010a2ae100641d5d00198535
  | 5, 1 => 0xf2f2ef02f2638e9df19549f7f150184fedb6c216ecf6aae1eb187c24eb1345fbe976c08ae85958b9e5711c0ce01553f5df172f32de3969eddb5f26d6dabdc1c4d9934ff9d482346bd23946edd107d108cee6054dceb51e77cd9f71a1ccd0c4fbcac9e313ca8c97dfc72d1daec537c032c52a7e1ec4d5f915c3a46101c2e12ea3c083763cbfc4dd87bf7bf531bd6d60eebd3307b3bb725aaeb890f9f6b436051cb2a71cd0b17977a6ab940ed9a7c2edada73aa16b
  | 6, 0 => 0x4f54c75b4df4e3ad4ca564984b54a4b04afb59ed48ff340547ef91d746fb374246aee0d945597773454f91e345197dd0449cee8143e1f22443e0d4be4325e1e54255736b420407f641483f4f40d3440540774e663ed496b33c74edab39b249a53786ebc5324517e232220a342c4200152b96049b2ac4668f2aaf6cff2a789cca27a06e11261f2f5c24ce6f742397c48821b40cf01cdd05d51beddcf01bb2940a1ac20a131a4d0ec9189a3e2c16a1787c1675a329159cf6e8159c156c1597fb46144249d3129a2ed70ef0090c0d008d7d0bfcbaa00bbf7b1b0984b41d07472c2c061475da052bc22e04f2f45104d31b1b033a3362027daa7001c190ad019b3942
  | 6, 1 => 0x8a637bb98a4d4de188d6fd008811f532880b9e7487e3d06787c9c8e4864bf5d583705b768315688682f3036f8171c4ba816a646680ba169a801859747fa8f1d87fa07e897e08755a7d10f6f87c60a92c7bbeec06791f22ab7692aab77533aee97425e73d72c389aa71818f29707d48c16ec67a086eb304926e6a1c3c6decc4356c46937a6bd5c71f6b2bfbd36a6081b96a142fef68dba8a766127a0f63a3066e6306a7ed62fb22e7626f6685614393a861028b4c61015e8160523d805f1208605ea3faa85e15f9175cf72cbe5c7b4fef5bb520135ae42f2a5a33e15e5922bc9c589dbf50575bb2a556cf87e5551b9c5c550e6c9d52d5a4135224c1aa518e9cb1
  | 6, 2 => 0xc6b97b0ac641668ec622081ec5d17517c527e81bc4d13910c2e232c1c1c89ab0beeb1cd1bd6ec87bbb3789f4b80318beb5e17f13b5b1ee75b5275dc1b4df023eb48dde19b44e324db3a9ab50b3a61f0cb33ade22b26322e5b242da40aff851ecaf5d323caf524468ac904387ab93f870ab03c4cea7f7f9f6a7da0692a7894bb4a782e816a49b1a84a3ab0407a2fcd984a23f0abca1f3d3d0a0c33eb9a0211e879fa557e79ddd3c3a9c037d639bb9e4259b398d5e9a8be1ff9a4098c799572da899133f4a9864e79597fa82909757fadb968a3ef3945f431792f8927692ccc8b6917ce38290f341d68f9204668f22e1238e735b488bdceda98b1e78168a9f18ad
  | 6, 3 => 0xfcb2a623fc578905fab03e07f7d80f4ef656d099f609c551f5965ebdf529754af3a755b6f365820ff2158205f19c81f5f1718879f0cb910cf028f988f01b4340ed88f994ed532f62ec3f0664eb77b696eb576e4ce9eb1285e992b34de959e57ce55d20ade53c293de53945dfe4a76101e2d1d014e1bb16f3e10d6b94df94c8dfdf3d6fd6dea1167cde4ce5dfdc9642bbdb5dec5cdb32835bdaf84227daf785eeda2c5448d97fbac8d7d63ec9d70b6983d67afa1bd6138dfbd5f1c005d5a46ab8d55169b8d4bbf895d22305c2d1ba208dcf8e4c9ccd21207acc6c91f2c9a2c44cc74e362f
  | 7, 0 => 0x9b4200ad9abd0361997af6b698d9399098aa05cd97f9b801942a50488dcaebca8d1a9dfe8b8469c68a4c1367891a7b53876ed5f486c50aa885f9908e84dfe7108474b77c84234c0783aa1fa0829692777e9431bc7d4abb227c9a6d566ef40040683e736d66edb385641584cc6294461760f286485f79e3935d919bf05ce14e245c6c52da4f0f45924dde26b74d85b6df4af1a46e387614aa34334d0132ead51d327edc0c323a87512fdb58a82fa83da52f72737328f53e3f275889f0211c77bc206c29f01f80ed961ed342371d5a9f8213d9649e136a415b0f6df4c60f40648b0bc2085d0aa3471e0922086907d8153906f07d21050176d203e7dec100a80964
  | 7, 1 => 0xfe42ee66f5c8ef61f5c5631df59d07e4f518c99df21408f0edc2bdbeed2308dfe548beb9e110313fe0c2b027dffc804bdee2e83ade7b4196dba312ddda842ba6d9773eecd907d750d71d044bd39c2793d0c3f8dad0929f59cf42ba25cdfc31bacaf64111c8e44eb9c829525cc69cd3a3c58f9f87c534ac97c39108cbc31bf6ebc043c832bf303b09be7fed3dbdde3017bbce4bfdbbbdb9a0bb3e66bcb752f2fab523dbd4b089604dae91a14bae65d78bac8c50abab8da8d2aa0c6a1da37cdf3ca362d7b9a08aa900a0353d289f2d501a9f096a4b9d03733b9c53256f
  | 8, 0 => 0xec2bae2ee128ae5cdac949deda18fc12a4b38a284b414c7a42c74d75209a85a71dc256ee1c4118391161fe3608bc17b400e1cd8e
  | 9, 0 => 0x5e605c4a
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
  | 4, 0 => 0xad427c849520f854c33e4224ad527c84c3364194c33e4314a12e42b4908c4054a32a4054c33e4134
  | 5, 0 => 0x95215a00ab6ab4a90896b4a84649aca90882825ad299ab12b2a13432156e4a90c55acf95009855ad2a43332b5a546324d6b4a90880aca8cd0c855ad4254832b5a54872ad404a908c2a569488c895
  | 5, 1 => 0xad295a012b4a548621565405e4c2aca9321a285ad2a42032b8ab4a90896548324c2ae19520c935ad4e64026b00c9310156ed6952102d69f2a431599015930ab2a436321566ca90ac2ac862ac4055
  | 5, 2 => 0xad4e64068b76b4844216540464c2aca82ac9855ab2a4190ab29a1912156b4e90d0cad69f2a422590ad1080ab2e548564d6b4a908812d680ac9875ad3201926b5a54864656b4d9520cad690c4c885
  | 5, 3 => 0xa92a42b0ab5a54870656b4a80589aca62ac48559501a160ab2a431321570ca90c4cad69500f9359501a1f0ab5a6406865654168642ad69088c885a52a4220ab5a74868ad65ca90d0cad695215905
  | 5, 4 => 0xad295a112b5a53132256b40686432d694aca095ad2a42132b7654844156b4a80acf2e1bb2a4225ad2a41928b2a1ab26156b4a6ec55aca80d159b5bb2a02e26b5a740324d651926342ace80d0c855
  | 5, 5 => 0x94649910ab2a42b4615654368642aca5688485595211190ab8654844656b4a80d0fad69f2a4135ad2a4c844b5aa4a9065654876642ac8564c40559f2a4340ab5a740564d654856902acb9500c935
  | 5, 6 => 0x5694ad2a25972a42b44b76b5095216b48324c42d29520985590d0c880ab6ab4e80d16ed694884aca90cd585595195930ab5a5487265684a90ac2ad6950cc935
  | 6, 0 => 0xad2a0343865aed69519a2b6015a54876656b4a86fd5a26ad2a4345675ab4a80d15196ad2a4345699ab4a80d1102695015942615acd69501a196015a74068ad6b4a90d189969501a190a0da54868b558569501a190a09805dad2a4225
  | 6, 1 => 0xad2a3345665804a8cd1585595018ab2615a540564c2806ad2a02b26098056950da195ad2a4343261805694ad10959521a2b4415a5407cd15856ad2a0366865805695211195ad2a43d68adabd695015936ad2a03456a5ad569501a156
  | 6, 2 => 0xbb2a4345615a54068ac7056ad2a4344465ab4a80f9a1969501fb44415ab4a90ac98569521a2b4e15ab4a68ad10c6ad2a4345661af4a80d18996ad2a43d62adaed69521a226015a54866ad6b4a806498e6ad2a0345641805695195935
  | 6, 3 => 0xad2a42b504daed69521a276015a54668656b4a80c4c9369521a2b5015a5405aac9856ad2a030563da54068c4c856bb5a548564dab4a80d0c836950182b2615ac5695015926ad2a4345aadadd69521a2b6ad2a0343209804a90d95855
  | 6, 4 => 0x9521a2b0a11a5406864c056ad2a03d564daed69521a286ad2a42b324da5407eac9856012a42b26156540564c90569501eb45615a54868acc856bb5a540604d80569509a195ad2a0386865aeca90d15a869501b34560dab4a9321a2b6
  | 6, 5 => 0xbd2a02b2615ab4a80c0c9369501a2d3215ab4a80d0c946015a640564d6ed69521a196ad29a2b1215ab4a80d159a6ad2a02f564dab4a90d13996ad2a019304da54056889856ad2a03f5681ab4a90d0c856015a54856816b4a91115a26
  | 6, 6 => 0xb55a5486865ab4a80acc1369501fb43215804a90d0c8559501db43215a54368ad1056ad29a2b5025ac4a80ac98569501a2b4815aed695011136ad2a4345065a54068b15856ad2a03c564dab4a80d10996bb2a0344415aed694d15896
  | 6, 7 => 0xb75a540564da54068ad1856bb2a02b2615ab4a90d0c976015a5405e4d6b4a80d0c806ad2a022324da5406ad158569501a223215a54068c15856ad29a2b3225804a68ac4855ad2a03f324d80569520c935ad2a03b324dab4a80649926
  | 6, 8 => 0x9521a2b0a09a54068cd5856ad2a44568ada54076d15856b72a03456a1ab4a80e5a196ad2a3346265af569500c93695015a82615ab4a80f1a196ad2a4343255ab4a90d15816bd2a0343215a540564c7856ad2a02d564daed6950da226
  | 6, 9 => 0xad2a0192615ab4a8cf5a2b6ad2a434565daed695014136b75a54368adad569501a186ad2a4345611aed695218ab6ad2a1b44465a54056649856b75a5485689ac569500c936b55a54868ada54868ac2836ad2a431569daeca80ad4136
  | 6, 10 => 0xad2a03e5689a5406cac98569501a283215804a90c55855ad29a315629ab4a806498f6bf5a5406865ab4a80e5a2b6bb5a540324d804a80d11855b75a5406865ab4a90d159c6bb2a0343215805694d0c895015a64068ad404a82d15855
  | 6, 11 => 0xad2a02e564daf56950da2b6b55a540324d80569501a2f59501a220a09a54888d15856012a01926156d4a80d0c856ad2a0346665ab4a80d0c926ad2a0344405ab4a80a0c936ad2a020324da54068642816ad2a4315665ab4a86fda2b6
  | 6, 12 => 0xb15a5406865ab4a80ad4936015a548565165406cd0c856ad2a0192a4daed695219ab6ad2a02b2605a54888d15a86ad2a42b4415a5406870c8569501a192a15ab4a80eda1569501a2b4015ab4a80d15a369501a2b1e15ad569501a226
  | 6, 13 => 0xad2a42b5089a54068ad5056ad2a33f68adaed6950da2b6b55a540564da540564c283695015930a09805694c55895bb5a5406881a54868c55856bb5a5485689805695215a15ad2a4345609ae569521a2b6ad2a1b45615805695218995
  | 6, 14 => 0xbb5a54768adab4a80ace136ad2a42b446580569501a2359501fab4415ab4a80d0c8f6012a42b44156540686498569501a2b2a15af5695018996ad2a1b456a1ab4a9111a196ad2a43b5665ab4a80ad5136015a7406865654068b55826
  | 6, 15 => 0x2b4a80d19196ad2a03a68658056950d5935ad2a1b45665804a86d15855bd5a54668adaeca80d159c6ad2a434562dab4a80d10196
  | 7, 0 => 0x15a54868c55b00b55a54068ad804a80d158506c0254068ac2826015a5406864ab00ad2a0345605ab4a80f9a2b50e02b4a80d15a06015a54068ac7b569501a2b324dc04a80d15930ac02f5695018ab6015a54888d15b00015a540324d405aad2a03432c0004a80d0c855
  | 7, 1 => 0x15a5407cd15b5dad2a03462adc05e9501a3156c030569501a2b6b75a54068ad1380015a54368ad40569501b3456c02b4a80fd5a26bd5a54068c55b80015a548568940569501a2b38c02b4a80d0c936015a54068acab569501fbc68adc0569501a2b54d5a5407ed18ab7
  | 7, 2 => 0x176b4a90d15b00ad2a0345639ab4a80d15a20ae02b4a80fda226015a54868ad3b569501fb45615c0569521a2b0ad7ab4a80d15a270002b4a8cd15a80ad2a031564dab4a80d18ab32e0254068c55856015a54068ac1b00ad2a0345609ab4a80fda2b44e02b4a90d15a26
  | 7, 3 => 0x15a540564c9300ad2a03d68ad80569521a2b32d5a54076d15997012a03f68ac2b00012a43456156b4a80d15a844f5a5407ed15a87015a54868ad435dad2a0345689c0569501a2b42c02b4a80d18996015a54060ac9b009501a2d561580569501a2b28d76b4a80d19ab7
  | 7, 4 => 0x162b4a80ac9b5ead2a03456a9c05dad2a03444c02b4a8cd18ab6017ab4a80ac9b00ad2a03c68adaf569501a2b32e02f4a80d15856015a54068ac0300ad2a02b444dab4a80d15a232e02b4a80d0c986bd5a54068ad43809501a2b441580569501fab26c0005695215935
  | 7, 5 => 0x15a540564c7b00bb5a540564d80569501a2d56c02dd69501a2b6017654068ac2b00ad2a034446580569501a3056c0005694d15895015a540564c2b569501a2b3215c0569501fb432c000569521a195015a54076d0cb00ad2a0345661aed69501a2b50e02b4a86d15a26
  | 7, 6 => 0x176b4a80d0cb00ad2a0343215ab4a80f5a3156e02ed69501a286015a54056649b5aad2a0345665c00095015930aa0254068acc856015a54068cd5b00ad2a03b68ad80569501a2b24c02eca80d15a86015a54056a09b569501a2b5065c05ead2a03432c0254068ad4056
  | 7, 7 => 0x569501a2b504dc0569501a2832c0005695218ab5bb5a54068ac9b80b15a54068ad804a80d9a2b0ad5a54068ac9857
  | 8, 0 => 0x2f569501a2b6ad2a0345689ab4a80fda2b6015a54868ad6b4a80d18ab6ad2a034564d80569501a195015a540564d6b4a80d15996012a03456156b4a80d15a86bb5a54068adab4a80d15856
  | 9, 0 => 0x569501a2b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080808080808020202020202020200aa00aa00aa00aa002a002a002a002a000a000aaaaaaaaa000a000a00aa00aa000a000a000a000a0000aaaa0000aaaa0000a0a00000aaaa000088880000aaaa00000000aaaaaaaa00000000aaa0aaa000000000a0a0a0a000000000888888880000000022222222000000000a0a0a0a
  | 1 => 0x2a2a2a2a222222222828282828282828222a222a222a222a22222222aaaaaaaa2222222288888888222222222a2a2a2a222222222222222222222222000000002220222022202220202020202222222220202020202020200a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a000000000a000a000a000a000808080888888888
  | 2 => 0x8a8a8a8a888888888a8a8a8a0000000088888888aaaaaaaa88888888a8a8a8a8888888888888888888888888808080808888888808080808888888880000000088808880888088808880888000000000808a808a808a808a80808080a0a0a0a08080808088888888808080808080808080808080000000002a2a2a2a2a2a2a2a
  | 3 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888a8a8a8a800000000a2a2a2a2a2a2a2a2a2a2a2a2a0a0a0a0a2a2a2a222222222a2a2a2a200000000a0aaa0aa000a000aa0a0a0a0aaaaaaaaa0a0a0a0a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a080808080a0a0a0a020202020a0a0a0a0000000008a8a8a8a8a8a8a8a
  | 4 => 0xaaaa2222aaaa2222aaaa2222aaaa0000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaa8aaa888888888aaa0aaa0aaa0aaa0aaa0aaa0aa80aa80aaa0aaa0aa00aa00aaa0aaa088808880aaa0aaa000000000aa80aa80aa80aa80aa20aa20aa20aa20aa00aa00aaa0aaa0aa00aa00aa00aa00
  | 5 => 0xaaaaaaaaa2a2a2a2aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88808880aaaaaaaa80808080aaaaaaaa22222222aaaaaaaa20202020aaaaaaaa0a0a0a0aaaaaaaaa08080808aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa8a8aaaaa8888aaaa8888aaaa8888aaaa8080aaaa8888aaaa8080aaaa8080
  | 6 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaa8a8a8a8
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa004699081549004018050540100c35b5f40062112800b5aec77af002a6728d7efc5efd39bde9ffdddedf3572be9dfd7efc46f9193dc9fddddedf3542be1dfffffc47fbd93fcffdfffffffd47bf7ffd7efc46f9193dc9fddddedf3542be1df53ef446f9193d49b5ccde5f3542b61cbbf73fb907e6f2bfcabf27fbcefff9e34bd53fb906e6c2b64abf23b2cabd69e34bd73fb907e6d2bf4abf23b3cefd79e34fddfc0392d006864dff7bb2f9052f6f4ac1080102c00286483321a0c80509634a40080100c0028648112080080509014008000290000400004018000100000c0fd5fc0102d002864dbf63b2f8052f63459df4029210040005ee5b32f100266e0
  | 1 => 0xff7fc456bd93bcffdbfe7fffc47bf73fa4a084799c817cf485138850d45190d7ffffc47fbd93fcffdfffffffd47bf7ffffdfc03f2d12e86fdfffffaf907af7fc0280002f0012c00b0409c480102801c8ffdfc03f2d12e86fdfffffaf907af7fcff5fc0162d12a86fdbfe7faf807af73c020000060012800b0008448000280108ac1080102c00286483321a0c80509634fd5fc0102d002864dbf63b2f8052f634a40080100c0028648112080080509014ffffc47fbd93fcffdfffffffd47bf7ff5bff446fb193d49b5eedf7ff542b67eb022004469093949b000844d04429010b08100000200000000220120c0000062000a004699081549004018050540100c3
  | 2 => 0x2a03fefd2ffd79b2409c4d07fad09cb02203fc6d2ff979b200844d06fad090bfdfffff9ffed7ff4fff7bb7fffd7fef7a4a0bff9deed7ff4a5138850ffd598d700a03fe9d2ed5790240180507f8508c300203fc0d2ed1790200000506f85080300a03fe9d2ed5790240180507f8508c300203fc0d2ed1790200000506f85080300003b80426c0300200000002b84080000003b80426c0300200000002b84080053ef7fefd3ffd79b7ccde5f37faf69cba400bb904e6c2b64a1120800abd4981400803ba9426c4300240180003b8408c000003b80426c0300200000002b84080000003b80426c0300200000002b840800ffffc47fbd93fcffdfffffffd47bf7ff
  | 3 => 0xa4a0bff9deed7ff4a5138850ffd598d7a420bfd0deed3ff4a1120850efd5981700a03fe9d2ed5790240180507f8508c300203fc0d2ed1790200000506f850803ff5ffb966f7eab6ffbfe7fafabfeff3ca600bb964e7eab6fa11a4c80abfc991cff5ffb966f7eab6ffbfe7fafabfeff3c02003b86427e830b200844802bac090853ef7fefd3ffd79b7ccde5f37faf69cbfddffbb96f6c6b64fff7bb2fbbd6fef4a480bbb94e6c6b64a5138800bbd498d4a400bb904e6c2b64a1120800abd4981400003b80426c0300200000002b840800a400bb904e6c2b64a1120800abd4981400003b80426c0300200000002b8408005bff7feff3ffd79b7eedf7ff7faf6feb
  | 4 => 0xffdfc47fad92fc6fdfffffef907af7ff428c046f8192d40b540dc4c3102861cb5bff446fb193d49b5eedf7ff542b67eb42ac046f9193d49b540dc4d3542961cbfddfc47fad90fc67dfffbb6f9052f7ff408c046f8190d403540d8043100061cb00a03fe9d2ed5790240180507f8508c3ac10bb906e6c2b64a3321a0cabd49e3428103b906e6c23602222120cabd41e2028103b906e6c23602222120cabd41e2000003b80426c0300200000002b84080000003b80426c0300200000002b84080028103b906e6c23602222120cabd41e20ac10ba102c64296483321a0ca8d49634ac10ba102c64296483321a0ca8d4963428103a102c6421600222120ca8d41620
  | 5 => 0xff7fffd6ffffbffffbfe7fffefffff3fa620bfd6deffbfffa11a4cd0effd991f02a03fefd2ffd79b2409c4d07fad09cb02203fc6d2ff979b200844d06fad090b02203fc6d2ff979b200844d06fad090bff7fffd6ffffbffffbfe7fffefffff3fa620bfd6deffbfffa11a4cd0effd991f5bff7feff3ffd79b7eedf7ff7faf6feb02a03fefd2ffd79b2409c4d07fad09cb02203fc6d2ff979b200844d06fad090be48cbfffcffcff67f51f8843bbd4f9df408c3fefc3fcd703740d80433b8469cb42ac3fefd3ffd79b740dc4d37fad69cb40ac3fefd3fdd793740d80537f8569cb408c3fefc3fcd703740d80433b8469cb408c3fefc3fcd703740d80433b8469cb
  | 6 => 0x42ac3fefd3ffd79b740dc4d37fad69cb42ac3fefd3ffd79b740dc4d37fad69cba6a0bfffdeffffffa51bccd0fffd99df
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x10162510a1434e010020e019148302410000100a089000a0124005000020252080084f65372ab852489108a2570ac89e00000d64250aa810480008a0160ac018054267b93317fc648cd6320b355266d4000047213302b84008900002150240940000050021020800000000001402000010413f97fd034ad881a063243fbb922400412f9575034858818022243f1a920410402791b1034a4080a0620035930204054267b93317fc648cd6320b355266d4054262b91215f4648cd6320b215066d4054042a11204b0448c961202215040940442679133075c408492220b351202c4010000280010a02408441000004064100002251821134c200040200914022640
  | 1 => 0x5b15986eccd8a3bd5b6cddb48ae9f5395b17ad74e54bef1d492cf8bd9ecbd2594b019d6e6d9aa9bc5b4c1da49e6af5384f43ffff7f9ffdfcdfde3fafbf7af7fc4e43ffd77f8f5dd8d79a2fafbf3a93ec4b03bd7e6d9bedbc5b4c3dad9e6af7784b01986e4c98a1bc5b4c1da48a68f5384a0198464c88019853080da48a2891284b01986e4c98a1bc5b4c1da48a68f5384b01886c4418a13c494c18a48a48f4184b0188644408a11c490c18a48a48d018155677bbbbd7fee59ef6f71b35f367f51016351aa9d34ea11260e51914a327611014100288c002811220c51000a101211016301a88d146a11260e51900a1276114566791b3475e4184b2e21b359302c5
  | 2 => 0xb4fe7793bbe75ec3b6b3e75b75b70be7b0bc100288e002833221c55040a50923b5fe67b9b377fe67acf7f25b75d76ed7b5fe67b1b367fe47acb7f25b75d74ad7b4fe6791b3675e43a4b3e25b75970ac7b4fc428192641243a4b3c25261950887b0be2510a1634e032021e05954870a43b0bc0000806002032021c05040850803b4fe629192655643a4b3e25b61950ac7b0bc0000806002032021c05040850803a4e8478133261842a493024275160886a5e842a11224b046ac97124261544896a4ea679133275c42a493224b75160ac6a4e8428112241042a493024261140886a0a800000020000220010040400408025b17bd7eeddbefbd5b6cfdbd9eebf779
  | 3 => 0xffffeff5f76fff5fedbffaffffdfdadffffdcae5d66cb35fedbfdaf6ebddd89ffeffefd5f76f5f5be5bbeaffff9f9acffabd8844c468031b6129c8f4ca8d980befe9daef5ebcb1feffdf1fe6eb7cfdbeefe9dae75eacb1deff9f1fe6eb7cd9beeba9986e4cb8a1be7b4d1de4ca6cfd3aeaa998464ca8019a73090de4ca2c992aeaa98d44652a091a610908e4de0e980aefebeffd773ffd7eeddf3aefff5efedeefebeff5772ffd5eed9f3aefff5edadeefe9cae5562cb15eed9f1ae6eb5cd89eeee9cac5562c115ae59b0ae6eb1c988eeba988644428a11e690d18e4ca4cd81aeaa988444428011a610908e4ca0c980ab4fe779bbbf75ee3b6f3e75b75b72fe7
  | 4 => 0xefbfd86e4efcb5bf7f5f9dffca6cfdfbefbfd86e4efcb5bf7f5f9dffca6cfdfbffbef57aabffffa77e7ffddbd4e76ffbffbed06a8afcb7a77e7fdddbc0e56dfbeffee7f933fffd67fedfbedbf5566fdfefbec06802fcb5277e5f9cdbc0446ddbfeffffd7ffef5fdbf7bbefffffbf9beffffffaffdefdf7ffffffffffebfdfffffffffadfdefd57fff7ffffffebfdbfefffffb8deccfd47bff76ffffdeafdbf6bfefffad7deed57dbf7bbefffebbd9beffabd9846cce8039b7329cdf4caad992bfffff29bdaf557efb7fff75fe9f53fe77ff7b8feccdde7bdff6efffdaafdf7797ff7f2bbdad5f7edbffef75fa9f577f57ff7b09ac8d547adb76ef75da8f53761
  | 5 => 0xfffddaefdefcb3ffffffdff6ebfdfdbffffddae7deecb3dfffbfdff6ebfdd9bffeffffd7ffef5fdbf7bbefffffbf9beffefffad7deed57dbf7bbefffebbd9beffefddac7deec13dbf7bbcff6ebbd99affbbd986eccf8a3bf7b6dddf4caedfd3bfbbd9866cce8a39f7b2dddf4caedd93bfabfbd5eedfb4fbb7369edfddeafbf6bfabfbd56edeb4f9b7329edfddeaf9b6bfabd9846cce8039b7329cdf4caad992befffcaed56fcb57fffdf9effeb5cfddfefbfc86c46fcb53f7f5f9cffca4cfddbfffef7fbbbffffe7feffffdbf5f76ffffffee7f9b3ffff67fefffedbf5d76fdfeffee7f933fffd67fedfbedbf5566fdfeffec2e912fcb567fedf9edbe1546ddf
  | 6 => 0xffffffffffffffffffffffffffffffffffbfd86ecefcb7bf7f7fddffcaedfdfbfffffff7ffefffdfffbfffffffffdbff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000001040c000000420c000000210500000010820000000840c00000042040000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708180000038408000001a20c000000d10300000060830000003040c00000122040000006106000000308280000018410000000c206000000510600000028820000001440c000000820c0000004105
  | 2 => 0x468808000014441000000a0208000004d106000002688180000130418000009820a000004c10300000248838000012441800000922080000012104000000888200000040410000001c20c000000e105
  | 3 => 0xc01101800050108180002808406000084d206000042690180002130818000109840600008492060000424902000020308180001018406000080520600004029018000201081800010084080000804203
  | 4 => 0xc269030000613480c000309840c000184c2030000c2490300006124810000301a40c000180d2030000c061030000603080c000300a40c00018052030000c021030000601080c000300440c0001802204
  | 5 => 0x1c031030000e01880c000700a40c00038052030001c021030000e01080c000700440c00038022030001a249030000d030818000681840600034042060001a021018000d00881800068044060003049206
  | 6 => 0x202690180010124818000801c40c000400e20300020031030001001880c0008004408000384d2060001c269018000e130818000709840600038492060001c069030000e03480c000701840c000380c203
  | 7 => 0x240310200012014818000900a4060004804206000240210180012008810000889a40c000444d20300022261030001113080c000881c40c000440e20300022031030001101880c0008808408000404d206
  | 8 => 0x2a2810200015048810000a80c4080005051204000280910200014018810000909a40c000484d20300024261030001213080c000909240c000484920400024069030001203480c000901840c000480c203
  | 9 => 0xa0069030005003480c002800440c00140022030009a261030004d13080c002609240c0012404206000920210200016144810000b0a040800058492040002c0890200016040810000b00a4080005804204
  | 10 => 0xaa0910200055040810002a8144080015402204000a80910200054044810002a004408001440e206000a2071018005103081800288184060014402206000a20110180050124810002801c40c001400e203
  | 11 => 0x1a201103000d100880c006809240c0034006206001a003101800d0014818006800a4060034004206001a002101800d0008818006800440600254502040012a0210200094018810004889840c0024404206
  | 12 => 0xb00824983054d0018c182a6800c606141440e3060a0a20718180115018810008a8084080045402204002280310200114014810008a0084080045002204001a203103000d101880c006880840c0034404203
  | 13 => 0x2c8140118216402124c10b00889260855038493062a804249831500d124c1834280926081a010493040ca280318206055048c10300309260816130493060b0922618305849038c182c2480860c1612402306
  | 14 => 0x4c8a80918226454008c11300302460898018023044a9a003181a54d0008c0d2a2801c60c95140023064a898071832544c018c192a2600460c950100e3064a8080318325404008c18b2090926085902812304
  | 15 => 0xac814281825640a010c12300a89260918018493048c0082498236514018c11b28a004608d401049306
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 99 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 99 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 99 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 99 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 99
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
  | 4 => 10
  | 5 => 263
  | 6 => 1246
  | 7 => 388
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9dc2a16dd52d0b2c6b3c7e84eb616264283616e248ceec02219a9fd02ac68ba01f34c7800641d5d
  | 5, 0 => 0x3785d42f366776cc32b8e01a323a87512f21d9a12ee981f82e9567202d70b7d02c9dee9e2c2844ab2b96049b2b0ae4302ac86c332a8917e12a19b04528677ab927b20aa32641965026134fb925abfe602572c73f2392a65a2058adfe1fe8461d1f29c70c1d7e6ae71c2be7ed1bff40901bea0bf11b6230c21b3a14b31ab49d4119d6826a197d12db1920165d18c0d5ec188dfbab181f4d6917c915d416a1787c164af47114f4a5721401249a125e449411c1bc4810b36acd104a05440ef0090c0ea72d620e80a1700d88f1d30baca4bf09bdc3d3098c7f1b083d33090757044306ea829406dc73810679b826050176d204f2f451019b3942012bd56700a80964
  | 5, 1 => 0x7f7fd4ca7e563fec7aeda3da792420f076129fdd74cab38272c0508e70b4ab316f8ac4e46ee0cd146ebd32af6e589ca76df200566dec34406d2a28416d122f346cec59606b463fbc6b08f4886a8e4a3b6a3223536a142fef69ac1721695d8ded690270cf683e736d674eb34866ecd24e65bac2816577e146644f79df638fc8676371d50362078a2e60f3151860862d1960523d805e605c4a5d1bf7bf5cd3e1525bf5c67b52b57598514ea16f4fd3718b4ef4eadb4df4f2924d6961fa4d5dfd164bf3ee114b6a388548fbb7924898fc3747a16b38456e2d4243abee1743a36ce54325e1e54283616e418a14df413ad27d3cbf89fa3bf1bcd33b0c2c6c387614aa
  | 5, 2 => 0xbe7fed3dbdfb7d82bd3b664dbd18315fb9c140c3b9a21014b7056c6fb6480c78b5ee6a69b3bbe39ab3abb1d6b3a61f0cb19a8fc5b0e17383af524468af3574c2ad0956eaabbf1659aabe9e4daab23003a9d19711a7da0692a78f7898a71d0f99a58bb82ba4f1b3eda362d5a0a3478b0fa21c8d67a002123b9c53256f9c2c06509b50e8be9b0e9e7f9ad53e479ad1534b993ea84b97f9b801979478f596f5bacd96b5311194ec25729472697c9432ff54939c24ef92a337f49068fa8b8f7d41278efe6dcf8e8355598e331ebf8d73078a8cbac17e8c4895bf89d9b151880b9e74856b671b85533efc854525f683ba101783b23106816943887fe888b47f860ac1
  | 5, 3 => 0xf90a63ddf8ebdf87f8a1a029f89f1bf6f86815c5f623e8a9f5c5631df4094412f3d51e38f207c66ff1718879f142e098f01b4340eecdae7eee626e08ec85e8cce9d3af3de9a88fc5e959e57ce869d3d0e84d7916e7fa6c34e72dd30ce6f79e7fe6106b3be0801012de7b4196de7a3d78dc02177bdb5dec5cda2c5448da033f31d942ecb1d874d446d75dcecad74a627bd70b6983d6a8c29dd6524365d6370e14d453a642d353e0e8d2dcb010d2d9692cd2b08d2fd2842ea1d256607ad2454b95d0e83f35ce3aa068ce0f80f0cd7bf1b0ca87d77dc8a2c2a3c5d9c173c5d17517c5b19e11c50d358dc39108cbc2d3b040c2a3bf9ac08ac2c2c07583fdbf18e553
  | 5, 4 => 0xffbb6114fd2ae246fca70939fc903e60fc3f1944fbe084d4f9d278c2
  | 6, 0 => 0xd5c29bc0d0ed6030d07cf870ced8f400ce927240ce699760cabdbf00c98f2fd0c60ba150c3944dc0c0a1eca0bd802620bc2085d0b7671b90b6a53c60b6672ce0b5305160ad10fa00abfe4b10ab1b5160a7d7c190a6d44c60a43703b0a1d22d70a10f86b09e436a9098da84d0940078209220869091d855008bc17b408b8ca7b08ae6219089421d2088fb9b60876f733080ef650072477a60717b10f0677a2320652fb9a0604b32f05ea02cd0552e457052f57c505140e32047f51ad0461a88203e7dec103b787fb03b3fd2303a3de30035496cb032775bc031af4d202f054c102be43a102b3197a0285782e023b5a6e01bb565601b2305600e1cd8e00af8710
  | 6, 1 => 0x1915df4d1914527a191407ed18cf728118c72c1118791c951869bf3c184bb4f81804214b17f7983417f097da17cb900917c95d6e17c93fbd17c560dd17a62cbf177993a91751c64816faa075169cc98f16429ce6161d34e915eb6e12157a80e61520785714bc139414a372b21488f8911462a59514532e5f1422a3141412e0f113f8d96e13df474913d9649e13bb8e3a136a415b1344ddcf12fea956129a1b75128f602912209ca51217127411b62c5c1161fe3610f789ec10cb3edd10c530a810333b19101d4e0e101850140ffc92db0ff968510fc935a60fbfe03c0fa056d80f9f6c000f7454240f40648b0ea53be80e4409420e35f2bb0db357ba0d9974f0
  | 6, 2 => 0x24134ee023d641de23c5c34623a80525235fe439232cafa522b9fe56229ce42c228581f6228181982234980621b11a3a21760d20212e7169211f6202211b8d94210562b920fed66920c4d103209d7eb6209a85a7206c29f0206b6c932058adfe2024f5e2200215d71fa2eadf1f80ed961f5e0c901f357f041f27a3001f1b77811efbd9401ed342371ebe8e0c1ea67c371e2b767c1dcef41f1dc256ee1d5e97611d5a9f821d5637d61d2252601ce027611c8a54b91c4118391c3904ba1c22ad2b1c0e1d0d1c00563f1bc875271b5673141b4015591b11b2041b0d9e4f1af636fd1af1b6ac1aa26bd21a8b9c741a5454b31a47eb601a44ac2a1a2ae01d197c7146
  | 6, 3 => 0x3226301f320ef2fc31eca80a308653f3303f4baa3013dd893005c1342fdb58a82fd606272fc63cbe2fa83da52f8bae542f7273732f242d1d2f1a570e2f15eef22ec4e1652e7431cc2e6dfbd52e3fe4192e286efe2e15d7bf2da159562da0218d2d4466f72d2d6b702d0e7cc82cfdd76e2cb935622c7038092c644db22c4652672c2ce6852bf094a02bd468712b7c98b92b3965ad2a8917e12a19b04529dbcae529cf0190299b7192294478dd2912dc2c28dcba0f28626e192844f073281f30b427ee896627e8f4af27c6973a275889f026d14e2826cd6a85262db38525c8ff4925c509e525c2a4be255ed027255704da2534e9a8252c6b9f24cfb17b24793f95
  | 6, 4 => 0x3e1d0f783da8b6b73d8f4ad53d6bef483d22fecb3cc374a23cb816b73c8ba9353c811c813c2c62613bf1bcd33ba6ad933b8c42c63b82db0c3b4ef7923af3f3df3ae8dad13aba4fd93a7fa9423a2c002d3a289cfb39cb130b3996cfdf397a506e39198e1a38bf54113879363638615b0b38323bc737c70a3937984f653789509737807c063772325c374c6ed13732d55836ffbff436ea204136e5b871367f9d8d36568400364f6ae2363585f5363519293625a13c3605c32235caae4c3575d53f352ff42e352b71243441660734334d0134270a803407ed9d33b1f8a0337fe6be3374ad6c336224a9335e6fb2330b92c232bee1a3328c4b03326671cb323a8751
  | 6, 5 => 0x495bbdaa4909c6a548e23e1648b26c6f483cffcc4833b9eb482ccf5647f9c0db47e0d7c347b30600478b97f54775010346c7d52f465d756446595add462b959e46203bde45e441cc45e3e1d845d34134450869a844d0bbd444b249c4449d0b83445a9e7f443229484405571843fb7cee43f4de1443eb01d743da4c7d438c1552434b19784306a46542d9e4d542c74d75428a4bfa4271ad5b4239dea34214820341f6f86741e8b84341daa52541d2283041c6c25a41915eff418ad45e41514410414d0dc64128a10e40fc749840ed4c5f40ce5b194078f01d4068c050400f3163400c85ed3ff9f65f3fd8bbda3fbb1a783f9194693f4d614d3e92336f3e2e60e8
  | 6, 6 => 0x5702a7ee56d9cf1e569ed7a3567d9fa35654d1d2563ccb6e5625bc995607637055f9d67855dec06e55b6ed3a5594973a55389401552fdeb4551f639d5512c52754c0771853bbf01953acd3d35362cd8b532d658552c90c8352832f16526949555213cd74515c5aaf5158b1dc510ab47250ce57f350b79d9f5092820050634d534f9911684f974b034f512cb54f3a54104f11434b4ed3f8174ec147744ea909204e01d89c4d7bd5584d59b8ab4cf92bc74cdb5ed94cd489b64cbff6c64c9cb3834c863cc44c7826a34c4b3f214c3914924bce6e714b414c7a4b1a2d5b4aff74d14ad80e8c4ad5d3b24a8290cd4a4bf8824a0d40a14a086d1449b4d182499dd905
  | 6, 7 => 0x652ee82364dc917464a096ab6461cbc76449806d64434d4e63f4f5da63c98c9163b5ade9633b2b5262c59add62aa0aa5628ab0a4627c2bb26260e40462055351617f1272615d9b2b60f28648607d8f896014b0ce5f9e65ed5f79e3935f14adad5efaa62a5eb871035e7921c95e605c4a5e263e6e5e1e84a15de4f3b95db90a945db143245d842f1e5ce14e245cd3e1525cbd7e855cac4ad75c9846f25c857bfb5c7398c45c6c52da5c672f715bfc0a7b5bcd0b995bac33145b99b45d5b5c155c5a8e22d95a60d0de5a3325bb5a1fb45b59d5788e59acc5585963d05558bc0da058b78d4f589b41ac5861e0f757eaf3e057cb974857bc3dda57a29d0d5713e983
  | 6, 8 => 0x713e0b1970ef270270d1696570cbcaa870b4ab3170a77b72703cacc9703138ad702ea06a6f63ab086f45e2a86f2dc0d96f2cce536f25f3956f23b3e26f0cff466e9629bf6e8e01696e75738e6e5d5d606e070c5e6dfb363f6dcca8b86cfa1fa46ce7b0446cc615d76c8ab8086c816bf86c725d3a6c70e7046c4f90e06c212ebe6c06586a6bfaefdd6bdbae626ba5c5946b0ea1426ada4b7a6a9fe5036a8361e66a6d0c9a6a296fbc69fda5fc6914dcdc690406f3688a3d3268585d6c68241f1c680c3e7567c138a5679498c06786ec4e67774d63675ed2cd674bafb0671f084b66daffe966a290b266914b41665ef116665b64d26617c9a565b7089965aecb52
  | 6, 9 => 0x7d7890197d6ba9d67cdccda77cb5191f7c9eed537c9a6d567c914cf47c8d98ac7c8c23ed7c8378987c580a127b77c2ff7ade975f7ac8097a7a17bbae79c4a28d79b80a1e79af07ec79950d84797b11967975fe8879123c6878c14beb788db52f788ae86678814d61786e16ee781e8ad07818b9e577e0f0a87790e9ae77867ed677661a6e76d6352d768529f1766e47ea7646465f7603ce3f75c97a53759778877510376074961a3774880dd8747de076746874ab744aacd77408746673fb5c9873a6466b739201a4737f6103737d215073661cf872ec237372eac16b72e0685e72c39bd47290a32c724756c0722e50b17225054571fe224e71aa60d171671bde
  | 6, 10 => 0x8994002b8989c93a896bf782894843d589351afa891f14e98911dd65890d5605889baa55885d9a28884392a587d1abc78793feb2877aa825876ed5f48751904086cd5e7986c50aa8868e0f82860a0e4b85f9908e85f5663c85cb32288596e9a8854525f68525351f8515f81484daa83184b86ff7847c1d2a84742787846f665384234c078400431083ea253783cf72d683c120cd8390b5018344fe378244eab181e42e2781cad71b81916e628144878581276df88110f01b80cc7b08803783fe8022bb997fe28f427fd666407fbccf0a7f9dbe4d7f5fa9c67f28d73c7f23f48c7ee2b8b37ed10dd57ec942887eb3c55c7ea060927dd42c587d8ac0b97d88dd2a
  | 6, 11 => 0x97ee8ba597c6bcd59757d812975688439746098e97453b5096e8933f96c2e2059655b48d961bfa1795fe88fa95fde6e395e5c58a95e40c4095d30e3995958db6956a1b399515f47c950f0d5d94f128aa94ab4b3d949fa5c194955e88942a2a8a9421d400935ce86e9346927792ec9c20927623f591e42f41916d0b979166fb839159982191022ba59052177490382c749016ef4b8fd7a7b18fa1833b8f70a8538f6c24038f6943ec8f33f6048f1630258f037b008eed25098ed27c1c8e5f8e488e0d218a8df0a1378dde97778c2a6dca8b2efdee8b26cbe78b23d3b98b0182278af904538abcc2b78a4c13678a2f38948a27103e89ed4cb689c1608e89b3b41c
  | 6, 12 => 0xa4255831a410f5f5a380d6d2a37cdf3ca31129b8a2f32a51a2d08906a2c60d20a2c34543a2beeb03a271a4aea204bea4a151b5a8a102c1bba0e08d2aa0cc7e90a0b87182a0af06e9a0837102a0715a5da03e3f5aa0353d28a02ad21da00875289ff911949f9dd34c9f866d659f44e9159f02bf689eb78b039ea36c169e6725e49e43662c9e1837409db8f86e9d0b5f2d9cbe55039ca4e9219ca492f49c5a7e989c33ade69bb168499b944ebc9b5af5f19b4200ad9af2512a9abd03619a9acc399a8355289a735dd99a4922109a42035e9a2c7ba79a0db87699bc9a28997af6b6994a96189904b8ab989ce3b4984e27f49846d461984500aa9832b7899830960d
  | 6, 13 => 0xb25622efb210837ab160bdd2b15d318eb0dd98dfb0dd803ab0b0980eb0ae48a6b089604db071f8fbb01b19b0b00b7851aff314cbafebecc9afd6fbfdafa54a25af6147a7af1aee5aaea374e5ae91a14bade86610adc509a5ad4b3fe4ad0a0d48ace38878acab7e0dac8c50abac788d7bac54b57aac190951ab99a75dab7d8e8fab60dd6dab3ea533ab387771ab2d404fab2b133baafa5cc3aabd7a27aa8bec7aaa721500aa705a73aa6f415baa1b75b2aa156783a9e07cb6a9bcb4e7a99b9dc2a973cbd7a90c165fa8e60b38a8c70509a8bad750a8a89306a8511107a7fcb1d7a740709ba6f3fedba6ed2213a571c605a539fa98a4fcea18a4c94eb6a4b38a28
  | 6, 14 => 0xc1849a1fc181bf62c106d66ec0fbb0c1c0afe353c0994543c083cdc9c005d935bffc9b2bbf7fad32bf64e692bf390716bf294647bf02d6f6beba0ee5beb0e3fcbeab94bfbe74286cbe57f9d8be1bb894bde8923cbdde3017bd8ac7f8bc936cb7bc6a417cbc4f6d58bbfdbf37bbce4bfdbba32dbdbb83f576bb775de6bb59f2d8bb463209bb3e66bcbadb6aa8baa96988b972d15cb93d99a2b8929f05b87ce27fb85aaa67b8308b29b752f2fab710f5ebb70d2cc6b6e9f793b6d3d729b69937d9b6452b4eb5abb4e1b589b03cb5735a45b4b665b3b4655091b4237511b3ef0aa8b38f50f6b3865fefb309d1e3b303ce4eb2f9858cb2dceca6b2aef505b29c8cd2
  | 6, 15 => 0xcf020fccce4c22bece1c9607ce17ee17ce0857e5cdfd2147cdfc31bacddbe915cda1197fcd774fd9cd4317cacd2323bfcd188419cd02548fccebde73cc0dd694cbf8f562cbe97cb5cad832fcca2979a5ca283bbec9ff6c1bc9bd0eb7c9a2e4d6c996c67fc93e56a7c92aa67ec8e51f00c8e44eb9c8c66e0bc86b39e6c829525cc7b62db9c7aefcf7c789ac5dc759d6cec74f9fddc7447930c7090d52c6f9ec42c6cf4f5bc66c05abc65688fcc5bd6809c5b8d128c5a36b13c58f9f87c5687a43c5644248c534ac97c52d9601c51766e3c4dd3b37c4bfa18bc49e6c7cc37d77e3c35e3960c35bfc82c31bf6ebc310604cc305022dc2f5542bc2884b92c1e43566
  | 6, 16 => 0xde732e17ddeb5e3add61a985dcf14a54dcce618fdcab2610dc44d746dc03f861dba312dddb35211adb18bc07db099bdedac949dedab23f24daa9aa4dda842ba6da51fb9ada18fc12da0ae70cda0386cbd9faa1a8d9f98489d9773eecd907d750d8d47522d8ae9870d874f89ed8676479d860a2dcd824f2a2d783b53ad75aa1b4d7466a06d6f4c3dcd6bc5d9ed6b5bcfbd60537d0d5c6d39cd5a12396d55a4f98d49367d6d3a9e2e3d331b349d32a47ccd2aa2a26d2730b17d21fdc99d203c3cbd1e7aaa3d18b0582d18887fdd17a8de8d16d662ed14afd4ad11cc1a8d0e0578ed0dc2d9ed07ad764d042ea23d00fe548cffddb88cfd324c8cfa09e7ecf71330f
  | 6, 17 => 0xedcc8015edbc1497ed4c8460ed306f0bed155344ecb8d025ec3ab9c3ec2bae2eebadb105eb9a6769eb930fe8eb732719eb70d9ceeb6c339deb400c16eb1e4617eb0a41e4eb06c57fea7154b0e9e53193e9e231bee9a88fc5e996301ce9561cebe95368e6e9388076e91e1b9fe90b7785e8c899ade7a6e569e7910a16e6eac005e64d783de5cf4555e5987cb0e588c450e548beb9e53bf3abe531c9fbe4bbaaf5e4422ceae43bd178e410fd34e3261c89e31a8f92e2f05861e2a6534de26e9de4e2685e30e22962f9e21855a5e1cb2df2e1a70725e161076fe1436e87e12f9ec4e128ae5ce1089797e1018918e0ee83dee0ccdc33e0c38cf3dffc804bdeccaf1b
  | 6, 18 => 0xf7f39b6af7d13286f7878609f75b0c5df6b93be1f68f9243f66d765ef626d3baf61726cff5f661ccf5c8ef61f5c5631df5a7c628f59c77eff5624852f56137f5f552ff78f52d2ac0f518c99df50ab931f4df34a2f4d05169f4c61e33f4b94dbcf4756700f45c544df4211f77f415d518f40de31bf400734ef3f06d1bf39eb955f36aeca7f34db918f34407fcf32c942cf2fcc44bf2de029cf280ae7cf21408f0f1cd664cf1ac9cd0f17e3835f16ec0b2f14a1e25f0cfa886f0a2c349f07dce90f06889daf0642edceff3d4d7efef3392efea1d52efdd62e4efcb1b72ef96ffadef2a3371eef44baaeef35ebfee82a38eee612bdbee02c355edde5a6aedd255c2
  | 6, 19 => 0xffdbebcfffa618a5ff3c0a99fefb295dfed32564fe91d148fe4f323ffde0d6f0fddda604fdb09fb3fd7bfaa2fd697842fd61e8e8fcf47936fce3199dfc65eb08fbc15425fb53b777fb01ab8cfae2151cfab1e316fa70943dfa30181ff9d278c2f9b07d08f8f31b3af8dbda56f8ba1f8af84afc47f804d7a9
  | 7, 0 => 0x2db9ab7a2d0e79282c9098c12b5040452ad8df3d2928d39a2883348f27a80861277bdc3a26ed3de3267798a9220b795620ebf32c1fdd4e0d1eeda5a01e8963961dc256ee1da9d4e91d639a991d54652b1c1576e71bac14d81b7498d71a9438321a7c36721979e5c5197188f118faf7bd180303e71682bfcb167c611015c926f415498bdd15153459143a212e138caa3f1331745912a6d51711bfe28f11bcbe250fb51e2f0f37c82a0ee7b3d60e1bddba0e08c0c60d6675210d1465790c4770990a2fa0ce070f37ad06d91aeb057b40930575f7380373f78c034ce487032a18eb02aa172402a311da02875b1e01fb54d70121d32500e1cd8e00cad8d0008c399b
  | 7, 1 => 0x573fbc68568d02b45681e9a6556421e053eb11235244c9305218ac6251e879b751beb0115174cdc550c47ff950af4562505536cc4fa6988d4f407da94dbf3ef44bade8b14bacec5e4b5f4b934b414c7a4acda62a4ab365e34aaefdc74a4fe0e4499ee2ae49946c734947340f4896e643480946de47fb2bfe4734fb6c44ec0dee44dd87b24420ac984340a19c432641d74308022f42e024f141c49888411a6d6e3f812cf93e19393a3d4db5533cbae0ab3c66a9623bf1bcd33b2db8093a3a3e6f39de8efd38366ae03823420537bbbc0034e38d4733ecaa5d33624e92325ff44931dbabbb31c3dd8731b643be3148312031138fbb302207662f3497552dbf34e0
  | 7, 2 => 0x7fae8ee67d1337f07cbf73357b3046a17b01cda47a8e5d6e7a517fd879b79376795219697842aeba7809719c77951950773a01e57653b331762731ae753758e674bcea9774ab8f1474457430742ef8f073faefcc733babe27251034371a0e0087177cf4370813d80706864946ff4fd796ff44eb36f5fb7bf6e4c2a966d9bdcca6bee45a16ba60fee6b65bffd6b32203d6a34591468949bc2685c91df67e44df6674e0371669883a665e5075763d4f4966324a6ca626282d3617d50a160ee9ef3604b58995fb6ab5d5ea521e85e605c4a5e25604c5d23e3335cc1afe35bb245345ae670225aa9985f59e883ce58bc0da0581a2b56580e416957dc613757b52c14
  | 7, 3 => 0xa4e4deeea3e7ac03a3b4453ea306aa21a2666d4ea23be023a221c6c6a16d69aca11a51549de71c899cc07ccd9c3ef86c9a6da8ee9a477ca09a396f679a2b448299c1e11e9921ebff9826a7819787534b968769989661184f962c89f2960cd26395d8e71095b0ca839464ae469329f8839208b69d91c7c26c91947a589130875c90f33c2890211cad8ff597d38f186fd88ee16cc98ead1f728e5858a38d48edf48d002ab38cd719ee8c6431f48c40411f8c3e016c8c2417748bc7af3f8abf026a8a9336bb89ed784689944514870722a385915d40858d36f58525054883f16c4183aa186f81f7ffeb81b0d87a816132228156b30380e8953c800ae8b37fdfe867
  | 7, 4 => 0xcc4cbe6ccc2340dfcbeea6c6cbd2f82dcb3e58fac9eea473c8eca28ac81e1258c8040658c7aa3a0ec6f9ec42c6d7b408c6936b98c6096948c5e8c780c453e625c1467546c10ad4dac0d3096dbfaa04cabdfadab4bdc5fcc5bc799bffbbd74e2fbbd4c081bb84fd5ebb318079bac7e380ba0034b9b9bf36abb8a46e02b76d217fb7280600b5c58a7cb5a6c74bb41d665fb3e36f7ab3cc7abcb3c9a4e2b35d4f2ab2ed5bc3b25bf0dab24de47bb2159cc7b19a81fcb16c1d0eb14537a6b142f7f3b0c413baafc3f8f1ac6a21adab3d88f8aac7ad48a9a6305fa8f49b7aa7c37c9fa7246903a6ce01a6a6bfdabca68d030ba60abd2fa5ab8a2fa55a6f63a54cc2f1
  | 7, 5 => 0xfd9bad12fcc8ad99fbae1dd1f9e1749cf8a2f88df849e4b5f7e17249f642b922f50f214df3b0593bf2072a76f1ea8037f13a326beed46e17eecac21eedb8eb6eed9cd2a0ebdbf8f8eb79d040ea7ece27e903ca3fe8e58db2e7828b8ae5c2887ae5965522e4a6fb8ce2ffd13be2dcfa94e1f9b9cde06c514fe0377b51df7bce55deff74a3dec42d32de79d55fdde28de0dd510b16dca37187dc325418dc2cfc87db5108c3d95a255fd91c69d7d90c9e5ed8035051d7f2524ad7832962d7106cbbd6ca8f4ed6b4be45d631b0e3d50be031d4b0cbc9d44cf732d3fd8b05d24e0b44d166a18fd122bf11d10c691ad09f4145cf1f6ec4ce099e8cccf9cca7ccdc06c8
  | 7, 6 => 0xffaa0c09ff34ed87fe5f1be6fdc271ce
  | 8, 0 => 0xfe98e010f7c60b5cf38b611ff1e33d02e76c0702e485b15fcef65dffcde6f350ccde467bb55aeff39f43274498ac46c58fde8305758192a35e605c4a5cb37c435b1a3bce4f85b9324341173629a1cf9b19f82abb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1e091927cb1e092727cb
  | 5, 0 => 0xb6ce0197170c200c1ecedd1e20def4e73f3febbc0102eccc02022f58cf03da1ecb0209f0d0e90a3000d202eb27e81fde2009f6d19c2fe5012064cc40f1535e7a
  | 5, 1 => 0x2270117eb20d3ee59f002bcdbd20201cde3e2d43ff2090102b41ee4070a0ad0bccc0a01d804dbd5cb270cd3ebcf095ff00326ccd4dc5ecee102020901b2e9b3
  | 5, 2 => 0x37e6e50259e7bce327dc0265cc07d6d1cce027cde9f2dcf700b6cde81ff54ada0ce6d3e527845ff0e727d0cb01d4a818010ce3e2ebd1e4d7ebd4e1d207ce03db
  | 5, 3 => 0x3f02cee409d0a202cfd2d61f5a72cec2eaeff11eeb1eda02e6037f7500f3393f1fe21ed1d9dccb1e00000120d35e02dfcfea0c02db0a00d7e80294070cb627da
  | 5, 4 => 0x5e015ea0dc0ded
  | 6, 0 => 0x34833f494b9938827b6fa4bc8a065f08774b076a98b14b0138025a5d7f792364586364b1be0615640301640d02c207bec8b0a0033f01a0591f02bc6c3f012400
  | 6, 1 => 0x2856a7bb5e980301a657023dc259b57e06000220580a03385e80153f1e9c42894399a932935e176d413c6e07220db601b06401005e5a02005b0190201f597845
  | 6, 2 => 0x1cb121be980156284d0298016e2854a16403085016a2753f05026dc85e02b1014fab3c0203b80b018b00baa4a1241f41a5010329076d53157368855e75050387
  | 6, 3 => 0x58850045263021924b344099a9015238bca4027741150055073d21381a38b6005d02b0640002020159b00a6601a3021806c3278c036f00021e0e4b0108200d5e
  | 6, 4 => 0x60868c30c64014b5802b23f490252580901076e863f09750ac1a44664751f0507b900638938433f033002153285735f0e0c87af85605fb15903b5019a5b7897
  | 6, 5 => 0x980521502a010701055638650002024e883fb8a09e013a066c47b6a3364c07bb1573c20b011503b1184f15670087589ba53c0e01020206ba5702617e653f6b3e
  | 6, 6 => 0x1fbc5fa8770107660759020207020138024b000841262603bf02561f08ba41033ab0b65f5f59b0025e05015f98039985018709594c169f3f26c3050da4bd02bc
  | 6, 7 => 0x76665e010099b785996461a8759e009d6b08ab0105b68b8943384904010a0152070297021501a70c5eae7541b6c16c15354da6630107b19473450a4b10015985
  | 6, 8 => 0x59570101050764b158070006b7595805009c99009f391ea40501bc1507297254020003746e86564b07b14f647d003bba05a14b5f3d0305474b000636993902c3
  | 6, 9 => 0x141c1000184bc3a03266b721534387b5f075050a459050100269b05075e0abdb6b01f016a480141b14b3fbf29189d025e89413fc04cc303073e0002065f6259
  | 6, 10 => 0x6b01059998641875c388420600028d18588e4908953815a80207b51e2175649d91835a00c1025f4c44012a0232037303bb007c0676b185006499015f58415c0a
  | 6, 11 => 0x70050205440007381f9f0399025f587d5328a42121bc000118434e5c8008b90618990205bf019db09ba147155b678527416d083c003f2106011fc5009c083859
  | 6, 12 => 0x86333e96020098727ca315b15b9f590098b5548141c4989d089abc6b00a7073f011f6c0a015f2656c202419bc75d8f7303bd26643f5828371818a80027007451
  | 6, 13 => 0xa1063699106dc3017115028515024838426402b4067400c0075fc60568011f62090db0a801380d010530030872a15f00a7b010275207065ebbb083594198a82d
  | 6, 14 => 0x1fb099a00741580247bf9eb108184203219ba379bbac2077410655c461000d3e98b370213372a8464472ca0006051fbb0101323b85856099010d6bbf086a0500
  | 6, 15 => 0x8300b002990a8a020e98065665a66a38b0597c589f074e00010202638e0202c9a8b8036b0002024a0d5706980755310a5f8d01063fbc0a56815e7f81189dbd17
  | 6, 16 => 0x5e59080e5e0100997a5ebfbb138535aa742507c26ac2acc7b1b0030a73024d5e3aa7b10e03453821005f4166c2980a510661a1015d081500006d416d01bf5f9d
  | 6, 17 => 0x607a864589a012e0168a78108bf41069d0121003f0503016a990715be385999482106587a000d027b030c180170010606360800019b700d0f7903b1a35f4021
  | 6, 18 => 0x3400087508870241667269a2755fbd070207ca5779b7987ea1a87b5eb0031539bd4b003e6d7e54af5901053fb16b6a8605984fa6000da81f6e64463eb65ead98
  | 6, 19 => 0x2c30758000a013fb950982858017ca3b13fb0b8a84d415e3a03559c8273
  | 7, 0 => 0x2c2b060d281a1b0a012b2b0e061d15210b2b2a150a120e1f0a15181f21181f182a1228142a0e182b1a280d1a0d2101120a1c18151c082c21180a1b081f240600
  | 7, 1 => 0x151f0215111a150e1112050e0d110a1f1a0e14160a1d26121c1514262615072a0315142c1c1a1f0a0a28071f18151f1c282a11180d0d211f1f14030226150a2a
  | 7, 2 => 0x2c0a1500140e26031d1c28181d0e1a2c0d110a1203212b21210e1f2a122114260d1a072a11021b020e150614261815122a1d0a041c1f2c2b152c0d051f0a2107
  | 7, 3 => 0x1b0a11281f181c28211c111d1b1f1f000d032a1a08140d1f2a262103011d01180d1514181c080d0a21212c0d0a151f211c21281f2b15002b0a1b28112b1a151b
  | 7, 4 => 0x121140d26000a0028020206260e021d122118120d0021182a2c0d151518032c0a151f18071b1c0d0a260a011b1f0d0a1b2111081a181d2c1d0d151a14212621
  | 7, 5 => 0x1f062a1d0211001a1d2c2114260018031c18182b0d2b211f28150d070115030e28182a0e2c1b180a020d1202180a1206060728120e181d1115112b0106011b03
  | 7, 6 => 0x51f0d1b
  | 8, 0 => 0x60303060603060306060303030604030306030606
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_280 roots_280 5 s ws hint
  | 1 => checkCutEntry dom_320 roots_320 5 s ws hint
  | 2 => checkCutEntry dom_354 roots_354 5 s ws hint
  | 3 => checkCutEntry dom_375 roots_375 8 s ws hint
  | 4 => checkCutEntry dom_376 roots_376 9 s ws hint
  | 5 => checkCutEntry dom_380 roots_380 6 s ws hint
  | 6 => checkCutEntry dom_397 roots_397 8 s ws hint
  | 7 => checkCutEntry dom_404 roots_404 5 s ws hint
  | 8 => checkCutEntry dom_407 roots_407 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_408 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_280 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_320 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_354 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_380 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_397 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_404 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_407 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_408 goalM u ys) : RunD dom_408 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_408 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 249 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 249 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 (range_split z6_144 z6_168)) (range_split z6_192 (range_split z6_216 z6_240))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 119 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 23 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 119 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
def RootG (s : Nat) := ((roots_408.map (· &&& dom_408)).sublists.all
  (rootCheck dom_408 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_408 roots_408 goal_408 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_408

theorem low_408 : Lower dom_408 roots_408 goal_408 10 := S_408.noCircuit

def dom_409 : Nat := 0xffffffffffffffff
def goal_409 : Nat := 0xbfb03f30bfb0cccc
def roots_409 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_409 : Lower dom_409 roots_409 goal_409 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 22, 23)] (by decide +kernel) (by decide +kernel) low_408

def target (x : Fin 6 → Bool) : Bool := (13812609535752326348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_409.testBit r.val = true →
    roots_409.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_409.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_409, Avail mask256 roots_409 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_409 hfan 0 roots_409 roots_409 rfl hsup0
  set out := (execN C.gates roots_409).getD C.output 0
  have hout : out &&& dom_409 = goal_409 &&& dom_409 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_409.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_409 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_409 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_409).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_409)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_409).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_409 &&& mask256 = dom_409 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_409 = goal_409 &&& dom_409 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_409, hd63, hout]
  have hncT : ¬ IsConst dom_409 goal_409 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_409 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_409 roots_409 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_409, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_409 roots_409 0 roots_409 from rfl) hwsD
  have hL := low_409 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127182__k11_aux

theorem PEqualNP.Outside.V_meta_127182__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13812609535752326348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13812609535752326348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127182__k11_aux.upper, PEqualNP.Outside.V_meta_127182__k11_aux.lower⟩
