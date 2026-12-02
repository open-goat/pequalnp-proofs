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
namespace PEqualNP.Outside.V_meta_126783__k10_aux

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

def dom_117 : Nat := 0x20200000202
def goal_117 : Nat := 0x200000200
def roots_117 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_117
def pairsG : List (Nat × Nat) := [(1, 9), (1, 33), (41, 33), (41, 9)]
def r1sG : List Nat := [0x1, 0x1, 0x29, 0x29]
def r2sG : List Nat := [0x9, 0x21, 0x21, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x292929090909, 0x292929212121]
def goalM : Nat := goal_117 &&& dom_117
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
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_117.map (· &&& dom_117)).sublists.all
  (rootCheck dom_117 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_117 roots_117 goal_117 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 4 := S_117.noCircuit

def dom_118 : Nat := 0x202020202020202
def goal_118 : Nat := 0x202000202000200
def roots_118 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_118 : Lower dom_118 roots_118 goal_118 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020000, 41, 57)] (by decide +kernel) (by decide +kernel) low_117

def dom_122 : Nat := 0x2222222222222222
def goal_122 : Nat := 0x2222002222202220
def roots_122 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020, 1, 5)] (by decide +kernel) (by decide +kernel) low_118

def dom_140 : Nat := 0x222200002222
def goal_140 : Nat := 0x2200002220
def roots_140 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_140 : Lower dom_140 roots_140 goal_140 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020, 1, 5)] (by decide +kernel) (by decide +kernel) low_117

def dom_178 : Nat := 0xa0a0a0a0a0a0a0a
def goal_178 : Nat := 0xa0a000a0a080200
def roots_178 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_178 : Lower dom_178 roots_178 goal_178 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 9, 11)] (by decide +kernel) (by decide +kernel) low_118

def dom_191 : Nat := 0xa0a00000a0a
def goal_191 : Nat := 0xa00000200
def roots_191 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_191 : Lower dom_191 roots_191 goal_191 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808, 9, 11)] (by decide +kernel) (by decide +kernel) low_117

def dom_201 : Nat := 0xa0a0a0a
def goal_201 : Nat := 0xa080200
def roots_201 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_201
def pairsG : List (Nat × Nat) := [(1, 9), (17, 19), (11, 27), (3, 19), (17, 25), (11, 9), (17, 27), (1, 19), (3, 27), (1, 25), (17, 9), (3, 9), (11, 19), (11, 25), (1, 27), (3, 25)]
def r1sG : List Nat := [0x1, 0x11, 0xb, 0x3, 0x11, 0xb, 0x11, 0x1, 0x3, 0x1, 0x11, 0x3, 0xb, 0xb, 0x1, 0x3]
def r2sG : List Nat := [0x9, 0x13, 0x1b, 0x13, 0x19, 0x9, 0x1b, 0x13, 0x1b, 0x19, 0x9, 0x9, 0x13, 0x19, 0x1b, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b090909]
def goalM : Nat := goal_201 &&& dom_201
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
  | 0 => 0x4523024b92c46d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3deef7551ceae31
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_201 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_201 goalM u ys) : RunD dom_201 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_201 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_201.map (· &&& dom_201)).sublists.all
  (rootCheck dom_201 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_201 roots_201 goal_201 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_201

theorem low_201 : Lower dom_201 roots_201 goal_201 4 := S_201.noCircuit

def dom_204 : Nat := 0xa0a0a0a0a0a0a0a
def goal_204 : Nat := 0xa0a000a0a080200
def roots_204 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_204
def pairsG : List (Nat × Nat) := [(43, 59), (1, 9), (17, 19), (1, 33), (41, 57), (11, 27), (3, 19), (3, 35), (17, 25), (17, 49), (11, 9), (41, 33), (41, 9), (43, 35), (3, 51), (17, 27), (1, 19), (17, 51), (3, 27), (11, 59), (1, 25), (17, 57), (1, 35), (41, 59), (1, 49), (3, 33), (17, 9), (41, 49), (43, 27), (41, 35), (17, 33), (3, 9), (41, 25), (11, 19), (43, 51), (43, 57), (11, 35), (11, 25), (43, 9), (43, 33), (1, 27), (17, 59), (1, 51), (3, 59), (1, 57), (11, 51), (41, 51), (3, 49), (17, 35), (3, 25), (11, 57), (41, 27), (11, 33), (43, 19), (43, 25), (43, 49), (1, 59), (3, 57), (11, 49), (41, 19)]
def r1sG : List Nat := [0x2b, 0x1, 0x11, 0x1, 0x29, 0xb, 0x3, 0x3, 0x11, 0x11, 0xb, 0x29, 0x29, 0x2b, 0x3, 0x11, 0x1, 0x11, 0x3, 0xb, 0x1, 0x11, 0x1, 0x29, 0x1, 0x3, 0x11, 0x29, 0x2b, 0x29, 0x11, 0x3, 0x29, 0xb, 0x2b, 0x2b, 0xb, 0xb, 0x2b, 0x2b, 0x1, 0x11, 0x1, 0x3, 0x1, 0xb, 0x29, 0x3, 0x11, 0x3, 0xb, 0x29, 0xb, 0x2b, 0x2b, 0x2b, 0x1, 0x3, 0xb, 0x29]
def r2sG : List Nat := [0x3b, 0x9, 0x13, 0x21, 0x39, 0x1b, 0x13, 0x23, 0x19, 0x31, 0x9, 0x21, 0x9, 0x23, 0x33, 0x1b, 0x13, 0x33, 0x1b, 0x3b, 0x19, 0x39, 0x23, 0x3b, 0x31, 0x21, 0x9, 0x31, 0x1b, 0x23, 0x21, 0x9, 0x19, 0x13, 0x33, 0x39, 0x23, 0x19, 0x9, 0x21, 0x1b, 0x3b, 0x33, 0x3b, 0x39, 0x33, 0x33, 0x31, 0x23, 0x19, 0x39, 0x1b, 0x21, 0x13, 0x19, 0x31, 0x3b, 0x39, 0x31, 0x13]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xb0b0b090909, 0x292929090909, 0x2b2b2b090909]
def goalM : Nat := goal_204 &&& dom_204
def NN : Nat → Nat
  | 3 => 2
  | 4 => 22
  | 5 => 34
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf48765634f31dbf8
  | 4, 0 => 0xf76b3835e6958526dd15c959ca336ff2c7169f12b7b2c0b4ad91c2e0a7c5b361a78ad1459c407b0397a36ae496bbc617836cde817344ef1269a6095562b8ad99518c3a8d4ce250c23f517d0a3afaebd1175758ae04087118
  | 5, 0 => 0xf57807b5ed3db8c8e880c665e2ba3dbbe14098e4dd367023dd15c959d261d02dc53b6b27c2e0b9fec239e0bebfffe9abb8e7ce9cae745b88a9a61157933c5404807e8a0a74dc751e6dd94b5f6b1fa421654853f3621eab24598a5abf5345e676437c4c953993692c38612d55357e6bca2207550118a51cb718169a571279265011df65920552c14a
  | 6, 0 => 0xa3644373790744a92b02ffc9184535cf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x33339eeb13
  | 4, 0 => 0xde62d4de6d14cc4e14ee6274c35434c44e04c24e44ce0e44c562d4d45aa4cc4e64c45a048a8e14c49aa48b42046a4814
  | 4, 1 => 0xde6274c45a84ce2274fe62d4ce20748a4e14
  | 5, 0 => 0x45a90a62f16a970f7354b88bd475e622d52e22d5a96916a82a0c35244de22d4ae22d5097116a4eb88b5455f622d52e2d17a97388b4eb88bd8a5
  | 5, 1 => 0xc45a90ac5ed505738a45abdc45a95067113a62d16a57116b12b8a45475ce2d16aef116a97148bdab87b5445c45aa3a83388b53388bdaa0c45474
  | 5, 2 => 0x116a8280c45274
  | 6, 0 => 0x622d4a62916a94188b54988bdaa5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa080a080a080a08a0800000a080000a000a000a000a00a000a0000000000a0008000a00080080808080808080820202020202020220202000202020000a000a000a000a00a000a000000000020002000200020000a0a00000a0a0000a0800000a0800002020000020200000000a0a0a0a000000002020202
  | 1 => 0xa0a0a0a0a0a0a00a0a0a0a0a0a0808a0a0a0a0a0a0000a0a0a0a0a080a08a0a0a0a0a000a00a0a0a0a0a000800a0a0a0a08080808a0a0a0a00000000a0a0a080a0a0a08a0a0a000a0a0a00a0a0a0008080800a0a08080a0a0808a0a000a0a0a0000a0a00020a0a0002a0a00000a0a0000a0a000008080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefee8ffba8c7cf1000000000000000cfc60ff38883c318e840cd388038114f420fe100824216f6a8fe920c64e190957016df39b1e80942016ca29b143039f00c777c3ce00000000000000010117004573830effefdffbbdd7cfbefee8ffba8c7cf1908550129d1181a717bf32c77fc7ee10117004573830e
  | 1 => 0xcfd62ff7caabf35effeafffeaefff58e942cd7ca2bb15efee8ffba8c7cf1cfc60ff38883c31cfc60ff38883c31efee8ffba8c7cf18e840cd38803811effeafffeaefff5cfd62ff7caabf35cfc60ff38883c316f7aafed62ee7e500102004422830410117004573830e001020044228304000000000000000
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb6f7f7fb4fff5f7b6e7f2f10bfc17534e1b6994bc95333041a0800a8001134e1b2910bc81319296f1630cfe0e56d690e9cf301f1a6c690698d301712cb1e4966b436acc491e4946b426a8849080804b000a0801100d0e6403c8a0010050a440348201000c0c6001c0a86a016394159566042006184101502
  | 1 => 0xffffffffffffffffffffbf7bffebfdfffffbf7bffebfdfffffffffffffff7dffffdfffeffbb7dfffbd7bfeebb9fbdff9e7befeafd795fe9c6bea6a99fefff7fbdfff7f7feeff6f9dbfd777facff0e19afc275fefff3f39ffe3f5fffffbf7bffebfdffeffaf5bbfcb7dfeeff2f19bfc375facff0e19afc275
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe101d101a102a101a10091026102610161002102210121000003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 3 => 1
  | 4 => 29
  | 5 => 39
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8ff9965f
  | 4, 0 => 0xf57807b5ed3db8c8e03f7228dd2fbb94c1df9342c1322582b76f80f7b0bf0caaa3644373933c54048ba72d6e83299ec47d3d29bd74dc751e6dd94b5f5db15bf0526705ae427b25d941e482a641a440033a36d95e36d3ee602b02ffc9296b79bd1fb9a23218a8b6ba1099a9730b0b9ad707b2c538
  | 5, 0 => 0xf373f1a7f1688853ecfa790bddb02deed66ae2accd883e7fc4c0b633c1322582b7e44f87b4c3e291b1cd926fabec8b74a36443739aba919691ba0a6290a679798f6261f9880bb092790744a978061ded701f82bb654eea4464d52c795a008c8350c5ef864cda277d4c5f728946365a6445b36e39409e00173ece3fff33547b9a325ca32f2b02ffc9184535cf12bd68c8118e12cb0f366a6207c3a5a3
  | 6, 0 => 0xf373f1a791ba0a6250c5ef86
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xf4a09cbb5ed7a8b3ad02241a22393
  | 5, 0 => 0x60a620000000023023222032200300100026
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 5 s ws hint
  | 1 => checkCutEntry dom_178 roots_178 6 s ws hint
  | 2 => checkCutEntry dom_191 roots_191 5 s ws hint
  | 3 => checkCutEntry dom_201 roots_201 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_204 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_204 goalM u ys) : RunD dom_204 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_204 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_204.map (· &&& dom_204)).sublists.all
  (rootCheck dom_204 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_204 roots_204 goal_204 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_204

theorem low_204 : Lower dom_204 roots_204 goal_204 7 := S_204.noCircuit

def dom_205 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_205 : Nat := 0xaaaa00aaaaa82220
def roots_205 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_205 : Lower dom_205 roots_205 goal_205 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_204

def dom_227 : Nat := 0xa0a00000a0a0
def goal_227 : Nat := 0xa000002020
def roots_227 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_227
def pairsG : List (Nat × Nat) := [(7, 39), (47, 39), (15, 13), (45, 37), (45, 13), (7, 5), (7, 13), (15, 39), (45, 39), (7, 37), (47, 13), (45, 5), (47, 37), (15, 5), (15, 37), (47, 5)]
def r1sG : List Nat := [0x7, 0x2f, 0xf, 0x2d, 0x2d, 0x7, 0x7, 0xf, 0x2d, 0x7, 0x2f, 0x2d, 0x2f, 0xf, 0xf, 0x2f]
def r2sG : List Nat := [0x27, 0x27, 0xd, 0x25, 0xd, 0x5, 0xd, 0x27, 0x27, 0x25, 0xd, 0x5, 0x25, 0x5, 0x25, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707050505, 0xf0f0f050505, 0x2d2d2d050505]
def goalM : Nat := goal_227 &&& dom_227
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaabd8aad955308d0837a8ab81a927701135c15011086b5e1
  | 4, 0 => 0xaabd8aad
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567993d19fd4eb07aa3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000008080a0a000000000a0000000a000a0000000000080800000808020200000202000a0000000a000000000a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9d1afd9e9d1af6e70918026162e5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x538b538b045400000183fe7cfbabac74
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
def RootG (s : Nat) := ((roots_227.map (· &&& dom_227)).sublists.all
  (rootCheck dom_227 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_227 roots_227 goal_227 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_227

theorem low_227 : Lower dom_227 roots_227 goal_227 5 := S_227.noCircuit

def dom_228 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_228 : Nat := 0xa0a000a0a0a02020
def roots_228 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_228 : Lower dom_228 roots_228 goal_228 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_227

def dom_248 : Nat := 0xaa00aa
def goal_248 : Nat := 0xa80020
def roots_248 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_248
def pairsG : List (Nat × Nat) := [(1, 5), (17, 19), (3, 19), (17, 21), (7, 23), (7, 5), (17, 23), (1, 19), (3, 23), (1, 21), (17, 5), (3, 5), (7, 21), (7, 19), (1, 23), (3, 21)]
def r1sG : List Nat := [0x1, 0x11, 0x3, 0x11, 0x7, 0x7, 0x11, 0x1, 0x3, 0x1, 0x11, 0x3, 0x7, 0x7, 0x1, 0x3]
def r2sG : List Nat := [0x5, 0x13, 0x13, 0x15, 0x17, 0x5, 0x17, 0x13, 0x17, 0x15, 0x5, 0x5, 0x15, 0x13, 0x17, 0x15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707050505]
def goalM : Nat := goal_248 &&& dom_248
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
  | 0 => 0x44a3030b93446cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3dedf7961d69e29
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_248 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_248 goalM u ys) : RunD dom_248 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_248 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_248.map (· &&& dom_248)).sublists.all
  (rootCheck dom_248 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_248 roots_248 goal_248 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_248

theorem low_248 : Lower dom_248 roots_248 goal_248 4 := S_248.noCircuit

def dom_249 : Nat := 0xaa00aa00aa00aa
def goal_249 : Nat := 0xaa00aa00a80020
def roots_249 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_249 : Lower dom_249 roots_249 goal_249 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_248

def dom_258 : Nat := 0xaaaa0000aaaa
def goal_258 : Nat := 0xaa00002220
def roots_258 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_258 : Lower dom_258 roots_258 goal_258 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 5, 7)] (by decide +kernel) (by decide +kernel) low_140

def dom_263 : Nat := 0xaaaa0000aaaa
def goal_263 : Nat := 0xaa00002220
def roots_263 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_263
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (1, 33), (7, 39), (3, 35), (47, 39), (15, 13), (45, 37), (11, 9), (45, 13), (41, 33), (7, 5), (41, 9), (43, 35), (1, 37), (1, 35), (3, 39), (1, 13), (3, 33), (7, 35), (41, 13), (7, 13), (41, 35), (3, 5), (3, 9), (15, 39), (43, 39), (11, 35), (11, 13), (41, 37), (45, 39), (7, 37), (45, 33), (43, 9), (47, 13), (43, 33), (45, 5), (45, 9), (47, 35), (47, 37), (15, 5), (15, 9), (1, 39), (41, 39), (3, 37), (3, 13), (11, 39), (43, 37), (11, 33), (15, 35), (11, 5), (7, 33), (45, 35), (43, 13), (7, 9), (41, 5), (15, 37), (47, 5), (47, 9), (47, 33), (11, 37), (43, 5), (15, 33)]
def r1sG : List Nat := [0x1, 0x1, 0x1, 0x7, 0x3, 0x2f, 0xf, 0x2d, 0xb, 0x2d, 0x29, 0x7, 0x29, 0x2b, 0x1, 0x1, 0x3, 0x1, 0x3, 0x7, 0x29, 0x7, 0x29, 0x3, 0x3, 0xf, 0x2b, 0xb, 0xb, 0x29, 0x2d, 0x7, 0x2d, 0x2b, 0x2f, 0x2b, 0x2d, 0x2d, 0x2f, 0x2f, 0xf, 0xf, 0x1, 0x29, 0x3, 0x3, 0xb, 0x2b, 0xb, 0xf, 0xb, 0x7, 0x2d, 0x2b, 0x7, 0x29, 0xf, 0x2f, 0x2f, 0x2f, 0xb, 0x2b, 0xf]
def r2sG : List Nat := [0x5, 0x9, 0x21, 0x27, 0x23, 0x27, 0xd, 0x25, 0x9, 0xd, 0x21, 0x5, 0x9, 0x23, 0x25, 0x23, 0x27, 0xd, 0x21, 0x23, 0xd, 0xd, 0x23, 0x5, 0x9, 0x27, 0x27, 0x23, 0xd, 0x25, 0x27, 0x25, 0x21, 0x9, 0xd, 0x21, 0x5, 0x9, 0x23, 0x25, 0x5, 0x9, 0x27, 0x27, 0x25, 0xd, 0x27, 0x25, 0x21, 0x23, 0x5, 0x21, 0x23, 0xd, 0x9, 0x5, 0x25, 0x5, 0x9, 0x21, 0x25, 0x5, 0x21]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x70707050505, 0xf0f0f050505, 0x2d2d2d050505]
def goalM : Nat := goal_263 &&& dom_263
def NN : Nat → Nat
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fe3400cb0a536a9c7599aa861e5b097788be12546ecd2c446a7a242f81f194
  | 5, 0 => 0xedc5cc93e9497acfe6f628498a726ab564149658426b9e370c0976d20be303e1
  | 6, 0 => 0xf9dfd4ec
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x65214a8604b8614a986484314ba624cb864a4324
  | 5, 0 => 0xa87655a865250a8434086514a865150a6524ca86550ba864
  | 6, 0 => 0xa8654
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa0000aa00aaaa00008888aaaa00000000aa8800008888aa000000aa00aa0000000000a0a00000a0a08888000088882222000022220a0a00000a0a00aa000000aa00000000aaaa000000002222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7fb7cbff7e5037e0fffff7fffffa7ff0bac223fd9140da83ffffdfffffe9ffc7fb7cbff7e5037e05d6111fec8a06d413d680fd708a02ba3fb7f9e74fd694bc00900c316052d687614bf8147bafea2e0120d00206bf207e8a7bb804dd7e4af800004000002c007
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5d7bfeefff7ff7feb237b993dc9bc979646f7327b93792f000926202724d01c04602226113213420000000000000000ce93f653dacd2ba400926202724d01c7fedb3bfb1b65fc798b604d612996a2dee7f7767bb37b2f5372119b08d90da1a6e4233611b21b43
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1420428404508009102122021840c3081061010c2000840c1080821000000600008000080000
  | 1 => 0x24881c8102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 13 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 0 = true)
def wireS (i : Nat) := if i < 13 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 13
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
  | 3 => 1
  | 4 => 31
  | 5 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6d84f981
  | 4, 0 => 0xf9dfd4ecf09e3054ebbbf652db6bcf30d06997ebce0b192ecde706f1be6668f6b3022a08b2437f8fa29074c893d22c12935513ef8d12321a857f4fe370b3bb526f2d97286eb904d56afb5d8a6a3cb311580c8f164ef8febf4d9e0ff64b4e477133b418bb2726caaa2464c1db226f943f21b0e9c611fddeff06f23241
  | 5, 0 => 0xfbf692caf9dfd4ece56a026cde9b015fd8e1fce2c189b7ecbe6668f6b9f39e8ba2bb3141a29b4c4c8b2e39ca89177bec86cef66f7e73cf855e3f371c493822d143c66fd83ac29fe636de07ab2a1480a0226f943f21b0e9c61dca83d117b24b3d146246ba02e2631b02c27e26
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2
  | 4, 0 => 0xd8212d05535ee0348163e07495c43b12d34428
  | 5, 0 => 0x60100210000001421080200004000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_140 roots_140 5 s ws hint
  | 1 => checkCutEntry dom_191 roots_191 5 s ws hint
  | 2 => checkCutEntry dom_227 roots_227 5 s ws hint
  | 3 => checkCutEntry dom_258 roots_258 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_263 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_140 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_258 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_263 goalM u ys) : RunD dom_263 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_263 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) := ((roots_263.map (· &&& dom_263)).sublists.all
  (rootCheck dom_263 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_263 roots_263 goal_263 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_263

theorem low_263 : Lower dom_263 roots_263 goal_263 7 := S_263.noCircuit

def dom_270 : Nat := 0xaaaaaaaa
def goal_270 : Nat := 0xaaa82220
def roots_270 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_270 : Lower dom_270 roots_270 goal_270 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_201

def dom_273 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_273 : Nat := 0xaaaa00aaaaa82220
def roots_273 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_273
def pairsG : List (Nat × Nat) := [(1, 5), (43, 59), (1, 9), (17, 19), (15, 31), (1, 33), (41, 57), (11, 27), (3, 19), (7, 39), (3, 35), (17, 25), (17, 21), (47, 63), (7, 23), (17, 49), (45, 61), (47, 39), (15, 13), (45, 37), (11, 9), (45, 13), (41, 33), (7, 5), (41, 9), (43, 35), (3, 51), (17, 27), (17, 23), (1, 37), (1, 19), (43, 63), (7, 31), (3, 23), (17, 51), (3, 27), (41, 61), (45, 63), (11, 59), (17, 29), (1, 25), (1, 21), (11, 31), (17, 57), (17, 53), (1, 35), (41, 59), (15, 63), (7, 55), (3, 39), (1, 49), (1, 13), (3, 33), (45, 29), (17, 9), (7, 35), (17, 5), (41, 13), (41, 49), (47, 61), (43, 27), (7, 13), (41, 35), (3, 5), (17, 33), (47, 31), (3, 9), (41, 25), (11, 19), (43, 51), (7, 21), (15, 39), (43, 57), (47, 55), (47, 59), (43, 39), (11, 35), (15, 29), (11, 13), (45, 53), (45, 57), (11, 25), (41, 37), (15, 23), (15, 27), (45, 39), (7, 19), (7, 37), (45, 33), (43, 9), (47, 13), (43, 33), (45, 5), (45, 9), (47, 35), (47, 37), (15, 5), (15, 9), (1, 23), (1, 27), (17, 59), (17, 55), (1, 51), (11, 63), (3, 55), (1, 29), (3, 59), (17, 61), (1, 57), (1, 39), (3, 31), (1, 53), (7, 63), (17, 31), (41, 63), (43, 55), (11, 51), (7, 53), (11, 29), (17, 37), (41, 53), (15, 61), (11, 23), (45, 55), (45, 59), (41, 39), (3, 37), (7, 51)]
def r1sG : List Nat := [0x1, 0x2b, 0x1, 0x11, 0xf, 0x1, 0x29, 0xb, 0x3, 0x7, 0x3, 0x11, 0x11, 0x2f, 0x7, 0x11, 0x2d, 0x2f, 0xf, 0x2d, 0xb, 0x2d, 0x29, 0x7, 0x29, 0x2b, 0x3, 0x11, 0x11, 0x1, 0x1, 0x2b, 0x7, 0x3, 0x11, 0x3, 0x29, 0x2d, 0xb, 0x11, 0x1, 0x1, 0xb, 0x11, 0x11, 0x1, 0x29, 0xf, 0x7, 0x3, 0x1, 0x1, 0x3, 0x2d, 0x11, 0x7, 0x11, 0x29, 0x29, 0x2f, 0x2b, 0x7, 0x29, 0x3, 0x11, 0x2f, 0x3, 0x29, 0xb, 0x2b, 0x7, 0xf, 0x2b, 0x2f, 0x2f, 0x2b, 0xb, 0xf, 0xb, 0x2d, 0x2d, 0xb, 0x29, 0xf, 0xf, 0x2d, 0x7, 0x7, 0x2d, 0x2b, 0x2f, 0x2b, 0x2d, 0x2d, 0x2f, 0x2f, 0xf, 0xf, 0x1, 0x1, 0x11, 0x11, 0x1, 0xb, 0x3, 0x1, 0x3, 0x11, 0x1, 0x1, 0x3, 0x1, 0x7, 0x11, 0x29, 0x2b, 0xb, 0x7, 0xb, 0x11, 0x29, 0xf, 0xb, 0x2d, 0x2d, 0x29, 0x3, 0x7]
def r2sG : List Nat := [0x5, 0x3b, 0x9, 0x13, 0x1f, 0x21, 0x39, 0x1b, 0x13, 0x27, 0x23, 0x19, 0x15, 0x3f, 0x17, 0x31, 0x3d, 0x27, 0xd, 0x25, 0x9, 0xd, 0x21, 0x5, 0x9, 0x23, 0x33, 0x1b, 0x17, 0x25, 0x13, 0x3f, 0x1f, 0x17, 0x33, 0x1b, 0x3d, 0x3f, 0x3b, 0x1d, 0x19, 0x15, 0x1f, 0x39, 0x35, 0x23, 0x3b, 0x3f, 0x37, 0x27, 0x31, 0xd, 0x21, 0x1d, 0x9, 0x23, 0x5, 0xd, 0x31, 0x3d, 0x1b, 0xd, 0x23, 0x5, 0x21, 0x1f, 0x9, 0x19, 0x13, 0x33, 0x15, 0x27, 0x39, 0x37, 0x3b, 0x27, 0x23, 0x1d, 0xd, 0x35, 0x39, 0x19, 0x25, 0x17, 0x1b, 0x27, 0x13, 0x25, 0x21, 0x9, 0xd, 0x21, 0x5, 0x9, 0x23, 0x25, 0x5, 0x9, 0x17, 0x1b, 0x3b, 0x37, 0x33, 0x3f, 0x37, 0x1d, 0x3b, 0x3d, 0x39, 0x27, 0x1f, 0x35, 0x3f, 0x1f, 0x3f, 0x37, 0x33, 0x35, 0x1d, 0x25, 0x35, 0x3d, 0x17, 0x37, 0x3b, 0x27, 0x25, 0x33]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707050505, 0xf0f0f050505, 0x2d2d2d050505]
def goalM : Nat := goal_273 &&& dom_273
def NN : Nat → Nat
  | 3 => 5
  | 4 => 34
  | 5 => 302
  | 6 => 382
  | 7 => 57
  | 8 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf237dc028763617f860880185f2e852854805b81
  | 4, 0 => 0xfd433f9dfc55a5dfe70b3d9ee0b96e9fd8bf8411d28483d8d1df77c1c29366bfbd26753cbb23fb8cb3394807b0e3a9e5acdfb515a2318b6e9e2ef5959be6eeb095ba44bd938419f08c99938469c05ee563080cb45cab8eb156f16079520c04094e2750103d03d9fe3856e2fd36de1ff6292a81af27a11ad423ea597f0f60379f0c080bff0203acd3
  | 5, 0 => 0x466461e34658d3e945ea2b6144393c604246c3e7421dc48041f13e143f702d413f1d13633eab0c103ea95a6c3e4468ed3e2225223d8f9d2e3d63f0eb3c447f853a4f78d43915417537c6c090374aeb11369e1a5f338b60cc33783476329050df31fdd78c2fd46c752efd6c242e269f602ccb670f2bb830f02b7fe49d2a3d731928c7f582274050f522c8b50222c4314b22ab5a18229251851fa023d41f0a73771d7c32a01d4ff2ce1c1b438f1b1dc58318d4d805184070e317a95b6f16b6e23515b04571158adb0e143b5da00ec402dc0ebf548e0ebca8ea0e57f4910dbdf21108d52b79075999e5051e5418035fbd7002e5abb702c2481801c7f68500aa0637
  | 5, 1 => 0x725c3546704420566de19f216ceade0e6c9a16d86c5c035f6ba611276b2c47666ad4855468bb5cac688a241c674c076d66e5f58666362fdb6614dfd2658b2b1d656add0c6522241f64def3496463efe864465e3663cc947563423d9f61a5d89c618617da6149760c60d431d35f7f3a8d5f3d2a5c5efba03c5dcc7e5f5a78337359b93bec59747ee2592cdbcc5626082c561ec60554ab118154a4541f535fcf6552e3f9e65248904c51fd650a500d02524f55b80e4e36415a4d96e6614d3355134d1d1ca04cacc6784bb2f8984ba459994b1afd104b02c0ea4af46f8a4a52fbee49faa47149bfae354945e47449296e4448ad4f6148266dc048121a9246c38670
  | 5, 2 => 0x9cbb44279cab85389bd87ffd9b93c2f39b428bb099fca0be99fb6c8f99e2d36a997338da98822ed89865b74a96ca5592961cc9cc961b66b4951ef35f93fc2c0f93eadd0b93c5c89292b00b06922c46638fa795aa8f917e218e9f1cb18d92f5768d4890a38cfea4578c8b2a1a8c723fff8bf414a68acc93728a315ea3888616d787f51234877b4873856c97eb854ca9488342cc4d81ffffdb81c4165880983999802827917fd8f69b7f5b3f1a7f3c16697df5e0297d4ef3937d3ee7717d2607297d1f26af7ba4531c7ad639317abbdb1977dbe2ec77560f2f75c6543875baa88b7588c8c575524ac174b473b974428cb373f5bf2573d3c33173acc57572fca1c1
  | 5, 3 => 0xda520337d9fbff7ed7205ce9d59f7933d462962ad3a60959d1e020d8d180cdc3d0828516cfb23987ce3b56fccdd30b49cd779503cd50c9c2ccac4f5dcc80f524cc60a662c6f35477c6934983c5269d26c4b8da69c4a0c969c3da849bc30031dac2ddafa8c140795fc015243abf65b647bf3b11a8be5cfb5abda4e09ebd74277bbc1ef25cbbbd197ebb2c595bb88a1d2eb844940db83d7bbeb7718ed2b6917d1eb59af17db47d3c4bb2b3e8aab2636467b2240810b2039adeb0205decafa6674cae797814ae47984eace3d40babe3461baae021dba874b182a82fa578a7c2edada6779606a65b3e17a56d6423a41f25aca3145748a2f375e4a105a6c09f934a86
  | 5, 4 => 0xffe06636ff620c3efe71a79bfd318c45fcedcba4fbc8b605fbc4324efb925288fb712e52fb629527fac04926fa63d81ef949650af8983f2ef861d401f80978d5f64ff3d1f0d76ae8ecd7ca29ec269c23eba0c866eb1f916bea0030d7e777877ce7475af8e6bdf314e666da9ee588c450e522bda3e4e03c82e4750596e3294761e303399be22c5858e1186e5fe051e93edfd81f7ddecac949ddc30ab2dd428eeddce29449dbc2491bdba62e14db3e62b6db30aebddaae2a22
  | 6, 0 => 0x2a7aedbf2a228f2b29669f09294478dd28dd372528861eaf27f2643f27a80861265289ff2461e7e522e3e63022c1ea3c21d8f9a81ffff9411fa91a111f98cf901ef8cc451de18d2c1d7264441ce1ea491cd2227d1bc975a81bc735f51ab0c4861a94383218faf7bd18e3038f18aca01217c93fbd17c560dd16b9f9d81681da3b16429ce61614856515726f8c1469c2b714678304136a415b12a1c92710cb3edd0cbaa56a0c59556a0ab97b2a0949090108abbd63086af2b30839def5075729ec0745e13706c00d7a058bcba3051f75eb04100b3c03812828035fbd700359c839035496cb02f094880266a00c01bb565601861fb20148db740121d32500a80964
  | 6, 1 => 0x526a302550928200504793f04fccfcbb4dbf3ef44d840f3d4d09bca44ccf50cd4c391492488853ff486d49ca46b13a89462750df46245c4c45bc21a14547f8744504efc84405571843e73a9642d90416425f960941f883bc4128a10e411a6d6e405f43473ffaf6ba3f5187983ec93eba3ec79dee3de7fa163de3765f3db196993d72087d3c811c813c7eb0703beccb623a007a45386f37e23838130d370ae57a367f9d8d34c1f7fc335e6fb23230f3583226301f31dbabbb31ad943a3170adcf313641f830dfe8923001ba9c300091d92ff86d5c2fdd42a12fc63cbe2f1eb1e52f1a570e2e0684432def23482d3ed57c2ccfac942ccd00f02c644db22c142e34
  | 6, 2 => 0x7a9e7fa179e728ea796a2f2277661a6e76dd936c76040ad875c628497597788775238a7e74bf3df174880dd874457430737f6103737d2150734055b67339138f7287966671bea1a9713e0b19711eea4b7040d3fd702ea06a6f9ece846f2fbd546f25f3956f23b3e26e033efa6d274fdc6be0a2c56b660b906b32a6f76b2c47666b2bfbd36abd1e7e6a03fd3465c79ceb63cc9475626f66856183a6f761122f1b60f1c1e960673d885f9e65ed5f3f34f65e7754d55e15f9175db90a945d3d09945bcd0b995ba71a765b3c72ac59c89f8059262f1c58b934d15861e0f757e59c4f57a746e15712849556b28ac1563664b855dec06e5599891a550d8fb552a3f44f
  | 6, 3 => 0xa71359baa665a247a5ebd886a571c605a539fa98a43ef87fa410f5f5a3a55beba2a5b80aa292e4d3a1eafae0a0e08d2aa0af06e99e6725e49ddd3c3a9c758ca49c3cb8b99a0db87698454c3d983e0a169830960d972e9f6796c398309625f2929623b2df95d30e3995955ef295033df792dc942f9276a241922c466391d1582491bd1d7b915cda3d90f341d690e5994c9006956a8f1630258ecc0a898e735b488c2a6dca8bb40f0f8b85ea0d8acc93728ac8cc298abcc2b7896b219186cbb5cc86c5563b8651ec0b8515f814832a56d382984cdd8087d485804169337fa9be377f8334fc7f65a34a7ea060927e08755a7d88dd2a7d10f6f87c3d14807b069f9e
  | 6, 4 => 0xd203c3cbd1b0c232d14afd4ad0986b8ecf466dc2ce4c22bece1358b7cd3aab76cbc5236dcad5706fca59a629ca2979a5c9b7f9b7c89d119ac7fa6f65c7e08c27c69cd3a3c6079af1c59e79d0c4dd3b37c49e6c7cc2e232c1c17a832bc10db773c09a4906c083cdc9bfd80754bf7476febf71cb5abf3e6ac0be3ec6dfbdb229e7bd3421e4bcd30d36b661d0c4b5b1ee75b5735a45b51be5d2b40c7b23b3c9a4e2b38e7608b32bfac9b24de47bb23940e9b1b06f23b1a19ca1b12e6dc7b0172eaeaf982d42af5d323caf0a221fae75a304ae1eeae2adc55538ad4b8b77ad4b3fe4acfc0ee1ab9eab70ab03c4ceaa056afba8bad750a7aa6f2ea782e816a71ef8e2
  | 6, 5 => 0xff2b55e1fefb295dfd61e8e8fd4b9d6cfb9ab4c4fa62c107f8dc96a5f7d13286f64ff3d1f438be35f3ad21a1f3030e16f23fa1fdf17ce3b4f07e661aefc80039ee011f2ded9cd2a0ed12ae8eed04f3cdecff65eceba1ca2aeadf7c97e9e53193e9e231bee896da17e7b25a1fe7910a16e785bdc4e75e3242e7075561e66e7f44e626d507e5c2887ae588c450e548beb9e4db75e5e4be67e3e436206fe2caf34ce2b56897e1b28e97e1a0a9c6e0ad683bdec9b232de5ac6e9ddeb932fdd9c0993dc81292bdc3357dbdbb98e1adaf0a926da84fb5bda230c86d9b0e8f2d8936c8fd8676479d769ff41d73e3770d67afa1bd4e55745d2513601
  | 7, 0 => 0xed2308dfe9329dcbe548beb9e2ffd13bdffc804bdc2cfc87dba312ddd7f2524ad0929f59cde6f350ccdc06c8c8e49a4cc184e75bc043c832bf303b09bdfadab4bbce4bfdb7280600b35d4f2ab2ed5bc3b24de47bb14537a6b142f7f3b022830bad4b8b77acdc628fab8da8d2a5ebd886a0353d28948974368fde83058e5858a38d48edf4884694f080e6e1ff744574305cb37c435b1a3bce59e883ce4f407da94485e41d43a563c34341173642c74d75411a6d6e3f812cf934e38d472dc10e3b27a808611ea06d3c1c4118391c1576e708bc17b4050176d202a311da00e1cd8e00a80964
  | 8, 0 => 0x5e605c4a42c74d751dc256ee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x7b601a37960311e4007b645e300604e053007b604e3
  | 4, 0 => 0x60301b0d40071604e314007a604d0d40076604a05400604d0d054007b79604a40071604e30400807b604a4007b64391d4007b76601d40071614a42400604e310d400604c0d05400714a1f11400604e300d4716031271e5
  | 4, 1 => 0x614a420d400605c4f054007960453140071614a1f4004d30120d4007b764a124007960453040069604e0d4007a74601d400837a6045400604a09054007b604a0940071645c304007d71614a4007b765f4a471605e301e5
  | 4, 2 => 0x7169604e4007b7660464
  | 5, 0 => 0x71605c4730500714a423110500714a302c125007165605c30500716e605e30500715e564a30500857f604a425007b71601f1d50069604a0d09500714a3013125007a71605c4550071605c453050060301d170d500715c301d1250060524a300d5007b71605c475
  | 5, 1 => 0x716052301d50060391d0d065007169605e1d5007160301f1d50071604a302e500837160301d5007a715c4a125007160594a275007160554a305007160391d0550071604a3925500604a300d0350084604a30035007c7a714a125004a3021120d500716e6030135
  | 5, 2 => 0x7b7160504a5007160554a3150071604530275006042301d0d5007b7671604a50071604a1f055004a3020120d5007c7a604a45500716439301d500714a312c125007a716e605c5007160301d1850071605c30195007e604a42315007c604a3001500604a33300d5
  | 5, 3 => 0x847c60301d500786045393050071604d300d571605939301e600714a3f30125007160301d03500604a3a300d500837a71604a5007f7d7b604a5007160453e305007130211d1250071604a312e500605b4a300d50071604a32305007b604a420d500604d31300d5
  | 5, 4 => 0x71644a3930500605e4a300d5007971604a305007671604a3050077714a30125007d715f4a305007169604a09500614a390d055007d71604a0f5007160311d1850071604a30185004a30120d085007c60301d0d5007160593118500604a420d055007a71601d175
  | 5, 5 => 0x604a300d095007c604a0d05500714a3e30125007b605c4a0d50039301d120d500614a39300d500604a30130d50071604531275006042311d0d500714a302712500007b76604a400605c301d0d5007160504a305007160595031500716439311d50071634a42315
  | 5, 6 => 0x77604a453050071605b301d50071604a31185007b7160421d5007c60311d0d5007c604a300d500847c7a604a500716e603027500604a302c0d50000604d300d400605c4a0d055007f7b60391d50084604a302c5007a71604a0350071605c53455007130201d125
  | 5, 7 => 0x71605d584a500614a39310d500714a3127125007a605c4a0d5007b715f4a1f5007160301d1c500605c311d0d500605c4a300d5008571604a1f5007271604a42500716e603e305007971604a315004a39120d055007c60574a305007c62604a305007c7a604a0d5
  | 5, 8 => 0x604a312c0d5007160301d1350084604a312c500604d4a300d5007d714a30125007a714a20125007c7b71601d5007f7b604a1f500837f7b604a500604a310d095007371604a305007d69604a0d500715c45301250071605c493050071605e301d5007a4a39120d5
  | 5, 9 => 0x7160311d1c50071604a301c50071604a30265007f604a390550071605c300e5007a71605b4a5007b71614a3950071604a1f0f50071604a300750071604a420050085604a420d500716039371d500604a420d0c50071604a3016500716e6031275007b71605c1d5
  | 5, 10 => 0x7a71605c1d5008371604530500716f604a4250071605c301d500604f4a3905500604a3f300d5007b71604a2c500605c4f300d50084604a3f30571605c31301e6007c7a71601d50071614a39055006030211d0d5007c7160301d50071604a42055007160302c1d5
  | 5, 11 => 0x604a210d05500604a300d0b50071604a30095007c71604a055007d7169601d5007a71391d125007160524530500604a39220d5007b714a1f125007a71604a1350077604a300d50071614a39305008477604a30500747160301d500604a420f0d5007169605e455
  | 5, 12 => 0x714a301f1250083714a3012500605c4a0d06500716036301d50069604a1f0d5007160584a42500714a3930105006030201d0d500604a3e300d500857160421d5008171604a305007160312c1d50071604a311c50071605c4a0550071604a3126500604a30270d5
  | 5, 13 => 0x7160421d0f5008571605e4a500604a31270d500604a200d05500604a310d0b50071603c301d50071604a310950071603f301d50071301d171250071524a3012571604a42301e60071614a3931500716d605c3050071605c301e5007d7b604a0d50071604a2a215
  | 5, 14 => 0x7f7b604a425007b60391d19500716030271d5007d604a300d500716339301d5007a604a200d500716e6052305004a4230120d500847d604a30500605c45300d50071604a420c500777160301d5007e69604a425007e604a393050083716e603050060301d0d085
  | 5, 15 => 0x7a604a0d08500604a39250d5007d7b71601d5007b604a39025007c4a30120d500714a3930115007169601f1d50071605e4a0f5007b60391d0d50071605c4f30500604a0d0805500714a30120350071603e301d50071604a35305007b71604a27500604a39280d5
  | 5, 16 => 0x847b604a1f5007d60574a315007f7b604739500716031271d500716c605c30500716339311d50071634a393050071604a300b5007f7c7b604a5007169601d185007160514a305005c4a30120d500604a0d05045007b78604a3950060391d0d0550071605b534a5
  | 5, 17 => 0x7169604a185007f60473930500604a390d05500715b4a301250071604530135007d7160301d5007a7160201d5006e605c300d5007142301d125007f7a6045395007a60391d0d5007b604a1f0d5006960421d0d5006039301d0d5007f7b605c4a50071605e45305
  | 5, 18 => 0x71604b4a30500715e4a3012500716960504a50071604a39155007d71604a0550069605e4a0d500604a301f0d50083604a300d50071634a39315007c71301d12500767169604a50071604a310b5008483604a3050062604a39055
  | 6, 0 => 0x7d71604a30500007a71604a205008271604a423160000714a42301250071604a45423060071696042311d6000071605c45305007c71604a302b60071604a30201d600716059454231600007a604a390d5007160594a30206000069604a420d50071604a39302d600006039311d0d50000604a39300d5
  | 6, 1 => 0x604a39300d0a6007160584a39306007c71604a45306007c7169604a306007c71604a302460071604a393105600007b7160391d500714a39302b126007160534a453960071604a39302760071605c4a302b600716968604a426007f604a39312b6007168604a3930600716e605c31306007160453930246
  | 6, 2 => 0x71605c453150000715c4a301250071594a42311260071604a39312d60071605c4a45306007169605c4a3060071605c4a30246007f71604a3021600604a39311d0d60060594a39310d6007169605e4a316008371604a31306006b604a39300d6007160544a39306007571604a3930600007c714a30125
  | 6, 3 => 0x7b7160594a396007169604a4240600007a7160391d50071604a403930600007b71604a1f50000716960421d50071604a39312760000716039301d50071605c4a312b60071605939301d600714a4539301260071604a493930600714a39302412600716031301d1760071604a4542316007d7160594a316
  | 6, 4 => 0x716e603930246007b715f4a39306008671604a39306007c71604a3124600857169604a42600847f604a3930600714a4239301260071604a3f302b6008571604a393060071605c453930600716e604a423060000716e605c30500716e605942316007159564a4231600714a39312b126007b71604a391d6
  | 6, 5 => 0x714a39312412600604f4a39300d600847c604a3130671604a3931301e7007f7b604a39306000071604a390550071604a31300360071604a42300d6007f71604a30206008471604a42306007160544a393160071604a39300e6007f604a39300d600604a39310d0a6007160584a39316007c71604a302c6
  | 6, 6 => 0x7160301d175007167604a3930600007160524a305007a71604a391d60000604a390d065007169604a421d6007c714a39301260071604a39301d600716960594a4260071605939311d6007c716e604a30600716b6039301d6007c604a31300d600007169605e4a5000071604a301f500008371604a305
  | 6, 7 => 0x604a42300d500714a313020126007c7b71604a3060071605c4a300d6007f604a39310d6008471605c4a306007c71604a312c600716e603931246004a393130120d600715c4a3930126007c71604a300d600716e605c4a30600605c4a31300d600847c71604a306007169604a420f60071603938301d6
  | 6, 8 => 0x84604a39302b6007a716b604a3960071605b4a313060000714a3021125007f716039301d60071604a45302160071604a39300a600716e605c39306007b71605c4a3060071604a3e3024600007160584a395007160594a311f600714a3930120d6007f7b604a39316007160574a423160071604a42310d6
  | 6, 9 => 0x604a3934300d60060594a42310d60071604a4439306007c716031301d600007c604a300d50071604a302b2060000847c604a30500716d604a393060071604a39301e60071604a3938306007167604a39316007f7b71604a3960071604a301d17600604a39302b0d6007b714a3930126000071604a30035
  | 6, 10 => 0x716a604a393060071604a313013600004a3930120d5007169604a434260071604a433930600604a4539300d60071605a4a3930600837f71604a3060069604a39300d600604a3930240d60000604a42310d50071605c31301d6007c7b71604a3160071605c4a310d600716039301d1460000605c4a300d5
  | 6, 11 => 0x7f7b604a3950071605942403160000716042301d50084604a39312b60071605c4a30276007f7a71604a396007168604a423160000714a3020125007f7169604a426007f716039311d60071604a4530206007f71604a39306007169604a302060071604a3024206007b71605c4a31600713931301d126
  | 6, 12 => 0x605c4a310d50071604a393014600716039302b1d600827b71604a39600716e604a3021600717069604a426000071605b4a305007170604a3930600007b71604a42500007c604a310d50071604f4a393060071604a312b2060071604a483930600604a4239300d6007b7160594a4260071604a4240306
  | 6, 13 => 0x71605942311d6007d7169604a3160071604a413930600007c7b71604a500716c604a393060071604a3124206000071605e4a305007c604a39300d600847c604a393060071604a30210d60071605e594a30600007c7160301d500837f71604a31600604a3931240d6008471604a3021600716039311d146
  | 6, 14 => 0x7b71604a39246006e604a39300d600007b71605c4a500007139301d125008271604a393060071604539301d6000071604a301350071696039301d60071603930241d600605c4a39300d60071605945393060000716042311d50071604a42301d60071605c4a31276000071605c301d5007169604a42416
  | 6, 15 => 0x604a30210d500007c7160311d500007c71604a3050062604a39300d6008471604a30206007c71604a301d60071604239301d6000071604a302c5007c7160594a3060071656039301d60071604a39311460084604a39300d600716039312b1d600716e604a3020600604a3130200d6008571604a42316
  | 6, 16 => 0x7b71604a47396007b71604a3020600007a71605c4a50071604a42311d6007166604a39306000071605c311d5000071605c4a3050071604a39343060071604a39300160071605c4a301d6007b604a39300d60071605c594a30600847b604a3930600007c7a71604a50071604a30200d60071605e594a316
  | 6, 17 => 0x71604a300d0860071605c39301d600007d7169604a500604a39300d056007c716039301d600007a714a39125007a71604a45396008271604a3931600604a31300d086007169604a454260071604a45393060071604a42310f600714a39301d126007d7b71604a3060071605945393160071594a3930126
  | 6, 18 => 0x7b604a39310d6007f71604a423060071605c594a3160071603130201d60071604a47393060000604a30200d500008571604a42500716e6039301d600716039301d19600603931301d0d6007c71604a311d600716e605939306007159564a39306000071604a312c5007c7160594a316007165604a39306
  | 6, 19 => 0x7b716039301d6000071604a3f30500604a39310d0560071603d39301d60071604a39300260071604a39302c60000716030211d5007d7b71604a3160071604a39302960071604a39302f6007f7160453930600716039301d0d6007166604a393160071604a39302a6007169604a311f60084716039301d6
  | 6, 20 => 0x7a716e604a3960071604a43423160069604a42310d600716039311d1960071604a39301960071604a390d05600007771604a3050071605c5a4a306007a71605c4a3960000604a300d0850071604a3930236007f7c71604a306000071604a420f500604a3b39300d6007871604a39306007c7a71604a396
  | 6, 21 => 0x7a71604a390d60071604a39312f6007169604a420d600716039311d0d600006039301d0d50071604a39300d6007f714a393012600847a71604a3960071604a39312a6007b71604a390560071604a4241306000071604a30275007f71604a42316007c71604a48306007f71605c4a3060071605c4531306
  | 6, 22 => 0x7871604a393160071605b4a45306007b7169604a426007b716039311d6007f604a39302b6007170604a4231600007169604a1f500007b604a390d50071604a39310260071604a39312c60000716030201d5000071604a3e305007160574a39306007162604a393060071604a30211d60071604a3931296
  | 6, 23 => 0x7f604a453930600604a39301d0d60060594a39300d6000071604a312750075716039301d6007f71605c4a31600715c4a31301260071604a39300560000604a390d055007f716e60393060071604a4231146007f7c71604a31600007d7b71604a5007c714a3130126
  | 7, 0 => 0x7169604a4250000716039311d5000071604a393050071604a39301d6007160594a39306716b604a393130700007b71604a3950000716039301d5007169604a423160000604a39310d571604a3931301d7007b71604a39316000071604a302050071603931301d60071604a39310d60000604a39300d5
  | 7, 1 => 0x7160594a423167c71604a393130700007c71604a3050071604a39302b6000071604a42305007f71604a3931600714a39313012671604a4539313070071605c4a31306007c71604a31306007f71604a393060071604a39311d6007160594a3931600716b604a393067f71604a393130700007a71604a395
  | 7, 2 => 0x71604a45393160071604a3931246000071605c4a31500007c71604a31571604a3931300d70071604a42393068471604a39313070071604a39312b6716e604a39313070000714a393012571605c4a39313070071604a4539306007169604a393060071604a3930246000071604a42315000071605c4a305
  | 7, 3 => 0x7b71604a39306000071604a302150071604a39300d6008471604a393060071604a313020600716e604a3930600604a3931300d60071605c4a39306007c71604a39306
  | 8, 0 => 0x71604a393150071604a3930571604a3931306
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x222200002222000000aa000000aa00000000aaaaaaaa00000000aaaa888800000000aaa0aaa000000000aa00aa0000000000a8a8a8a800000000a0a0a0a0000000008a8a8a8a000000008888888800000000222222220000000020202020000000000a0a0a0a0000000000aa00aa000000000000aaaa0000000000002222
  | 1 => 0x20202020202020200aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00a000a000aa00aa000a000a00aa00aa0002000200aa00aa0000000000a800a800a800a800a000a000a000a0008a008a008a008a00220022222222220022002200220022000a000a000a000a0000aaaa0000aaaa0000aaaa000088880000aa880000aa88
  | 2 => 0x2222222222220000222222222220222022222222220022002222222220202020222222220000000022222200222222002222202022222020222200002222222222202220222022202220222020202020220022002222222222002200220022002200220000000000202020202222222220202020202020200a0a0a0a0a0a0a0a
  | 3 => 0xa2a2a2a2a0a0a0a0a2a0a2a0a2a0a2a0a0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0aaaaaaaaa0a0a0a0aaa0aaa0a0a0a0a0a0a0a0a088aa88aa88aa88aa88aa88aa8888888888a888a888a888a8888a888a888a888a88888888aaaaaaaa88888888a8a8a8a8888888888a8a8a8a88888888888888882222222222222222
  | 4 => 0xaa00aa00aaaaaaaaaa00aa00aaa8aaa8aa00aa00aaa0aaa0aa00aa00aa20aa20aa00aa00aa0aaa0aaa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000aa00aa0088008800aa00aa0002000200aa00aa0000000000aa00a000aa00a000aa008800aa008800a8a8a8a8a8a8a8a8a8a8a8a800000000a800a800a800a800
  | 5 => 0xaaaa000088880000aaa8aaa8aaa8aaa8aaa8aaa8a8a8a8a8aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0aaa0aaa000000000aa88aa88aa88aa88aa88aa8888888888aa88aa8800000000aa880000aa880000aa22aa22aa20aa20aa22aa22aa00aa00aa22aa2222222222aa20aa20aa20aa20aa20aa2020202020aa02aa02aa02aa02
  | 6 => 0xaaaaaa88aaaa8888aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa0000000000aaaaa0a0aaaaa0a0aaaaa0a000000000aaaa8888aaaa8888aaaa888800000000aaaa2222aaaa0000aaaa2200aaaa2200aaaa00aaaaaa00aaaaaa00aaaaaa0000aaaa0022aaaa0022aaaa0000aaaaaaaaaaaa0000aaaa2222aaaa0000aaaa0000
  | 7 => 0xaaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa22222222aaaaaaaa22202220aaaaaaaa22002200aaaaaaaa20202020aaaaaaaa02020202aaaaaaaa00aa00aaaaaaaaaa00a000a0aaaaaaaa000a000aaaaaaaaa00002222aaaaaaaa00000000aaaaaa88aaaaaa88
  | 8 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa20aa20aaaaaaaaaa02aa02
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3904b24c31258008462c633061690065c021f74c00c00044a09f230b64804725c6f3ffff00da70d5a1dfbfcf7c94dfbdc6f34db300da70d5a1d39ccf1c94df988671008300da70d0208184410094429006500083001a70900000844000140090c671458300da70d4a093844b049447908221000300d820c02081800100844210c6f3ffff00da70d5a1dfbfcf7c94dfbdc671458300da70d4a093844b049447900082ba7c00000001014c3b847800982d0000000000000000000000000000000044d2fffc00025015815e3fce7c109dadc0a3ff7c00c00045a1df3b8f7c80df2dc671f7cf00da70d4a09fa74b649447b50000b24c00000000000c230060000025
  | 1 => 0x2186ba7c00040009474c7b947940986dc6f3ffff00da70d5a1dfbfcf7c94dfbdc0a3ff7c00c00045a1df3b8f7c80df2d8021000000c0004020810001008042004082ff7c00000005815e3b8e7c009d2d0082ba7c00000001014c3b847800982d00000000000000000000000000000000c021450000c00044a093000b048047008021000000c000402081000100804200c0a3ff7c00c00045a1df3b8f7c80df2d0082ba7c00000001014c3b847800982d0082ba7c00000001014c3b847800982d4082ff7c00000005815e3b8e7c009d2dff7df7cffffffffefebfe77be7ff67f7ff7d4583fffffffefeb3c47b87ff67d2ff7d4583fffffffefeb3c47b87ff67d2
  | 2 => 0x3986083031258009476058b419699848390400003125800846204030016900403904000031258008462040300169004039040000312580084620403001690040390400003125800846204030016900403986083031258009476058b4196998481882083031218001016018a4182998080082ba7c00000001014c3b847800982d39040000312580084620403001690040390400003125800846204030016900403986ba7c31258009476c7bb47969986d39040000312580084620403001690040390400003125800846204030016900401882ba7c31218001016c3ba47829982d1800000031218000002000200029000065defffc0a06593dd75e7fdeff509def
  | 3 => 0xbb250003f5fda6ca6ea1c03101ef6250bb250003f5fda6ca6ea1c03101ef6250daa3ff7ff5f9a6c7a9ffbbaf7cafff3d9a210003f5f9a6c228a1802100af6210def3fffff5fbf6d7a9ffbfef7cbfffbd9e710083f5fbf6d228a1846100bf62909a210003f5f9a6c228a1802100af6210c6fbffffceda7ff7b9dfbfcffe96ffbfc6794583ceda7ff6b893844b86966792c6794583ceda7ff6b893844b86966792c6fbffffceda7ff7b9dfbfcffe96ffbfc6fbffffceda7ff7b9dfbfcffe96ffbfc6794583ceda7ff6b893844b86966792c6fbffffceda7ff7b9dfbfcffe96ffbfc6794583ceda7ff6b893844b869667923986ba7c31258009476c7bb47969986d
  | 4 => 0xffffffffffffffffffffffffffffffffff7d4583fffffffefeb3c47b87ff67d2bf7d0083fffffffa7ea1c47183ff62d23f5c0083ff3fffba5e20c470837f20d27fdeffffff3fffbfdf7efffeff7fbdff3f5c0083ff3fffba5e20c470837f20d2390c0000ff258f2a5e204030836b20423b0c0003ff3dafaa5e20c030836f20523f5c0083ff3fffba5e20c470837f20d2390c0000ff258f2a5e204030836b2042390c0000ff258f2a5e204030836b20421a000003f539a68208208020002f201006580083ce1a7fb21800844082162092de794583fffbfff6b8b3846b86bf679218080000ff218f2218200020822b20021e580083ff3bffb218208460823f2092
  | 5 => 0xff7d4583fffffffefeb3c47b87ff67d2ff7d4583fffffffefeb3c47b87ff67d2bf7d0083fffffffa7ea1c47183ff62d2bb2d0003fffdafea7ea1c03183ef6252390c0000ff258f2a5e204030836b2042ff7d4583fffffffefeb3c47b87ff67d2ff7d4583fffffffefeb3c47b87ff67d2390c0000ff258f2a5e204030836b2042000000000000000000000000000000003f5c0083ff3fffba5e20c470837f20d23f5c0083ff3fffba5e20c470837f20d2398eba7cff258f2b5f6c7bb4fb6bb86f3f5c0083ff3fffba5e20c470837f20d2390c0000ff258f2a5e204030836b20423fdebaffff3fffbb5f6cfff4fb7fb8ff
  | 6 => 0xffff4db3fffffffffff3dcff9fffffda3fde08b3ff3fffbb5f60dcf49b7fb8da398e0830ff258f2b5f6058b49b6bb84a390c0000ff258f2a5e204030836b20429aa30833f5f9a6c329e198a518affa1818000000f521860208200020002b2000c6fb4db3ceda7ff7b9d39ccf9e96ff9a00080000ce000f2218000000820220023986083031258009476058b4196998483986083031258009476058b419699848c0a3ff7c00c00045a1df3b8f7c80df2d008208300000000101401884180098080082ba7c00000001014c3b847800982dc6f3ffff00da70d5a1dfbfcf7c94dfbd0082ba7c00000001014c3b847800982d00820830000000010140188418009808
  | 7 => 0x3f5c0083ff3fffba5e20c470837f20d23f5c0083ff3fffba5e20c470837f20d2ff7d4583fffffffefeb3c47b87ff67d2bb2d0003fffdafea7ea1c03183ef6252ff7d4583fffffffefeb3c47b87ff67d2398eba7cff258f2b5f6c7bb4fb6bb86f390c0000ff258f2a5e204030836b2042390c0000ff258f2a5e204030836b2042390c0000ff258f2a5e204030836b2042398eba7cff258f2b5f6c7bb4fb6bb86ff9afff7cffe58f6fffff7bbfffebff6fb92d0000ffe58f6a7ea1403183eb6242798eff7cff258f2fdf7e7bbeff6bbd6f390cb24cff258f2a5e2c6330e36b2067390c0000ff258f2a5e204030836b2042ffff4db3fffffffffff3dcff9fffffda
  | 8 => 0x3fde08b3ff3fffbb5f60dcf49b7fb8daffff4db3fffffffffff3dcff9fffffda398e0830ff258f2b5f6058b49b6bb84abf7d0083fffffffa7ea1c47183ff62d2ff7d4583fffffffefeb3c47b87ff67d23f5c0083ff3fffba5e20c470837f20d23fdebaffff3fffbb5f6cfff4fb7fb8ff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x40800003bf844005a358000021fc002560802001d9a41881c192200022ca06210442420f365a605eb368078b59b4599d0442420c005a205a1020078b580059980442420f361a604eb368078b19b458950042420a2612600e32680589093408940442420d14586052b328068b58a451990442420514086042a328068310a450110402400e225a001e1040050b5910499c0402400c005800121000040b58004198004002033602604ca368038001b418050040020114006040a328028000a410010000000a2252001c104001084910098c040000051048005081000202508051090000000336004004a348000001b400050000000336004004a348000001b40005
  | 1 => 0x10022b03010d0454090001508864edfae36ffffefafff7ff378f7ffedfbdedb8a165d9ec9af1c597320676cad729edb8a165d9ac9ae1c597320636cad621e9b8a160c9e49ab144973004664a8728e9b8a160c9a49aa144973004264a8620e9b8a160c9a49aa144973004264a8620edb8a165d0ec9af0c1833206768a57096da8a12590ac8ac081031202308a5201ac18216449681ab1449720065642c72841e08203bf86e04da77c138021fc982541a08001998480418514120020c890218010004049401031449420044640852860802003ffa45885e3da200023fe062560802000c9a4188140922000224a0620200020026620588462ca200003360604
  | 2 => 0x43e09a008987a1490c341b902049986043e09a03bf87e14daf7c1b9021fd986543e09a02af87e10d2e7c1990217d886443e09a019d85e141af3c1a9020ed906143a09800898581010c1418102049806003609a022603e14c2e6c1b900135984443e09a019487e148af2c1b9020ad984103609a033603e14caf6c1b9001b5984543e09a03b687e14cab681b9021bd184543e09a019485e140ab281a9020ad104102401a033603614cab680b9001b5184502401a022603610c2a680990013508440200180000010100080008100001004043e08a03b686e04cab68139021bd180543e08a019484e040ab28129020ad10019010145a6b53153d54d4694c4f508dee
  | 3 => 0x6feffba59dadebc3af3f9eb3b0eff2716feffba7b6afebceab6b9fb3b1bf7a55efffebe5ddecfaf3efbfb6b7f6eff739efffebe5ddacfae3efbfb6b7b6eff6316fefebafb6feeadebb6b97bbf9bf7b9d6fefebafb6beeacebb6b97bbb9bf7a956fefeba594aceac2ab2b96b3b0af7211fdbfe5fdd9fc9ef3d597f66ffecaf7bbfdbfe5fcc9fc9eb35497f46ffe4ae7bafdbfe5fdd0fc9ef2d183f66ffe8a779bbc1f65fc49781eb35497e46fde42e7babc5f67ff767a7efef3ebe7efdfb67f9fbc5f67fd54787ef2f3abe6efdea6779bbc1f65fe627a1ebe50c3e56fdf126f9ebc1f65fc40781eb25083e46fde02679a43e09a03bf87e14daf7c1b9021fd9865
  | 4 => 0x16475e9f365b655ebb68cffbd9b579df16475e9f365b655ebb68cffbd9b579df16475e9f361b654ebb68cffb99b578d712475e9b3613654ebb68cff989b538d712475e9a2653651e3a68cdf9c93529de12475e9a2613650e3a68cdf9893528d612475e980013250a1820cdf9880128d212475e90040165022a28ccf18025205212075c98001105021800cc79880120d212051c922203050c0840c9708111284612051c90000105000800c8708001204212475e980413650a3a28cdf9882528d212475e980013250a1820cdf9880128d2ffffeffdd4fcfef2fbabf6fffeaf779bfbbdadf0c0a49ea04883f074a60b260212474e98041064023a28c4f988252092
  | 5 => 0x9f3fddfc005987321c05dc7fdc01e1dafffffffff6fffffefbebffffffbf7fdffffffffdd4fdfff2fbabfefffeaf77db7fefffbfb6bfefcebb6bdffbb9bf7ad77fefffb594adefc2ab2bdef3b0af72537badbdb080a58f800803d870a00b2242be5f7ffe667b7fbe7aebedffdf376fdebe1f7dfc40791fb25883ec7fde0367daba1d3df040211fa04883e874860326429e5f5ffc005b273a1821cdffdc0169da53e7de9bbf97e54fbf7cdff9a9fdb8f753e7de9aaf97e50f3e7cddf9a97da8f653e59e93bf87e54daf7cdbf0a1fdb86753e7de9bb697e54ebb68dff9a9bd38d753e59e919485e540ab28daf0a0ad304312475e9a2f13650f3e7ccdf98975a8f6
  | 6 => 0xbf7ffffc407bbffa5ca7ffffde03ffda9f7fdffe265be77e3e6ddfffdd35f9de9f7fdffc005ba77a1c25dfffdc01f9da9b3d9df0000187200c05d8748401a042fffffffd94ffeffabf2fdffffcaffbdbfbbdbdf080a58fa00c07d874a40ba242bf7ffffc407bbffa5ca7ffffde03ffdabb3dbdf040219fa04c87f8748603a642dfffdffc89dfa77b1c35dffffc49f9fa9f7fdffe265be77e3e6ddfffdd35f9defffffffdd9ffbffbddb7fffffecbfffbfffffffcc9ffbffb5cb7fffffe4bfffadfffdffd99dfa77b9d35dffffcc9f9fb9f7fdfff365be77ebf6ddfffddb5f9df9f7fdfff365be77ebf6ddfffddb5f9df9f7fdffc005ba77a1c25dfffdc01f9da
  | 7 => 0xfbfffffaefb7ffaf7efffdfdaf7faef6fbfffff8c9b7bfab5cb7fdfdae4baef2fffffffdddfdfff3ffbffefffeeff7fbfffffff5ddadffe3efbffef7b6eff673ffbffdfcc9fd9fb35c97fc7ffe4be7fafbfdbff3ffa7ffedeffffbf4a7ffbe67fbfdbff3ffa7ffedeffffbf4a7ffbe67fbfdbff2efa7ffad6efff9f4a77fae66fbfdbff1dda5ffe1efbffaf4a6efb663fbbdbdf2eba79fad4cd7f974a75bae66ffbdbdf5d9ed9ff1cd97fa76f6cbf76bffbdbdf5d9ad9fe1cd97fa76b6cbf663fbbdbdf0c9e59fb14c97f874e64ba76afbbdbdf3ffa5dfa5efdff874a7ffa667fbbdbdf0c9a59fa14c97f874a64ba662bf7ffffe667bfffe7eefffffdf37ffde
  | 8 => 0xfffffffeefffffff7effffffff7ffffefffffffcc9ffbffb5cb7fffffe4bfffafffffffcc9ffbffb5cb7fffffe4bfffaffffffffffbfffefffffffffbffffef7fffffffeefffffbf7efffdffff7feffefbfffffbffb7ffeffffffffdafffbef7fbfffffaefb7ffaf7efffdfdaf7faef6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288280000014408000000a202000000510000000010828000000840c00000042040000002101000000108000000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x688080000034400000001420a000000a1030000005081000000284040000014200000000910500000048818000002440800000122020000006105000000308180000018408000000c2020000006100
  | 2 => 0x2608080000124418000009220a00000491030000024881000001244040000024204000001110200000070828000003840c000001c204000000e101000000708000000034414000001a206000000d102
  | 3 => 0x4029028000201480800001a22040000091102000004808100000234414000011a206000008d10200000468808000023041400001182000000051102000002688280000134408000009a202000004c103
  | 4 => 0x14069008000a018808000500c402000280520500014029010000a008814000500440400028022010000c0890100006034804000300440a00018022020000c0110080002134814000109240a0000849202
  | 5 => 0x1c029028000e014808000700440a00038022020001c011008000d134814000689a40200034492050001a029028000d01480800050a2404000284d20500014249028000a1248080005022404000280d205
  | 6 => 0x222490100011014808000801c40a000400e2010001c289010000e134814000709240a00038492020001c089010000e034814000701a402000380a2050001c051010000e028804000700c4040003806201
  | 7 => 0x28091010001214480800090924040004811202000240710100012034814000901a402000480a202000240310100012014814000900a404000480220200022461028001113481400088984020004449205
  | 8 => 0x11a069008008c124814002a9204040015411202000a80910100054028808002a004404001440d205000a20110100050008814000b0a240400058492020002c0890100016014808000a9204040005449202
  | 9 => 0x45002124c15322a02460400454492020022a0410100115014808008a8044040034451202001a208901000d1008814006880440200244112020012024901000900348040046892404002340d205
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 135 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 135 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 135 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 135 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 135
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
  | 4 => 11
  | 5 => 510
  | 6 => 712
  | 7 => 73
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb8c3073e0de06ccd60b44f8bf01c8f2a368ba1da24132549910a48a7ce284e1660d73a66149760c33247280
  | 5, 0 => 0x1b2c7a611afb1b131ab2b0a01a4af934196dddf318ecb41e1838964217e93e44175d4123174afabc172b615d16fba3fc16cf92701681da3b162c7d321597cc6214f3dc5814ef13d9149346b013a287aa1317487e12be7d6812a1c9271202def4118420a910ffe6c0105a9b0d0f54c1920f5205d40ebdddd30ea039350e6801c10e5ce0680dca10190d8ce7870ca179ff0b8350890a550d6b0a40ea32090477df08db4df20870d8fe07bfaaf807b84c660745e13706de0c9306b8a04005c2a39005993fac057b40930541c70e050176d204cbaca00499bf66042fe8ec02fa92830266a00c0197527c01861fb2017b9b010121d32500a8096400794b5700589975
  | 5, 1 => 0x4025ab363fa20d073e5d40203e2b605a3de7fa163db196993cd8a8fe3cd592de3b9345ad3b1b036d399dffa0397a9c01386f37e237f5443a36b6d458365ac60d365204d135fc81b03475bd3b3442da063436f02c335a89ff33426a44321ae910321084e03149544630524035302dc0f92ffeb08e2f5ea9dd2de611952dc10e3b2d3ed57c2d3c29d82c16031f2a5d11b12a5863632a55b7bf29669f0928dd372528ab575f28861eaf284e58cf281d87b827a8086126f7d27926df549726d19aa225dc76e722def00c215bb2652109cff720cd90e420b884c01f6ef5aa1ef8cc451ec105321e7eba8c1e5b56ed1e04f0cb1de18d2c1dc572251c7147481c411839
  | 5, 2 => 0x5f80496b5f6e37c15f00c1415e70f7fa5e605c4a5e254f8a5ddfd2bc5db6d3555d9567a15d8a4ce95d3d09945c37cbdf5b8736285b14ca535a42694159c89f80597c8534594aa56e592bf8ae5928ac035906cc0356b28ac1566ebc7b565ea8da557316945571cfea5514450154e809d65428c6cd540df30653dd1aae535235b9526a30255118ee884ec6553b4dfdc9e54c7d67bd4b1df5a24a39e02f48d7e45148d538ad48be5685486475e44836ca5a47d439254768c76b46b9037745f81afb45dfddd445a5d13e4504efc844c260464485e41d4464e917446077ad43e73a9643b6968d43a563c3439f5eba4341173642c74d75425f9609417585bc41241fd6
  | 5, 3 => 0x807b88db804169337f8334fc7f65a34a7d1cb5cc7c2c17957b28c5ca7b0336ab7b02b4147ad6ebe77a9e7fa17a0a06cf79c5cb4f796a2f2278d6186978837c3f7879fad377fad96177c054c7768f719f763093417561ae55751b5bb374c5eaa174c52834742a0ed1742611177377ba4e721c216771f99f3571b7d4da713e0b19703d62f4700555a66e033efa6d6575436cb9afe46cb1fd5d6c38339c6c098afb6b64e814697b83f3695f95066845d54d6845cd20669bcfbf667bdcd5654183f864549e08641a4caa63dba00a63d591db62d5a3b2623350e561fd70b861f1e2be61e2cb84619129d06183a6f760ff22e860ac4edb609dfe9d602434dc5ffdf7ec
  | 5, 4 => 0xa17ef0d7a0961ed89eb981879e570ff09dd4d7319d340e649c5f90629c31b69a9bda78089ae3c8879abac6f79a21fb3c9932b2c4991c206498fc17da98f0800798454c3d983e0a16973d61f19733891296c39830969c4580967d733b96480ade95033df7948974369421bcca93b9aee1920d1a8091ab31e79130875c908aa1318fc42d028f9676f18f8ecdfa8f45d44a8ecc0a898cd719ee8c0f65128b48b2558b1a4ba78a20af2b8938429f8907d17987d1427187bd4ca486fdf6e986c5563b867708bd84f96c0384f21533847eda1a842332f1841082258337cadc8214c95081cf3eb081c3acd281bd58f681adeea78195e875810fca3580da92cd8098a7c5
  | 5, 5 => 0xc331b597c2e232c1c2ac688fc210a4dbc184e75bc17a832bc146918dc136c8c3c04d58d0bf3e6ac0be5b5f54bddb441bbd21f825b9fd858eb9d715d2b90d197db8ab30e4b661d0c4b4de931db48abc3ab3d718ebb35d4f2ab2f597beb26d42d8b25ca705b165cf9cb0978a9db022830bb007d076afea07c1afb68c24af5ed767af0a221faed8f3f5ae7dfbcbaddbf387add7706eadc55538adb1ac9cad4b8b77ab5c3eabab4d04b7aad658a8aa8d527caa65195ea92c044ba9053997a8e19f78a8d1f062a7aa6f2ea798a6c2a78d237ba71359baa6fcffd6a665a247a5ebd886a5a713e5a584211aa5665d5da563f293a3a55beba38ffc27a2cf8e6da1964dd1
  | 5, 6 => 0xe0a8c210df765c04deda8838de9940afde944ba1de7b4196dcf7f93cdcd98834dcb366a7dc439203dc413f4ddc022bf0dbdcd4a4da84fb5bd96d2395d90d3650d8d41c15d8936c8fd7adf5ded64100dbd62c3039d4dbf284d4a278ffd3d68a93d3909addd36f58dad368bbdcd35cc0d2d25b4474d22a8bf3d219a8acd1b0c232d0ba3691d023cb0fd01a5e29cfd1ef5fcee0a2afcebf7df4ce9ab61fce399798ce1358b7cdbd16e5cd9ca9b3cd710638ccfede71cc7b138fcc417a13cb831696cb4f9af9ca56efd5ca1286e9c8e49a4cc7961dd5c7738212c7488c76c50fb33bc3dd4d2fc3d520edc3b036b0c38d2d55c37c4245c35bfc82c35b4946c34014af
  | 5, 7 => 0xff936b8cff73d35dfd4b9d6cfd1ddb17fc9a0f2dfaa9613ffa91c9a6f881c24df775e379f75b57f0f68b2458f687db7ef669d01ff61e0a30f5e0a1acf514dbcff42c7b64f4070653f34704b3f23fa1fdf1086b2af01936b1effba4ffeffb3798ef8ad8a4ef21a51eef03181ceef63525ee597e36edf3dd5bedea1587edda5b4fed49d107ecff65eceba1ca2aeb4b485ceb348156ea5570bfe9e231bee9ac678ce9a8b839e958dcace9329dcbe90e7408e8e9d897e896da17e7fb862ae7da88e8e7a3652be790d3bee770bf4ee76183aee5fe43a7e5d53069e50a1d92e371253fe30c90e7e2b562e9e212998be1b28e97e184e51ee0bfabfb
  | 6, 0 => 0x1733c399161d34e91567655114f951bf1488f89114532e5f144249d31415524113fb094513d9649e133da0ea128f6029127c11cc12209ca510ffe6c00fd1cd0a0fc7576e0fa056d80ee6d7140e828a870e35f2bb0e08c0c60d9072be0d6675210d5c29bc0d07cf870cf3a73a0ca959da0bbf7b1b0b7fb2c00b7671b90b610f0e0b34f81d0b05e8ff0a40ea3209cd8cf80922086908bc17b408ae6219080ef6500750bf77071d16b406a16a4d0644876a057b4093050176d204cbaca00461a88204461f20042fe8ec03e7dec1034b68f4033a3362033084c7032a18eb031ecc9903075e6703051eb402a311da0207b85401c190ad00e1cd8e007484ba0053d424
  | 6, 1 => 0x2e286efe2dc10e3b2d65399e2c6c535e2c112d9b2bee9d052bd8573a2ac4668f29cf019029c2f1c129b4790b28b42a9828626e1927004b5e26ce06f2269ef7d425b5be7b2433fd1f23f70f5e23a80525237e884622f038c122def00c2254c61a21db395b2102bb2820b884c0209a85a7206719e31fdf2df51ef2d70e1eeda5a01ee66b231ed342371ea06d3c1e9e2d891e560b8a1dc256ee1d635d721d5a9f821d54652b1ce668d01ce027611c4118391c22ad2b1bece2f91b3bd6431b0a423d1ac464b61ab2b0a01aa1fe6b1a73c4bc1a2e581b1a2ae01d1a1417d41a0900a3198f529718de7fd818cd6549189a3e2c1899dac9187f7b0417f097da17505a46
  | 6, 2 => 0x43a563c34341173642c74d75418ad45e414ecd50413fc3a1402d3174402756813f901e333f812cf93f4d614d3e7cf5053c9bc9fd3b4ef7923b1f3e553b16dd5b3af3f3df39ef1a5f39cb130b39a4ffbb398ef6d03982a43f397a9c01392e2dc338fc6c4738793636386b31523762847d376044ca370370a336d4e5183657362f364bbf753649d35b3647d8203625a13c35ab41053535f1b834c3a8f93466741e34334d0133ecaa5d3370e08c33624e9232cabe58325308ad324517e2321ae91031eca80a31b643be3166d44d310b7e6131007426302207663013dd893013216c3002d18c2fdb58a82fae61162fa83da52f3497552ef7833e2ed6afbf2e7431cc
  | 6, 3 => 0x5bfc0a7b5b1a3bce5aea966d5a7e3e755a624d8f5a3b2bc259efe06859e883ce597c8534594aa56e58ed7a72581a2b565806ae2b57b087fc57ae484957a29d0d568d02b455aa05825559af8f5465389b53acd3d35395d2f053361d50529c7f785222b5b75218ac6251f0450451c6c121517149e550cf008d505b06d1505536cc5006ee184f09ef614d85b6df4d00a6584cc2fe3c4c78f7674b9ac9714b7651764b511a354b4dad634ab7c0ba4ab365e34a9092134a4bf8824a0d40a149b5c22b499f93184988321d48d7e45147aa3c704787abda4771660f46fb374246a08d7e465d7564459f6b664559777344e2449444de0b534485e41d43fb7cee43e0d4be
  | 6, 4 => 0x79123c6878d61869788cfec8782f17dd76fdefaf758192a37561ae55754527b674868947747de076745243a674143c1973faefcc733babe272ab936a717dedee7177cf4371671bde712d4bd76fabb69b6f847daf6f45e2a86ee4062c6ea3d9356e6c1cc36dfb363f6dbbc48c6d5fcff66cfa1fa46c5312286bd5c71f6a4d700669c7140269685380691d1e12688ad35b688a3d3268585d6c680cf8b6670c69d266ea290a66e6bc38665ef116659b8b5f654ed1006427af616406589f632424f762944617624a495e61f3f2dc61bd6b21619cd0cf60f2864860e10749609dfe9d604d2d63602434dc5fcae7875f79e3935e605c4a5d23e3335cb37c435c960908
  | 6, 5 => 0x8ce44db58cd719ee8cc65aac8bc7af3f8b44c5708b2efdee8b26cbe78ad911fb8acafbaf8abf026a8abe93088a7d15018a2f38948a052b9889d3fd6e89b3b41c89944514891a7b53884694f087e3d06786cd5e7986c50aa886842d2885aed11e858e803f8568af1784bba1e4847eda1a846f6653843ddcc68423e23083f16c4183aececb83aa186f83705b76830b8f1382a578a7820e6333816a6466810e0af680f6be1680e6e1ff7fa8f1d87ef4d6ef7ed1ce987ea29c0a7ea065647e5da2a07df14e3e7d8d01b17d6ba9d67d1cb5cc7d1337f07cb5191f7cab3df07c8ad0be7c004c5d7be63c387bbeec067bbd43b17b63f65c7a1063aa79af07ec79521969
  | 6, 6 => 0xa6221f03a54cc2f1a54624b9a5043066a4fd219ea2beeb03a2666d4ea21d3bfda2175d8da1f3d3d0a1278f14a03e3f5aa0353d28a0123b65a00875289fca990a9f47dda09f096a4b9ea49de89e70e85f9e570ff09e315bb29d47a5419d340e649d0b5f2d9c3ef86c9bda78089bb9e4259b8077c69b42cd0c9a9ff76c9a3baadf9a396f679a2c7ba799f6b17599c1e11e99b8d5579904b8ab98aa05cd9757fadb9711356e969fae7396480ade963088219511331b94ab4b3d9489743694260d9d938e593592ccc8b69296fe8492592266914353ba90de368b909a08e590211cad9016ef4b8fde83058f366ef18e5858a38e0d218a8dad1bac8d002ab38cff7acd
  | 6, 7 => 0xba7d9c8aba50e7aaba4c63f3b972d15cb8a46e02b80318beb6ccb8f3b64952e2b5e17f13b5a6c74bb5740d08b551e42cb474111cb43b6578b40170e8b3e66350b3d718ebb3a9ab50b3865fefb379c1ddb35d4f2ab303ce4eb3018e9bb2c7ae3cb26322e5b25ca705b242da40b1c996f6b1bf0167b1bcc1b4b16c1d0eb142f7f3b0b79841b0b3b319b0aa41f0b089604db022830baed8f3f5adf2313badcd5d76ad708393acdc628fac7c10cfac3317baac1cbb81abb94df9abaaaa8fab971284ab5b6ac1ab3ea533aae83006aa705a73aa65195eaa532f17aa29fbcfaa0c6a1da9e4dd97a90e6230a8d7f0dda74d1de4a726afa5a6640a84a63990bba62b413f
  | 6, 8 => 0xcf12d0b2cef65dffced55eb1cdf99201cde6f350cddbe915cd497df8ccde467bccdc06c8ccb10e7bcc4cc1eecc295f8acbe97cb5cbb03d83cb7ce87dcb3b01d1cb27158acaf64111ca7e8583ca51d533c9cab8d8c9a2e4d6c9666c4bc9099268c8e49a4cc8e44eb9c7cd2bd6c7525ccec737ba45c726bd4dc6f47996c6813edbc63921c7c622081ec6096948c46cc1d0c453e625c42da744c31bf6ebc2ec1310c2b7ebd6c2ac688fc2a04a1ac1c89ab0c184e75bc16a5f03c10ad4dac0eed1b1bfaa04cabeeb1cd1be57f9d8be2bf3a8bdde3017bd0d0edfbcad9810bc799bffbc6a417cbbce4bfdbbcd7566bbab4a3abb8c601fbb63a7dfbb318079bad974ce
  | 6, 9 => 0xe742831fe715f752e6cea380e5f2b4fee5ec7d4fe3dde789e3799afce2ffd13be2b562e9e240eab0e1bb16f3e12f9ec4e0ccdc33e0c2b027e037c301e0377b51e01a7f64dffc804bdf4ef348de7b4196de50faabde5086e2de4e472fdd9ce3dadd61a985dd0b12d5dca6c648dc2cfc87dba312dddb0d85d3db0ada2fdadca214dac949dedaa9aa4dda842ba6d94b38bcd8cd30b9d86c1c0bd7f2524ad71d044bd67283a3d5e572c8d59fe7abd56c3f30d5607754d50be031d42c5e91d3ca75f8d331b349d2dc9b6ed22305c2d1ba208dd191bb70d17a8de8d10d1bddd10c691ad0e0578ed0929f59d042ea23d0427f7fcfd324c8cfbbb7efcf42ba25cf1f6ec4
  | 6, 10 => 0xfd0681f5fd00cbf4fce66c2ffcc8ad99fc65eb08fc578905fc467710fbd0d1d6fbb74b71fa182429f9b07d08f902818cf8d1b1b8f8ba1f8af7f39b6af7c60b5cf7529ceff6c08722f6a705aff642b922f5bc1b5bf5adba19f4401a24f42c7b64f400734ef39eb955f38b611ff2e97bb2f21408f0f1f763e9f1cd664cf16ec0b2f0f98629f0626f1aeffb3798efe6a3ebefdd62e4eee19f87ee9d1c86ee9adcd3ee75aa43ee2e5671edbc1497ed88f994ed532f62ed49d107ed2308dfed155344ec3f0664ec317a63ec2bae2eebfaf039ebb7b0a2eb8407dfeb6c339deb085b78eaf13473ea6e6d86e9ac678ce958dcace9329dcbe8c899ade79775f2e7828b8a
  | 6, 11 => 0xff62b837fed32564fe98e010fe91d148fe713ccbfe6ff1cefe4e776cfde0d6f0
  | 7, 0 => 0xe128ae5cdee2e83adac949ded9773eecd6ca8f4ed0c3f8dacef65dffccde467bcbd2f82dc8eca28ac81e1258c58f9f87c42da744bdde3017bb318079b55aeff3a6ce01a6a4b38a28a3e7ac03a08aa9009f4327449a2b448299c1e11e98d9399098ac46c5962c89f28c40411f8c3e016c891a7b5383aa186f7d1337f07b3046a1758192a374bcea976f847daf6bee45a1641584cc5ea521e85e605c4a580e4169505536cc4f85b9324b414c7a4acda62a392e2dc33647d82033ecaa5d2fa83da52f7273732f3497552b50404529a1cf9b209a85a71f80ed961dc256ee1a7c367213d9649e1161fe360ee7b3d60e08c0c60aa3471e0a2fa0ce04cbaca003e7dec1
  | 7, 1 => 0xfe98e010f7c60b5cf5c8ef61f38b611feed46e17ec2bae2ee903ca3fe76c0702e485b15f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x791f2e9d089e799d9e5b2e
  | 5, 0 => 0x1170086c1e715892260426541a4200704c2306041f9551050108795b5f0c7a004219172d4273001e5830130c1e19690a4c4e3344896c0c0323245f5a7874301e
  | 5, 1 => 0x72071313700a595b04572468830c24904c88000b8815626b57040f0b46665b284141005370701021214c700849721917429a03590c5e48930f60535b41799529
  | 5, 2 => 0x1070a0a020a1c1376260a6619234d48829c080310810a50011e5b23230f581e234306355a1f00912d452e213f086c08430c434f995d19080156001b097f3342
  | 5, 3 => 0xa6e7e987a10085d199403211085070b0c2117431a001c0c23000a5f72645d2608751e5b11081f4a0b102623720a080b245b4388005404950142080a8a0827
  | 5, 4 => 0x8230a67410022278d009e5b0a4c0a0c6f4a11080a0117004b3e23436523610c8f018e130c7b074811190724010b1d7d4306457f2c0a50100623216a4808015d
  | 5, 5 => 0x1d5b242634570a04101e90700b08064610721700635c6d21840b950e110008300c087065885222409e414108802e7a39231e4a605b0a55877206001e1e047208
  | 5, 6 => 0x301795f0a770c2e0a1e085808087660215b0a0000465a13211e0a0a2113421e48000a105b1e0a50438e040005070a9b010f762b100a730a080f08650a600f57
  | 5, 7 => 0x43570c710879900801690a000b01436d8b7a038c41576a4748100c002e5f660a1e767c2e900c431142978921030c0a031e0f080a5b0f3f0c033f060c8826
  | 6, 0 => 0x4081e084311001000080a07000a083a96000f1d230b002400073f00001005040a00000024282300110f030011080110410300065b2d27110000100023293a08
  | 6, 1 => 0x728230f1e0a0b0823080a080c06030041080a008604030a0b1e0f12082d06111f240f0042090b230d1f002908010a0b04081f08000122050007430a0f330301
  | 6, 2 => 0xf1b095b2d008601030045361e00080a5d33080f00192d0f0500042d04102d41013100489510191124080c24170408330a0195061e11080f3300100800420319
  | 6, 3 => 0x45163300110b080803031e060000005d27000b10080b481000312d0c0f100f0b080c1f0f0b223a3a0c080622330b190a2f0f2d1e03055b000800081f0b000c00
  | 6, 4 => 0x5d03410008321a0a1e192f1f04270422275d424300011e1f0c43000c000b08050c172d43080a221e0c0119080f000600242d4a33860104110c083f0002241b00
  | 6, 5 => 0xb2733061106079508270f1e000c085d11080c0a23060b0841952200480011310a085b0b1e23080b001e0808964a1e080f1d45330b003604040c23010f110622
  | 6, 6 => 0x12721370810230500002d48004a1a1903240508222a06000022030896180f1d0608010b0c142423080300000a27002d0008011e00334a2f193c0f0b4500270b
  | 6, 7 => 0x8170a0a0007220008270b0c860f00001d230b1e0b000004080300001d0424000a4a031f0e081e104200961d0f0b0a08000b0a4303001f241f1000240a010122
  | 6, 8 => 0x1e253f223b001d20000f1d225d180a08011f0b0b000010332b0600050422002f0407110a2208241f0b240b23340a27001108101d080a0c2708000b1d1f190b0c
  | 6, 9 => 0x30806000f1d0b001e070b0000420419080b240500000b230f1d0b231818080e10011d241108000c0300080b0d1f00080a235b00010b110108450600002305
  | 6, 10 => 0xb3f4205000a0333080848220f430a38060000100308482404082b4a24005b0705081f100b0018040308235b24030023081134080a3f000a000f112208104127
  | 6, 11 => 0x81f3d08950b0308
  | 7, 0 => 0x1000100050005050b00000800000b050b01000801000b00050b000008080b00010b00000808020b000101000f00080801000005010000000800080b08000100
  | 7, 1 => 0x505000108010b0500
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_204 roots_204 7 s ws hint
  | 2 => checkCutEntry dom_205 roots_205 8 s ws hint
  | 3 => checkCutEntry dom_228 roots_228 6 s ws hint
  | 4 => checkCutEntry dom_249 roots_249 5 s ws hint
  | 5 => checkCutEntry dom_263 roots_263 7 s ws hint
  | 6 => checkCutEntry dom_270 roots_270 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_273 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_204 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_249 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_263 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_270 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_273 goalM u ys) : RunD dom_273 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_273 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 302 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 302 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288))))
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
private theorem z6_360 : ∀ i, 360 ≤ i → i < 382 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 22 360 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 382 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168))) (range_split (range_split (range_split z6_192 z6_216) (range_split z6_240 z6_264)) (range_split (range_split z6_288 z6_312) (range_split z6_336 z6_360))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 57 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 57 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_273.map (· &&& dom_273)).sublists.all
  (rootCheck dom_273 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_273 roots_273 goal_273 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_273

theorem low_273 : Lower dom_273 roots_273 goal_273 9 := S_273.noCircuit

def dom_274 : Nat := 0xffffffffffffffff
def goal_274 : Nat := 0xffff55fffefc3230
def roots_274 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_274 : Lower dom_274 roots_274 goal_274 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_273

def target (x : Fin 6 → Bool) : Bool := (18446557156715803184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_274.testBit r.val = true →
    roots_274.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_274.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_274, Avail mask256 roots_274 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_274 hfan 0 roots_274 roots_274 rfl hsup0
  set out := (execN C.gates roots_274).getD C.output 0
  have hout : out &&& dom_274 = goal_274 &&& dom_274 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_274.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_274 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_274 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_274).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_274)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_274).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_274 &&& mask256 = dom_274 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_274 = goal_274 &&& dom_274 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_274, hd63, hout]
  have hncT : ¬ IsConst dom_274 goal_274 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_274 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_274 roots_274 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_274, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_274 roots_274 0 roots_274 from rfl) hwsD
  have hL := low_274 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126783__k10_aux

theorem PEqualNP.Outside.V_meta_126783__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446557156715803184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446557156715803184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126783__k10_aux.upper, PEqualNP.Outside.V_meta_126783__k10_aux.lower⟩
