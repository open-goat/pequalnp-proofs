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
namespace PEqualNP.Outside.V_meta_126731__k10_aux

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

def dom_145 : Nat := 0x222200002222
def goal_145 : Nat := 0x220000002020
def roots_145 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_145
def pairsG : List (Nat × Nat) := [(1, 5), (9, 41), (37, 45), (33, 41), (9, 13), (37, 5), (9, 45), (1, 41), (1, 13), (33, 45), (9, 5), (37, 41), (37, 13), (33, 5), (1, 45), (33, 13)]
def r1sG : List Nat := [0x1, 0x9, 0x25, 0x21, 0x9, 0x25, 0x9, 0x1, 0x1, 0x21, 0x9, 0x25, 0x25, 0x21, 0x1, 0x21]
def r2sG : List Nat := [0x5, 0x29, 0x2d, 0x29, 0xd, 0x5, 0x2d, 0x29, 0xd, 0x2d, 0x5, 0x29, 0xd, 0x5, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525050505]
def goalM : Nat := goal_145 &&& dom_145
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe244b03d5814e13e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000022000000220080800000808020200000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba2c04521824e7db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4acedbdef775088a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_145 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_145 goalM u ys) : RunD dom_145 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_145 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_145.map (· &&& dom_145)).sublists.all
  (rootCheck dom_145 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_145 roots_145 goal_145 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_145

theorem low_145 : Lower dom_145 roots_145 goal_145 4 := S_145.noCircuit

def dom_234 : Nat := 0xa0a00000a0a0
def goal_234 : Nat := 0x20000000a0a0
def roots_234 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_234
def pairsG : List (Nat × Nat) := [(37, 45), (39, 7), (37, 5), (47, 45), (47, 15), (37, 13), (39, 45), (39, 15), (37, 7), (47, 7), (47, 13), (39, 5), (37, 15), (39, 13), (47, 5)]
def r1sG : List Nat := [0x25, 0x27, 0x25, 0x2f, 0x2f, 0x25, 0x27, 0x27, 0x25, 0x2f, 0x2f, 0x27, 0x25, 0x27, 0x2f]
def r2sG : List Nat := [0x2d, 0x7, 0x5, 0x2d, 0xf, 0xd, 0x2d, 0xf, 0x7, 0x7, 0xd, 0x5, 0xf, 0xd, 0x5]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525050505, 0x272727050505, 0x2f2f2f050505]
def goalM : Nat := goal_234 &&& dom_234
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaabd8aad
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000a0000000a000808000008080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe30c6eda
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x125a7c9392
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_234 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_234 goalM u ys) : RunD dom_234 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_234 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_260 : Nat := 0xaa000000aa00
def goal_260 : Nat := 0x22000000a000
def roots_260 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_260
def pairsG : List (Nat × Nat) := [(11, 15), (9, 41), (9, 13), (43, 41), (47, 45), (47, 15), (9, 45), (9, 15), (43, 45), (43, 15), (11, 41), (11, 13), (47, 13), (47, 41), (11, 45), (43, 13)]
def r1sG : List Nat := [0xb, 0x9, 0x9, 0x2b, 0x2f, 0x2f, 0x9, 0x9, 0x2b, 0x2b, 0xb, 0xb, 0x2f, 0x2f, 0xb, 0x2b]
def r2sG : List Nat := [0xf, 0x29, 0xd, 0x29, 0x2d, 0xf, 0x2d, 0xf, 0x2d, 0xf, 0x29, 0xd, 0xd, 0x29, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2f2f2f0d0d0d, 0x2f2f2f0f0f0f, 0x2b2b2b292929]
def goalM : Nat := goal_260 &&& dom_260
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x71c6f560561f9e3a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a0000000a000880000008800220000002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb3383030ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x655adbf502a1fd5e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_260 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_260 goalM u ys) : RunD dom_260 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_260 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_271 : Nat := 0xaaaa0000aaaa
def goal_271 : Nat := 0x22000000a0a0
def roots_271 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_271 : Lower dom_271 roots_271 goal_271 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 41, 43)] (by decide +kernel) (by decide +kernel) low_145

def dom_274 : Nat := 0xaaaa0000aaaa
def goal_274 : Nat := 0x22000000a0a0
def roots_274 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_274
def pairsG : List (Nat × Nat) := [(1, 5), (11, 15), (9, 41), (37, 45), (3, 7), (33, 41), (9, 13), (43, 41), (39, 7), (37, 5), (47, 45), (47, 15), (3, 15), (9, 45), (1, 41), (9, 15), (1, 7), (1, 13), (33, 45), (9, 5), (35, 41), (43, 45), (3, 5), (37, 41), (43, 15), (11, 41), (37, 13), (11, 13), (35, 7), (39, 45), (11, 7), (33, 5), (39, 15), (37, 7), (47, 7), (47, 13), (47, 41), (39, 5), (1, 45), (1, 15), (33, 13), (37, 15), (35, 45), (11, 45), (35, 15), (33, 7), (3, 41), (9, 7), (3, 13), (35, 5), (11, 5), (39, 13), (39, 41), (43, 7), (43, 13), (47, 5), (3, 45), (33, 15), (35, 13), (43, 5)]
def r1sG : List Nat := [0x1, 0xb, 0x9, 0x25, 0x3, 0x21, 0x9, 0x2b, 0x27, 0x25, 0x2f, 0x2f, 0x3, 0x9, 0x1, 0x9, 0x1, 0x1, 0x21, 0x9, 0x23, 0x2b, 0x3, 0x25, 0x2b, 0xb, 0x25, 0xb, 0x23, 0x27, 0xb, 0x21, 0x27, 0x25, 0x2f, 0x2f, 0x2f, 0x27, 0x1, 0x1, 0x21, 0x25, 0x23, 0xb, 0x23, 0x21, 0x3, 0x9, 0x3, 0x23, 0xb, 0x27, 0x27, 0x2b, 0x2b, 0x2f, 0x3, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x5, 0xf, 0x29, 0x2d, 0x7, 0x29, 0xd, 0x29, 0x7, 0x5, 0x2d, 0xf, 0xf, 0x2d, 0x29, 0xf, 0x7, 0xd, 0x2d, 0x5, 0x29, 0x2d, 0x5, 0x29, 0xf, 0x29, 0xd, 0xd, 0x7, 0x2d, 0x7, 0x5, 0xf, 0x7, 0x7, 0xd, 0x29, 0x5, 0x2d, 0xf, 0xd, 0xf, 0x2d, 0x2d, 0xf, 0x7, 0x29, 0x7, 0xd, 0x5, 0x5, 0xd, 0x29, 0x7, 0xd, 0x5, 0x2d, 0xf, 0xd, 0x5]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x252525050505, 0x272727050505, 0x2f2f2f050505]
def goalM : Nat := goal_274 &&& dom_274
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8a726ab546e7effb
  | 5, 0 => 0xf9dfd4ec
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8884ad14
  | 5, 0 => 0xb114
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa00000000aa000000aa00aa0000000000a0a00000a0a088880000888800000000aaaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefa373fb5b40fa88e4881c4b28acc68e0001c01200c80098023f24800f08dff5c3d7b701d92105c8c04a4bf057
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1104c5022b464ac7595fd92fb6fcee1104c5022b464acfefbfeffd6fbf5b220b28751019912eefb3afdd4b9b53
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 3, 0 => 0xeafc4c80
  | 4, 0 => 0xf9dfd4ecde9b015fbe6668f65d570920426b9e373e2b4cb2226f943f1315c1f3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2
  | 4, 0 => 0xd480
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_145 roots_145 4 s ws hint
  | 1 => checkCutEntry dom_234 roots_234 4 s ws hint
  | 2 => checkCutEntry dom_260 roots_260 4 s ws hint
  | 3 => checkCutEntry dom_271 roots_271 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_274 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_234 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_260 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_271 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_274 goalM u ys) : RunD dom_274 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_274 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_274.map (· &&& dom_274)).sublists.all
  (rootCheck dom_274 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_274 roots_274 goal_274 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_274

theorem low_274 : Lower dom_274 roots_274 goal_274 6 := S_274.noCircuit

def dom_329 : Nat := 0x303000000000
def goal_329 : Nat := 0x201000000000
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00]
namespace S_329
def pairsG : List (Nat × Nat) := [(44, 45), (37, 45), (44, 36), (37, 36)]
def r1sG : List Nat := [0x2c, 0x25, 0x2c, 0x25]
def r2sG : List Nat := [0x2d, 0x2d, 0x24, 0x24]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x252525242424, 0x2c2c2c242424]
def goalM : Nat := goal_329 &&& dom_329
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcd0449248051c8997ee62c99
  | 3, 0 => 0xcd0449248051c89919b6c9af
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000020200000000040400000000003000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_329 == dom_329) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_329.map (· &&& dom_329)).sublists.all
  (rootCheck dom_329 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_329 roots_329 goal_329 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_329

theorem low_329 : Lower dom_329 roots_329 goal_329 4 := S_329.noCircuit

def dom_330 : Nat := 0x303000003030
def goal_330 : Nat := 0x201000003030
def roots_330 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_330 : Lower dom_330 roots_330 goal_330 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_329

def dom_368 : Nat := 0x330000003300
def goal_368 : Nat := 0x220000003000
def roots_368 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_368
def pairsG : List (Nat × Nat) := [(9, 41), (44, 45), (8, 12), (9, 13), (40, 41), (44, 12), (9, 45), (8, 13), (8, 41), (40, 45), (40, 12), (44, 41), (44, 13), (9, 12), (8, 45), (40, 13)]
def r1sG : List Nat := [0x9, 0x2c, 0x8, 0x9, 0x28, 0x2c, 0x9, 0x8, 0x8, 0x28, 0x28, 0x2c, 0x2c, 0x9, 0x8, 0x28]
def r2sG : List Nat := [0x29, 0x2d, 0xc, 0xd, 0x29, 0xc, 0x2d, 0xd, 0x29, 0x2d, 0xc, 0x29, 0xd, 0xc, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c0c0c0c]
def goalM : Nat := goal_368 &&& dom_368
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2124574b114e007e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000030000000300088000000880110000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9e3218222049dfb6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b53f6eedbdb2424
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_368 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_368 goalM u ys) : RunD dom_368 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_368 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_368.map (· &&& dom_368)).sublists.all
  (rootCheck dom_368 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_368 roots_368 goal_368 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_368

theorem low_368 : Lower dom_368 roots_368 goal_368 4 := S_368.noCircuit

def dom_376 : Nat := 0x333300003333
def goal_376 : Nat := 0x221000003030
def roots_376 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_376 : Lower dom_376 roots_376 goal_376 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 0, 4)] (by decide +kernel) (by decide +kernel) low_330

def dom_379 : Nat := 0x333300000000
def goal_379 : Nat := 0x221000000000
def roots_379 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_379 : Lower dom_379 roots_379 goal_379 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000000000, 32, 36)] (by decide +kernel) (by decide +kernel) low_329

def dom_380 : Nat := 0x333300003333
def goal_380 : Nat := 0x221000003030
def roots_380 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_380
def pairsG : List (Nat × Nat) := [(1, 5), (9, 41), (44, 45), (8, 12), (37, 45), (33, 41), (0, 4), (32, 36), (9, 13), (40, 41), (44, 36), (37, 5), (37, 36), (44, 12), (0, 36), (9, 45), (0, 5), (8, 13), (1, 41), (0, 12), (32, 41), (8, 41), (40, 45), (1, 13), (33, 45), (32, 4), (9, 5), (8, 4), (37, 41), (40, 12), (44, 41), (37, 13), (44, 13), (9, 12), (40, 36), (33, 5), (1, 4), (33, 36), (37, 4), (44, 4), (1, 45), (0, 41), (0, 13), (32, 45), (8, 45), (33, 13), (1, 36), (40, 13), (32, 12), (1, 12), (8, 5), (8, 36), (32, 5), (33, 4), (40, 4), (44, 5), (37, 12), (9, 4), (0, 45), (32, 13), (9, 36), (33, 12), (40, 5)]
def r1sG : List Nat := [0x1, 0x9, 0x2c, 0x8, 0x25, 0x21, 0x0, 0x20, 0x9, 0x28, 0x2c, 0x25, 0x25, 0x2c, 0x0, 0x9, 0x0, 0x8, 0x1, 0x0, 0x20, 0x8, 0x28, 0x1, 0x21, 0x20, 0x9, 0x8, 0x25, 0x28, 0x2c, 0x25, 0x2c, 0x9, 0x28, 0x21, 0x1, 0x21, 0x25, 0x2c, 0x1, 0x0, 0x0, 0x20, 0x8, 0x21, 0x1, 0x28, 0x20, 0x1, 0x8, 0x8, 0x20, 0x21, 0x28, 0x2c, 0x25, 0x9, 0x0, 0x20, 0x9, 0x21, 0x28]
def r2sG : List Nat := [0x5, 0x29, 0x2d, 0xc, 0x2d, 0x29, 0x4, 0x24, 0xd, 0x29, 0x24, 0x5, 0x24, 0xc, 0x24, 0x2d, 0x5, 0xd, 0x29, 0xc, 0x29, 0x29, 0x2d, 0xd, 0x2d, 0x4, 0x5, 0x4, 0x29, 0xc, 0x29, 0xd, 0xd, 0xc, 0x24, 0x5, 0x4, 0x24, 0x4, 0x4, 0x2d, 0x29, 0xd, 0x2d, 0x2d, 0xd, 0x24, 0xd, 0xc, 0xc, 0x5, 0x24, 0x5, 0x4, 0x4, 0x5, 0xc, 0x4, 0x2d, 0xd, 0x24, 0xc, 0x5]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x252525040404, 0x2c2c2c040404, 0x252525050505]
def goalM : Nat := goal_380 &&& dom_380
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 25
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1871a5cd
  | 4, 0 => 0xcf876035c0c5ba2dae2374b696742cca8961bc5088b011e5879732f28591173c7306571c4c6290014663738c1e68b3fd14ddd97d11a15054
  | 5, 0 => 0xb229b2e9a20a56d696742cca95ca5265954423808e8b8b8f8173d69a80b37b3d6fd065af6f268b4a69b9c7fc5d45a58f5c9bcb2a4c9d5b233725e3e0350f260234654b9d305e920d2a37d866274d96a826df25df0c975c110a97c34300ff183f003b5ec4
  | 6, 0 => 0x90d2d75080b37b3d8009a0d8111e7452
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x5e483
  | 4, 0 => 0x945a24cc8e14ccda24cc8e24ac9ed4ce2484cb881491c404c9c824710404a4a0d4cc8e34a49a74cb4824
  | 5, 0 => 0xac9c202e6b2715419710499ab8825cd64e4ae64e689419934499ac9a25cd64c5ae6b27297349384b9ac9675066b232665170973272c4b5939605
  | 5, 1 => 0x19ac9cc5cc9cc12833238933591c4b9b56475cd6506ae692839419938480938404
  | 6, 0 => 0x66b27203327093359384b9ac9cb5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000222200002222888800000002200000022008080000080820200000000080000000800113300001133444400004445111000000000ccc00000ccc3030000030300cc0000cccc0330000003300cc0000000000000003333
  | 1 => 0xcccc0000000332200003322cc880000000331100003311cc000000cc0330000000000c8c80000c0c303000003030c0c00000000300000003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x100010280004808cc8985ea561264cd090103448800c181200000204008102020000812000302004000102400060400000000000000006dfffffdfbff7efd99bb3d0ad4f6cd992346221589409a13fbfffbf5fffedfdfe7fff3e2fffc3eb7e7efef53f7fb3f6b4cdbde24e7563c5498943449880c58160e57120cafc14b
  | 1 => 0x34f8d476f9a81f5a73eef1fffde6bf3fc3c141dbe2807c697b767a1db9ef9f3a9664843b631538740c0808560402604434041d3a2007868060003074000f0500c00060e8001e0a0080008140002404
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8003200028100293252fc2757de2cdc2000d8028ba411b0c00bf01d1f6833699297a130b87122a10006400050200506005e80c0e1408a73ff40fe2e097cc966d681ec5410e990402100900001520297e217e2f1aaf718000020050340222f7ffc9ff5d16fb934bf103f038057304804201200002a406bf7a4dbae8b2949
  | 1 => 0xa042d9228ba6b5b6d97bf0bf5ffab3f08003600a2e9046cfdafffdfeffbdff9681df81f8ff519f04001b0051748236fffffffffffffffffffff7febf2ff774a042c9200a06a4a2d03bd03a1caa11c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8c1030e1030a1040a103061030610102104021010000400003000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 26 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 0 = true)
def wireS (i : Nat) := if i < 26 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 26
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
  | 4 => 25
  | 5 => 38
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb18778ae9a21f31290d2d7508bd349dd835455ae80b37b3d7fefc1c26fd065af6d6501a2623316385f60b3655d45a58f59605b4756a50f45489046ee43b2aaef3816cd203708a55a350f2602242c10742155cb591fa7d7911bc82dc60c975c110a9ec30b
  | 5, 0 => 0xd7c0bb43d470f40fc20009b6be028676b77acba7b6c20b1ca75b6f9490d2d7508c23bb30885852968009a0d87fefc1c27f8371f37c045f1d6f5bcf956d6501a26be951bd660518ca636a5d8e5f3c73825be5ae9c5bc9f5aa5044673d489e111045af261940250b2a387eb4fd3816cd203776e2bf376cf2bb358fca06246ecb7c231f993321b631321ab71f56111e74520eae19ef0d5ee7a6
  | 6, 0 => 0x5044673d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6a3009ba82a74564c1aa65164
  | 5, 0 => 0x40111734a242a41050a1212472454a0511101
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_145 roots_145 4 s ws hint
  | 1 => checkCutEntry dom_330 roots_330 5 s ws hint
  | 2 => checkCutEntry dom_368 roots_368 4 s ws hint
  | 3 => checkCutEntry dom_376 roots_376 6 s ws hint
  | 4 => checkCutEntry dom_379 roots_379 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_380 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_330 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_368 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_379 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_380 == dom_380) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_380 goalM u ys) : RunD dom_380 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_380 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_380.map (· &&& dom_380)).sublists.all
  (rootCheck dom_380 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_380 roots_380 goal_380 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_380

theorem low_380 : Lower dom_380 roots_380 goal_380 7 := S_380.noCircuit

def dom_524 : Nat := 0xf0000000f000
def goal_524 : Nat := 0x20000000f000
def roots_524 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_524
def pairsG : List (Nat × Nat) := [(44, 45), (46, 14), (47, 45), (47, 15), (44, 12), (44, 14), (46, 45), (44, 13), (46, 15), (46, 12), (47, 13), (47, 14), (44, 15), (46, 13), (47, 12)]
def r1sG : List Nat := [0x2c, 0x2e, 0x2f, 0x2f, 0x2c, 0x2c, 0x2e, 0x2c, 0x2e, 0x2e, 0x2f, 0x2f, 0x2c, 0x2e, 0x2f]
def r2sG : List Nat := [0x2d, 0xe, 0x2d, 0xf, 0xc, 0xe, 0x2d, 0xd, 0xf, 0xc, 0xd, 0xe, 0xf, 0xd, 0xc]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2c2c2c0c0c0c, 0x2e2e2e0c0c0c, 0x2f2f2f0c0c0c]
def goalM : Nat := goal_524 &&& dom_524
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63d5f245
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000c0000000c000a0000000a000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff7a74c0c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x114c9535cd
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_524 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_524 goalM u ys) : RunD dom_524 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_524 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_524.map (· &&& dom_524)).sublists.all
  (rootCheck dom_524 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_524 roots_524 goal_524 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_524

theorem low_524 : Lower dom_524 roots_524 goal_524 4 := S_524.noCircuit

def dom_545 : Nat := 0xf0f000000000
def goal_545 : Nat := 0x205000000000
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_545 : Lower dom_545 roots_545 goal_545 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c000000000, 45, 47)] (by decide +kernel) (by decide +kernel) low_329

def dom_546 : Nat := 0xf0f000000000
def goal_546 : Nat := 0x205000000000
def roots_546 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_546
def pairsG : List (Nat × Nat) := [(44, 45), (37, 45), (44, 36), (37, 36), (47, 45), (39, 38), (46, 38), (37, 38), (44, 38), (46, 45), (39, 45), (46, 36), (39, 36), (47, 38), (47, 36)]
def r1sG : List Nat := [0x2c, 0x25, 0x2c, 0x25, 0x2f, 0x27, 0x2e, 0x25, 0x2c, 0x2e, 0x27, 0x2e, 0x27, 0x2f, 0x2f]
def r2sG : List Nat := [0x2d, 0x2d, 0x24, 0x24, 0x2d, 0x26, 0x26, 0x26, 0x26, 0x2d, 0x2d, 0x24, 0x24, 0x26, 0x24]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525242424, 0x272727242424, 0x2c2c2c242424]
def goalM : Nat := goal_546 &&& dom_546
def NN : Nat → Nat
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbfdefac4836ba57b1d5f86620cbb6c07
  | 4, 0 => 0x9cfc66c580ab700b69bfc087694c8347
  | 5, 0 => 0x501ff582
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xd59f88e107a93
  | 4, 0 => 0x1a13d184d1a4fa34
  | 5, 0 => 0x1a33
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0a000000000f00000000000d0d000000000c0c000000000a0a000000000a0000000000050500000000000f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad57fbafe70e97580405a294aa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc26184fcf621e00c26184fcf679ec
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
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
def CN : Nat → Nat
  | 3 => 6
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9b57a9d486525b4e501ff5824cd466fb194db8a109c81074
  | 4, 0 => 0xda043d8899af5b668964f0d7501ff5821f82dfa41d10940f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7b
  | 4, 0 => 0x10
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 1 => checkCutEntry dom_545 roots_545 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_546 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_546 == dom_546) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_546 goalM u ys) : RunD dom_546 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_546 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
def RootG (s : Nat) := ((roots_546.map (· &&& dom_546)).sublists.all
  (rootCheck dom_546 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_546 roots_546 goal_546 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_546

theorem low_546 : Lower dom_546 roots_546 goal_546 6 := S_546.noCircuit

def dom_547 : Nat := 0xf0f00000f0f0
def goal_547 : Nat := 0x20500000f0f0
def roots_547 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_547 : Lower dom_547 roots_547 goal_547 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_546

def dom_595 : Nat := 0xff000000ff00
def goal_595 : Nat := 0x22000000f000
def roots_595 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_595 : Lower dom_595 roots_595 goal_595 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 40, 41)] (by decide +kernel) (by decide +kernel) low_260

def dom_598 : Nat := 0xff000000ff00
def goal_598 : Nat := 0x22000000f000
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_598
def pairsG : List (Nat × Nat) := [(11, 15), (10, 14), (9, 41), (44, 45), (8, 12), (9, 13), (40, 41), (43, 41), (46, 14), (47, 45), (47, 15), (44, 12), (9, 45), (8, 13), (9, 15), (10, 15), (8, 41), (40, 45), (8, 14), (42, 14), (43, 45), (42, 41), (44, 14), (11, 14), (43, 15), (11, 41), (40, 12), (44, 41), (46, 45), (10, 12), (11, 13), (44, 13), (9, 12), (46, 15), (46, 12), (47, 13), (47, 41), (47, 14), (8, 15), (8, 45), (44, 15), (9, 14), (42, 45), (10, 41), (40, 13), (42, 15), (11, 45), (40, 14), (10, 13), (43, 14), (46, 13), (46, 41), (42, 12), (43, 13), (11, 12), (47, 12), (10, 45), (40, 15), (42, 13), (43, 12)]
def r1sG : List Nat := [0xb, 0xa, 0x9, 0x2c, 0x8, 0x9, 0x28, 0x2b, 0x2e, 0x2f, 0x2f, 0x2c, 0x9, 0x8, 0x9, 0xa, 0x8, 0x28, 0x8, 0x2a, 0x2b, 0x2a, 0x2c, 0xb, 0x2b, 0xb, 0x28, 0x2c, 0x2e, 0xa, 0xb, 0x2c, 0x9, 0x2e, 0x2e, 0x2f, 0x2f, 0x2f, 0x8, 0x8, 0x2c, 0x9, 0x2a, 0xa, 0x28, 0x2a, 0xb, 0x28, 0xa, 0x2b, 0x2e, 0x2e, 0x2a, 0x2b, 0xb, 0x2f, 0xa, 0x28, 0x2a, 0x2b]
def r2sG : List Nat := [0xf, 0xe, 0x29, 0x2d, 0xc, 0xd, 0x29, 0x29, 0xe, 0x2d, 0xf, 0xc, 0x2d, 0xd, 0xf, 0xf, 0x29, 0x2d, 0xe, 0xe, 0x2d, 0x29, 0xe, 0xe, 0xf, 0x29, 0xc, 0x29, 0x2d, 0xc, 0xd, 0xd, 0xc, 0xf, 0xc, 0xd, 0x29, 0xe, 0xf, 0x2d, 0xf, 0xe, 0x2d, 0x29, 0xd, 0xf, 0x2d, 0xe, 0xd, 0xe, 0xd, 0x29, 0xc, 0xd, 0xc, 0xc, 0x2d, 0xf, 0xd, 0xc]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x2c2c2c0c0c0c, 0x2e2e2e0c0c0c, 0x2f2f2f0c0c0c]
def goalM : Nat := goal_598 &&& dom_598
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82c1c30041ce13d1
  | 5, 0 => 0xf4c5f8c2
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8d04b194
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff0000000000f0000000f000cc000000cc00aa000000aa00aa000000000000000000ff00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xebeb53e9d7a0fc808c013e98400f08dff6c3e73b887838e24239439056a58a20038011006801414ac16285f037
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1084c901a3312ccff7f7eff5deff3b202a36201ccc50372d7ddadb33f6ed1084c901a3312ccef7b36fe5cced33
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 3, 0 => 0x530b7c17
  | 4, 0 => 0xf4c5f8c2f0eaf5fad7e8a2b1a1414657749a8e6148545e8f3900f3a21590afd5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0xc4a4
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_260 roots_260 4 s ws hint
  | 1 => checkCutEntry dom_368 roots_368 4 s ws hint
  | 2 => checkCutEntry dom_524 roots_524 4 s ws hint
  | 3 => checkCutEntry dom_595 roots_595 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_598 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_260 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_368 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_524 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_595 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_598 goalM u ys) : RunD dom_598 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_598 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_598.map (· &&& dom_598)).sublists.all
  (rootCheck dom_598 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_598 roots_598 goal_598 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_598

theorem low_598 : Lower dom_598 roots_598 goal_598 6 := S_598.noCircuit

def dom_615 : Nat := 0xffff0000ffff
def goal_615 : Nat := 0x22500000f0f0
def roots_615 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_615 : Lower dom_615 roots_615 goal_615 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 41, 43)] (by decide +kernel) (by decide +kernel) low_380

def dom_619 : Nat := 0xffff00000000
def goal_619 : Nat := 0x225000000000
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_619 : Lower dom_619 roots_619 goal_619 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 32, 36)] (by decide +kernel) (by decide +kernel) low_546

def dom_620 : Nat := 0xffff0000ffff
def goal_620 : Nat := 0x22500000f0f0
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_620
def pairsG : List (Nat × Nat) := [(1, 5), (11, 15), (10, 14), (9, 41), (44, 45), (8, 12), (2, 6), (34, 38), (37, 45), (3, 7), (33, 41), (0, 4), (32, 36), (9, 13), (40, 41), (43, 41), (39, 7), (44, 36), (37, 5), (37, 36), (46, 14), (47, 45), (39, 38), (46, 38), (47, 15), (44, 12), (0, 36), (3, 15), (9, 45), (0, 5), (8, 13), (2, 14), (1, 41), (9, 15), (2, 38), (0, 6), (10, 15), (1, 7), (32, 38), (0, 12), (2, 7), (32, 41), (8, 41), (40, 45), (8, 14), (1, 13), (33, 45), (32, 4), (42, 14), (9, 5), (3, 6), (37, 38), (34, 36), (8, 4), (35, 41), (44, 38), (43, 45), (42, 41), (3, 5), (34, 6), (44, 14), (11, 14), (35, 38), (37, 41), (10, 6), (42, 38), (43, 15), (11, 41), (40, 12), (44, 41), (46, 45), (10, 12), (37, 13), (11, 13), (44, 13), (35, 7), (9, 12), (39, 45), (46, 15), (2, 4), (11, 7), (40, 36), (33, 5), (39, 15), (37, 7), (1, 4), (33, 36), (46, 12), (47, 7), (47, 13), (47, 41), (46, 36), (37, 4), (39, 5), (47, 14), (44, 4), (39, 36), (46, 6), (47, 38), (39, 6), (1, 45), (0, 14), (0, 41), (1, 15), (2, 15), (0, 38), (0, 7), (8, 15), (0, 13), (32, 45), (8, 45), (34, 14), (44, 15), (9, 14), (42, 45), (10, 41), (33, 13), (1, 36), (2, 5), (3, 38), (37, 15), (35, 45), (2, 36), (40, 13), (34, 41), (10, 38), (42, 15), (3, 14)]
def r1sG : List Nat := [0x1, 0xb, 0xa, 0x9, 0x2c, 0x8, 0x2, 0x22, 0x25, 0x3, 0x21, 0x0, 0x20, 0x9, 0x28, 0x2b, 0x27, 0x2c, 0x25, 0x25, 0x2e, 0x2f, 0x27, 0x2e, 0x2f, 0x2c, 0x0, 0x3, 0x9, 0x0, 0x8, 0x2, 0x1, 0x9, 0x2, 0x0, 0xa, 0x1, 0x20, 0x0, 0x2, 0x20, 0x8, 0x28, 0x8, 0x1, 0x21, 0x20, 0x2a, 0x9, 0x3, 0x25, 0x22, 0x8, 0x23, 0x2c, 0x2b, 0x2a, 0x3, 0x22, 0x2c, 0xb, 0x23, 0x25, 0xa, 0x2a, 0x2b, 0xb, 0x28, 0x2c, 0x2e, 0xa, 0x25, 0xb, 0x2c, 0x23, 0x9, 0x27, 0x2e, 0x2, 0xb, 0x28, 0x21, 0x27, 0x25, 0x1, 0x21, 0x2e, 0x2f, 0x2f, 0x2f, 0x2e, 0x25, 0x27, 0x2f, 0x2c, 0x27, 0x2e, 0x2f, 0x27, 0x1, 0x0, 0x0, 0x1, 0x2, 0x0, 0x0, 0x8, 0x0, 0x20, 0x8, 0x22, 0x2c, 0x9, 0x2a, 0xa, 0x21, 0x1, 0x2, 0x3, 0x25, 0x23, 0x2, 0x28, 0x22, 0xa, 0x2a, 0x3]
def r2sG : List Nat := [0x5, 0xf, 0xe, 0x29, 0x2d, 0xc, 0x6, 0x26, 0x2d, 0x7, 0x29, 0x4, 0x24, 0xd, 0x29, 0x29, 0x7, 0x24, 0x5, 0x24, 0xe, 0x2d, 0x26, 0x26, 0xf, 0xc, 0x24, 0xf, 0x2d, 0x5, 0xd, 0xe, 0x29, 0xf, 0x26, 0x6, 0xf, 0x7, 0x26, 0xc, 0x7, 0x29, 0x29, 0x2d, 0xe, 0xd, 0x2d, 0x4, 0xe, 0x5, 0x6, 0x26, 0x24, 0x4, 0x29, 0x26, 0x2d, 0x29, 0x5, 0x6, 0xe, 0xe, 0x26, 0x29, 0x6, 0x26, 0xf, 0x29, 0xc, 0x29, 0x2d, 0xc, 0xd, 0xd, 0xd, 0x7, 0xc, 0x2d, 0xf, 0x4, 0x7, 0x24, 0x5, 0xf, 0x7, 0x4, 0x24, 0xc, 0x7, 0xd, 0x29, 0x24, 0x4, 0x5, 0xe, 0x4, 0x24, 0x6, 0x26, 0x6, 0x2d, 0xe, 0x29, 0xf, 0xf, 0x26, 0x7, 0xf, 0xd, 0x2d, 0x2d, 0xe, 0xf, 0xe, 0x2d, 0x29, 0xd, 0x24, 0x5, 0x26, 0xf, 0x2d, 0x24, 0xd, 0x29, 0x26, 0xf, 0xe]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x252525040404, 0x272727040404, 0x2c2c2c040404]
def goalM : Nat := goal_620 &&& dom_620
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 84
  | 5 => 284
  | 6 => 336
  | 7 => 74
  | 8 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x32943f6b
  | 3, 0 => 0xd443eeffb0644459a2a2a82697e9ce6d7ecb49486db7c7385f7a0e805c57577a4155d9f53dad280a34ff82ef2afb0cbb2475d80e159657110dde7798
  | 4, 0 => 0x8bb1b50e8aa843cb7e719d757df9a4607566bdf5701d94786f91122869c80eec6844cc676779dc0a66df73f362b4a2a66130d6756060ad69593b005f59112d7d55b90c6051736508516470444ebcf0824b9a94094a745cfd4a2e054b48ceb6c04629119b426cd50140e6fa3f3e81b6aa3e1aeb113cff50793a818a0a3a5abd2a357dd475357c4a1d32ba40d42f4bbf39271b91cb2452a0ce22d21914222330e8200825851ea7c7261db430481bd75a9a191329c3173d0019153ae79f130c8f3f1200b43011c67bd91189ddad10adf651103ab78b0d7a02650b9be2890a26d7c70a1fd07009253f4b07c7dfdc06ad856d03b6ef6d02eb906201e9cd9801a5e59e
  | 4, 1 => 0xebdb63cad9be6d55d8b7cac1d50f18d6d3b9ade8c7e68a85c64f03c3bb770bdcb8015caeaefe4417abb00b6ba0bba1b0a0777d61a0429dad9a818622998de44a9508c54c905832358cf6e7378cf16c24
  | 5, 0 => 0x25a901f62458d80322558337221856a0220c22452112f74d1ffebbdb1fba56861fa358641f851a181f7218ed1f2b160a1ea6c7041b401e201b1d52e21ac356681a3eadfe186d986117dddc3017bf117c17b971b7171757b2167a4c22165d547615d7b20115c1f89815b6f8a3155b952c154af02c1226a551115585e010e71ff910c3d602105fb4490fd722b90fca71080f434e480cc8aec10c6896d60b7175f20b6591110b032cf40a2eb03309efebbe09a5b328088da0b5086b37930803a3de07cbaa77075d34d106ee82e306d394a306b45a9f066d4cba06327b6504c2765403c5ecff02fd231701cc22e0019e51f0017b85d20172434300ea343000bc27e2
  | 5, 1 => 0x498011c448572c6b47ca0c8347bbb67b476ef37546d48b9e46cc032846c117434539a94144fb05644396b1514311fc3741f1e8e241a4a57a4189ac9a4165a2ab415e8fe83e99ad073da360bc3cebd26f3c6f1dc13c1f3d8b3bff8ede3bf02f9e3b58d40d3ab326aa39c782523652ef5836140b29359c6bfc347c172932f4c40f32de89c2322fe9ff320146f431dd315931ac5fe931a0a9f531710edc313ac99a3100ad6730dc702e30750ea93001af502fa8e17e2f26b5dc2f1b5f552ed7914b2e04416a2df2396f2ccf4a182c1d53032b4e73b82b10ca352ae8a04d2a38e5c72a2d15ea2905abed287413e7285031f2279115db2660eaf22605877b25a904f7
  | 5, 2 => 0x7430be6e73e27525735867cf732abada732444656f5c8e096de1960d6da4bf676cd9930b6a40c84a69f6e56d69a33fb568fdec8f68bc4e2368aee45067b027f26775c79a6720038a6705552466579a0b66072fa36559b12564b89f66639bafcd6296d42c6266751861e4dd175db0f48f5d59b59c5d3c7ff25c7707875c2875065b5824465b3f9a185aa5e5765a440a9b5973329258e7e41e586e75b957ea9a8b56531ca8563633ab5552288255081ab253ae5a8f53a820cd53705323535db71a52d8fca8522dd2d551efcb6951c33bd8500d447f4e6307694e0e12674d3b867d4ce864c04ce023064c9c68df4c30146d4c0f4fe94bc140994ab020ff4a6ca28b
  | 5, 3 => 0xb3fb7a46b3b39e11b01a853fad9da277ad59ecfcad3dbdeaabbd3630ab681e01aab077b5aaa8db1ca9df4c9aa9092794a71cc969a524181d9ea0a1a29e0f76399d6fd5349cf9f9089ce45a7e9a7b5f0e9907d66a98d2de8597874eb097183b2d97120b10965be3ee958579c994f54f5394a507d2904165d68f8ca0278dcf1a438d191fac8ba9ee558b0e4eac89f7476d894a64fd88aa7ec5886ce73e882edfd287d1ac318755de6186db470f8688cc8a861a2b4885f971ea84dc14f7844d419b833962ef829b243b82506a8c81fe84ee816d00868050cfef80422dde802894c87e9640d47e42e4a97e21a4937c85f11b7c277b607744628e7559f9457471634c
  | 5, 4 => 0xfaad8495f7e02603f0294eb5ecc7c976eb072a19e427ef8cd9be8b32d92e64cdd5e3a776d43dd7c4d3c79b07d1bcadf6d10bbca8cf5434cccf27640cced5c0edcdc66319cc6aee4dca1c31a0c7322844c1336f70bb9e640abace50eeb80db8abb6872f9fb5162114b506a7e5b471d784
  | 6, 0 => 0x18cef152184a1d881845b2d317fdaaa517d08f5317225360169a0e6715fd7fe515def8d61583955f1569adc7143e5f25126bcac911efb948106efb54106b051d1047ecf11015036d0fe829f40fcc8af90fbd0d420fb99ff60f9c12b80f9401e00f8615460e76891a0e6d1a440dab2e3c0cc36e770cc243de0cbbea110bf24d490be932940b9e9afc0aba589b0a9cd0440a57a28a0a1e13420a0561d809cbf06a07383b980724c6f507239e3706b8f31406b133cb0568cf52056137be053d2dcf05353e5e044aebff043b83d703d4c0f502ec552c02810ae2025a0a1d022a85e801fea6a601a2b916016bcd7201337a4a0105459d007e1eec0072a9db000c61f2
  | 6, 1 => 0x332843c93258a1763191593831568d0c3066c9cb300387852f8a24fb2f82bc4c2e3e620c2d55b0c42ce54a6a2cced7b12cb6807d2ca93bc32c4dd84c2c12c2762c06f89e2bbb15d22b5fb25b2b5124492a7ed6b22a18242a2a0befcf2a00f71729d932572929599b28902a8a2876bd562739cf1e263147a52607e4e225cfae86258de4ff25187261248671362445765f243a8ae2233febaa232c6806231d206c231cbc4322f97e8222b78632221b0c02219c34892140303d205e97e61fb93f411f90d09e1f5f4bea1ee02dd91ed6805e1ead37b71e4eb1ec1e1b95bf1cb011e31bf470101baf32671a66ae311a58787e19fd150719ef79a019e2eba3192a54c9
  | 6, 2 => 0x52959927524b0baa514bb183512094d150f9a1954f6ec0ff4f3abcab4f13b5634ea178524e120b6b4d21f0214cdee1c64ba6bac14b5d6b124b127a404ad976314abc2d084a309c9149c1f5c249657035480ea6f146f7692046b62c84465417d646273e5d456055d145448baa452d8803448b17a8444f3637441f0b154391b9cc4386f196432b8e1f431f26fc4269baeb426061c341f92fb741d12f84405d27ab40558b123f3809863e0e0c2e3c7be4b33bb669163ba04c273b74a59f3afcc8723a8a006839a0777f39007af138bfefaa3857e68f38017cda37d1fe0d37aae1db36d75ed536bd335536b1be443602926e35f206f9351bf2db33f026ed33b54008
  | 6, 3 => 0x878ac5ec8663bcba854bf28e8303109181e07cd07db8a3807d367d897cf540ed7c308bf87baff10b7b84d4597b7c037a7a281aad7960ac8f795943e07798b9987617ad497585c9e374ff939a729c836470bc1bad6fc260496f1fd1146dbd23096d91828a6d83994c6d16733e6cb86cf06a6196fc69b4314e68aeb39c6833a994668954d8664c25a56357f1d06347f37b634254ed614f3d2a613f18885fd741b75ed5916c5d07e83c5c16ee815bff7d325ae23bcb5a6d717459a420e5599aa79959729a4c58c372a457db48f257c8d62e5780d50a565a86705636dcce55c645ef556ff8b754f7397e54eae4f154e8324a548f817a54702f57541dd899535a8c1f
  | 6, 4 => 0xc5542a3bc0679cb9bf0911debe512be3bdac3e16bcc168acbca2d123baa39f0bb9d5aae3b9d11321b9c97688b817f4a0b5b6b814b27f43aeb27df39bb1ef0574b1130eaaaf336461af1d4772af1b6283ae1f393ead9adac9acd29ab8abd4e1daab5212feab4aaa4faa38ed60a835d8cba6a53f14a45f851aa438cdafa048818f9f6594aa9e72bdfd9cebb50a9bfd8f199ba597bd9a0c505d99abb96b99454893992e13ac98b2dfa79738b7a0967679cd966d8b44959bf76393cd11f292f67796925d2924923e919b91de7895914a32878f716b5b8f2086628f1515d28f06420d8c1121ce8be914818bc2ae1e8b8c0e088a9f80f4896cce108842abe78819b413
  | 6, 5 => 0xfc1a9032e8bd0804e5efe1c4e5d00eebe0e20290da96fcead6b34f7ad6a59dd7d3c64d6fd1e35a86cbcf4e01c7f1dd2ec763a01cc608bf36c5e31862c5626eb0
  | 7, 0 => 0xa352bff9a34b2360a287939d98cdbe3e8fb2ad108eb098a68aafbc5e84db3f77820e19377dd631057c7db6987c3a39737c1ba1ea7b0c15be794e7baa77c0b9cb71f6c4627167d63b6e94334a6dc906ee6d13ab906d0c0ef75e5f51375e57b49e5e3e476a5a4dfb4a58bbd60b53e31fd34b82ce1147971c9c45dc8d8145812a0a42b403ca4289cdf241f1931e3d3837b33c78bddf3b28c1d23b04b7e33afda52038551ee132451a5631e9b6df2d183feb2b1c89cd2a9fc29f2a888a8429a0c48827914ea71f7033c91f14d0521e8492181db20a241c1307991bb76bd81bb2d4161bab377d17fdb4a715aafbc614bc681a13e9001e115886ef0641460f058fe465
  | 7, 1 => 0xe2354b11d182b960cf0cd2a7b751b9acb6cca5e6b2bccb01b0b497b9afefa4c1a835d8cba568b28b
  | 8, 0 => 0xa7be4e76517a5e2a3c08d0233b576e79058fe465058847cc
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x41302
  | 3, 0 => 0x8d766034a41033844a43395413538d61093412d033845f1d3763520341352934135093845e4737f41353864a41341260934135023
  | 4, 0 => 0x423409004847641354857653414847e412d485765a5649890766049876615b48476412e4985f1d054987f4132484412d014766f4f41498765a054412d060249876311f4847659414
  | 4, 1 => 0x8576564148447412d4412d090649895423548447422d484765a4248584765a495844d4247f412d06495845e41485412d0249841320948476755949876150549876590647f7a412d4
  | 4, 2 => 0x7f7a4a414844f41094762d2006484412b0948784412d4844a4101484764132476341f004764d1f064842d201d4764231064934c4102498341f09498855e474987632204874c41054
  | 4, 3 => 0x846d4c474847f2d2049842330948476554144a410906484764f204987f41344844a474248476402d498855f1d484411c0947f4a41064988459094854a410247641350640084765a3
  | 4, 4 => 0x767541324844d42094766f4118484412d02498906109484694a09495844f4149876726149876580549784412d484412a09498855a1d498855609484412d1d495412d064767542354
  | 4, 5 => 0x989585574765c41054984235294984235094
  | 5, 0 => 0x98422d090459885761e18598844c1f0258476412d0659885764d1f584764c4541585766f4c2058476752d1f5988576422e59885763912584764c413f500988576564984c1e090559885764231598762d1f065987642180d5
  | 5, 1 => 0x958442412d5984b1f0905598765e420657b76704c3d5958584412d5984a420906598855e5239598764f423a5988576423559885554209585764a201e50084762d204988576594158476412c055847f6d4c41584766f412d5
  | 5, 2 => 0x987655420559876704e42584764a4220598765e1f0458476411f1b59876341f055984c421d0558584764a20576704218005847f76412d5857655420059884765542598854f1f095988576412e58576754f415988476531f5
  | 5, 3 => 0x9887844a4259895422d06598764f44425847641391b5847670412d59885767559585764f1f005847649423859884764f1f598422f090559885765e3f5987f4c20055764c411f06500847f4a414846d4c4109598764f20055
  | 5, 4 => 0x989584491f500844a41094988576541f598855c1f09598761f1b06598764113055985e1f0905576422f050058576412d0a5764c41390658476412d0959876411805598764e46425855e1f0900598845e1f095422d0905005
  | 5, 5 => 0x8d84764a41598421b09045988976705e5984c2009055764c1f060458476412c1f5988476571f5766f4c413d50084765e4149885761f1959876614205584764a411f5988576595558476751f1b5988547422d5847f4c41055
  | 5, 6 => 0x84764c4123598762d1f045988542340959876704d42585764c41225846b4c42095847641392c59876421105598765c1f0559885765a41584766d4c205987c764c3c576754c1f065765e1f050050084764d4248479764c1f5
  | 5, 7 => 0x84764a4106585764234005987642160559885764f1e58476754a1f5988e764a3c5988884765e598857f4f415988785422d59176704c41598764a1f0659895844f4259876701f18500987642354844c410905584764a413d5
  | 5, 8 => 0x9884422d025988576413259585844a415982d1f09055421b0905005984c1f06025984e4209055852d1f0900584764c381f598842d1f0950084764a2049885765539598764d464258476413c2d584766f4a41598852d201d5
  | 5, 9 => 0x84764c4136598764134055984f46420958476744c41598854f410959885591f095847f764a415847f4c411f598762f1f05576704f420057675421a05584764c420f598764241325988476501f595844a4241576704c41065
  | 5, 10 => 0x9889765e5558f8476412d598954a42065847670412c59893874c425764f46420058476704a4158576591f005988576544259885766139598855c4209598766f4218598765f200558576752d205762d1f05005855e4209005
  | 5, 11 => 0x84764f4d425009842340948576734c415988b764c3d5988576531f59885761f1659885763911584764c1f0a585764a410a585766f412d59876423431584764c413e598761f1b0458479764c425989549420558b84764c415
  | 5, 12 => 0x987f412d05584764c413759876704f1f57675422d06584764f4c415987642393459895845e1f598854a4741500764234004766f4c413c58482764c415988578765e5981f1b0905598841f1b09595846d4c415988576341f5
  | 5, 13 => 0x98854a201d5847675491f593766f4c4159885422d1d584764f42415988576271f5009876413240095844a4149876491f0659876423d345761f1b050059884761f175987670411859885765541598764e1f0558576755e415
  | 5, 14 => 0x98421a090559884765e39598765f420559876412f05598847659425847642382d598858476595988576561f59887844c1f595846b4c42598844a420258a764c4237585766f411b5989585491f598844a1f09598857661425
  | 5, 15 => 0x76754f4105584764c4224598421309055987f411b05598421809055764a424106585764a4106598854e42095009876341f4987670423459885761f145988885765e59895842d1f5988576421658580764c41598766f4f425
  | 5, 16 => 0x98764212055988984765e5766d4c410659885765f3950098847659498855e4109598422d0906598765d4205598764217055984c474205576421305005764218050058442412d0959885422d0258584412d09598764234285
  | 5, 17 => 0x9876611f05584764d4c425766b4c420659885765a2050098764233498761f180554c1f0905005968476412d598934c4202598761f1a0559884491f09598874c42055
  | 6, 0 => 0x988576554c1f685847675422d69885764a420a69885764c3c39676754c4241056009876412d055854c421f090069892764c4205698844c421f0969885766f422d68576754c4105698854a42410960098764a1f0559885844c1f096988576422d0669885764c45426
  | 6, 1 => 0x8476704c41598847649421f6988576734c426988476674c4269885764c4208698858476491f6009876421a0559885764c413f698857642391a69885764c423b6988c764c42376988576413d2d6989376704c1f69885766d4c38698854c1f090569885764a3d1f6
  | 6, 2 => 0x988576701f1b685764c1f0500698854b42090569185764c424169885764b422369884764c1f0569885764a3d396987675421b056004c42090500598854f4c420969885764c454169384764c42416988576421f186988576752d1f69895846d4c426009885761e1b5
  | 6, 3 => 0x9884764f4c426988985761f1b6984c423d09056009885764e42598766c4c4205698857642391869885764c3d23698847649423968582764c42006988482764c426988576714c1f69885764c4207698764c4442056009885762d20598764a424105698857f6d4c416
  | 6, 4 => 0x9895844a42585766f4c4241698764c423705698764f4d42056989485765e4268576706f4c416988576744c1f60098764213055764c423905006988576755e4269882764c4205685764c42370069884764c423760098764218055988576423913685764f4c42006
  | 6, 5 => 0x988576654c426938476754c4260098764f1f05598766a4c42056009885764a1e50098857f4a415987670423d1b698856d4c4109600847642412d5764c423d05006988578764c1f69885684c4209600858476412d59893764c4206698764c4842056988576411f1b6
  | 6, 6 => 0x9885766f421b68576634c42006988476634c426989385765e4268576754c411f698857641391b698857670412d69885764c42256987d76704c3d69885764f422f6988576704a1f60098764c1f045918576754c42698766c4c410569885763d2b1f69884764a423c6
  | 6, 7 => 0x9895844c4205698766d4c4105600988985765e59876684c420569885763d392b600009885765948584764a424169885764a422169885764a4120698764c4238056009876411b0558576684c420069885765e4213685764c420d0069884764c420d698764f4c41056
  | 6, 8 => 0x847675422d5988576412c1f6009885765e415988576644c426987f4c42410569885764a411f69885764c1e0560076754c4105598857f4c410560098844c1f095009876422d065988580764c4260098854a41095988581764c42698764f42410569877764c42056
  | 6, 9 => 0x85764c391f0069884764c391f69885764a42066009384764c4159885764a41396988582764c1f600988576551f500988476491f598847670494269885765e521f69876704c413c6009885764d42598764c413805600984c1f090559876704a423d6988576554c426
  | 6, 10 => 0x984c4642090569884764c3d1f69885766c4c3969885764a413d698764c391f056858476754a4269885764b1f05600764c1f0500500984b4209055988576423c2d69885764f4c1f60098764a41055009185764c4159885766f4a42698856b4c4209698764c211f056
  | 6, 11 => 0x98764b42390569884764c1f0669885422d09056988576422d2369885764b42376988576754a1f6988885764c1f698764c3d1f056009885763913598764c420a0569885764f421f6009876423405598855e4c1f0969876754f420560098854f42095989376704c416
  | 6, 12 => 0x98764c3d390569885764c1f0d600008476412d4988476664c4269885764f4239685765e4c1f0069885766a4c3960085764f42005764c4642050069885764c4236685764c3d390069885764c381f69884764c3d39698857670411b60085766f4c41598766b4c42056
  | 6, 13 => 0x98766d4c420669885764c3d3869885764c41366988576684c3969885764c423e6988b85764c4269885765e1f056988576514c4260098854c1e0959885764c420f69885765c4c1f68576422d0500698765e4c1f05698766e4f4205698764f421805698764b423d056
  | 6, 14 => 0x9885764c42106988984764c1f69885765e5242698854c411f096988579764c426988576624c426988f8576412d69885764c420b693854c4209006988476704c1f600987f4c41055988576704a4168476756d4c42698764c42200560098764f410559885764c20056
  | 6, 15 => 0x98422d090558576421b050069885766b4c3960085422d09005009885764f1f59885764c48426008476754a4250098764b1f0559885764f4d4269885421b0905698857642231b69876704f4c4269885764b391f684764c424105698764c42210560098857655425
  | 6, 16 => 0x98857642372d60076422d050059885765c4c4269885764f42416857642392d006987670684c4269885844a420969885764c420e698764b464205698764c46390569885423d2d0969885764b3d39698764f4c464269885764f4c4160098855e1f0959885762d1f056
  | 6, 17 => 0x9884766f422d60098764c200559885764c410d6988576634c4169885764c392069883764c420569893854c1f0969876754c1f0569884764c423f6009885765c1f59884764c3c1f68576423d2d0069885764a413c6988576704c1e69885764a422360085765e1f005
  | 6, 18 => 0x98764c454105698857641382d60098852d1f095988476421f1b60084764c41055988584761f1b684764c424139698857f42412d68584764c413969885764c3921600988576423450098764c1f05598958584422d69385764c1f00698766d4c4204698766d4f42056
  | 6, 19 => 0x98844a4209598764c4239066988576705e1f6987670422d0568a85764c4239698857642371b60076421b050050098764e42055857642391b0060085762d1f005857670422d006009876704f4259885766d4c23698846d4c420969885761f1b0560098421b09055
  | 6, 20 => 0x988476704a4260098761f1b055988576391f1b698857c764c4169884764a420669376704c420069885764c4221698764a4239056988576421a05698764c423c05698764f422f0569885764c420c69884764a421f6009885764f415988584764a1f69876423d1b056
  | 7, 0 => 0x98854a420950085766d4c42006009884766d4c42600009876421b0550098764f4c420569885764c42393770098857642391b600009885762d1f50098857670422d698857d76704c427989385764c424170098856d4c4209600988576704c41600988576421f1b600989385764c1f600009885764c1f5
  | 7, 1 => 0x988584764c423970098857675422d698858276704c4279885764c421f05700989376704c4260098854c4209056009885764a423d6009885764c42236988584764c421f7000085764a4200500009884764a42598938576754c4270098857642412d600009885765e4259885764c4239387009885764a421f6
  | 7, 2 => 0x9885764c1f0560000984c4209055009884764c421f6009885764a4241600988584764c1f698858476704c42700009885764a1f500988576704a426000098764c42045000098764f42055988576704c420d700988576744c426988576706d4c4279885764c42390570085764c4205006009884764c42056
  | 7, 3 => 0x9884764c1f500988476704c42600009885764a415988576754c42057009885766d4c41600988576684c426009885764c423860098764c423d0569885764c423d3970098764c4239056009885764b42056009885764c423760000764c4205005009885764f4c4260085764c423900600988582764c426
  | 7, 4 => 0x9885764c423d6989385764c421f7009876754c420560098764c4642056009885764c3d396000098764b42055009885766b4c426009885764b42396000098764c1f055009885764c391f6
  | 8, 0 => 0x9885764c4205600988576422d5989385764c426009885764c425009885764c1f5988576704c426
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x11110000ffff0fff0000ffff0fff00000fff0fff000000000f3f00000f3f0f0f0000ffff0f0f00000f0f0aaa00000aaa03330000033300ff0000ffff00ff000000ff00ff0000000000fa0000f0f000f00000f0f0000f00000f0f00000000ffff
  | 1 => 0x55550000555555550000000050500000f0f033ff000033ff33330000333333330000000033110000331133000000330033000000000022ff000022ff22aa000000aa22220000ffff22220000222222220000000022000000220011ff000011ff
  | 2 => 0x88aa000088aa88aa0000000088880000888888880000000088000000880088000000000080f00000f0f080f0000080f07777000055557700000000005fff00005fff5f5f0000ffff5f5f00005f5f5f5f0000000055ff000055ff55550000ffff
  | 3 => 0xaa880000aa88aa8800000000aa000000aa00aa0000000000a0ff0000a0ffa0f00000a0f0a0a00000a0a0a0a000000000a0000000a000a0000000000088ff0000ffff88ff000088ff88ff0000888888ff000000ff88ff0000000088fa0000f0f0
  | 4 => 0xccff0000ccffccff000000ffccff00000000cccc0000cccccccc00000000cc000000cc00cc0000000000c0f00000c0f0afaf00000f0faaff0000aaffaaff000000ffaaff00000000aaaf00000f0faaaa0000aaaaaaaa00000000aaa000000000
  | 5 => 0xdddd0000ffffdddd0000dddddddd00005555dddd00000000ddaa0000ddaadd550000ffffdd550000dd55dd550000cc00dd5500005555dd5500000000dd000000dd00dd0000005500dd0000000000d0d00000d0d0cfff0000cfffccff0000ffff
  | 6 => 0xf00000000000eeff0000eeffeeee0000eeeeeeee0000cccceeee00000000eecc0000eecceeaa0000cc00ee000000ee00ee0000000000ecec0000ecececcc0000ecccec000000ec00e0e00000e0e0e0000000e000ddff0000ddffddff00000000
  | 7 => 0xfafa0000f0f0faf00000f0f0faaa0000faaafaaa0000f000faaa00000000fa0000000000f5f500005555f5550000f555f0ff000000fff0f00000f0f0f0f000000000f0c00000f0c0f0c000000000f0a00000f0a0f0500000f050f0000000f000
  | 8 => 0xffaa0000ff00ffaa0000aaaaffaa00000000ffa00000ffa0ffa00000a0a0ffa000000000ff550000ff55ff5500005555ff0f00000f0fff0500000f0fff000000ff00ff0000000000fcfc0000ccccfccc0000fcccfccc0000ccccfccc00000000
  | 9 => 0xffff00000000fffa0000f0f0fff00000fff0fff00000f0f0ffdd0000ffddffcc0000ffccffcc0000ccccffcc00000000ffaa0000ffaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaceb7ff0802396b934a6bffffe027a7ffffefff9307fbb9fef7ffffffc4dffeffffefff9307fbb9fef7ffffffc4dffef5b14a009305e2916cb59ca40004dd580fffefff010779b9fef7ffffffc0cffeffefefff000679a9f6f77fffffc00feeffefefff000679a9f6f77fffffc00feef83b20099307d3b0ce54e6023184da70b09327ef010761110802afeeb740c7d29b7fafff9307dbb89ec7ef7fffc4d3fef97f0b7f9307ca900cc5ce3edac4d1fc11310a009305c2900c858c240004d158003100009305c2900c0484000004d0500010000093018210080080000004d0100b6fafff000659a896c76f7fffc003eefa4ea5ff000219289242635bffc002a6f
  | 1 => 0x7c4dff628882c4f31ab19fdce69258f45805a002888244721a918a4002925090000100028880446010800000029200109ff3fff9b07ebd30dcfeffeffe4f7ff909337ef09076153090aafeeb760e7d3909112000905605309088ca40020e551008037e608002143010a29eca76027838080348008002143010a21c02520260380801000080020430108008000202401097f2b7f9307cb900cc5ee3efbc4d3fc983b00099307c2900c44c6021084d0701a5fa5ff010759389a42e75bffc0c2f6f0132009010741100800a6023100c2509011000001054010080084000000c0500000200000000100000020002100020089ff1fff9b07ead30dcfcffedee4f5ff1
  | 2 => 0x83b0009d777d2b0ce54c6021096d87030310000d775c2904c1484000016d85008280000d67092a0c65440000096182020200000d670828044140000001618000000000044701020c2100000001208002000000044700000401000000012080000100000d7718210080080000016d01000100000d7718210080080000016d01007d5dff6298d6c5f39ab9dfdce69e5df448050002888244721281080002924010fffffffbb8fffffffffffffffedffffffefffff288e7deff7ff7fffffe92fefffefffff288e7deff7ff7fffffe92feff5a15a00288c64c765bd1ca400292d490fffdfffbb8feedf3defdfffdeedf5ff5fceffff288a3d6fb3eb7bffffe927aff
  | 3 => 0x8282000d67093a0c654600021961a20a0200000d670828044140000001618000000200044701120c210200021120a00a0000000447000004010000000120800097f0b7fd777ca900cc5ce3edad6d1fc10100000d7718210080080000016d01000100000d7718210080080000016d01000100000d7718210080080000016d01000000000447000000000000000120000000000004470000000000000001200000b7fafffd777dbb8ded7ef7fffd6dbfef97f0b7fd777dab0ced5ce3edad6d9fc39390a00d775d2b0ced5cc240096d978297f0b7fd777ca904cd5ce3edad6d9fc11310a00d775c2904c958c240016d95800310000d775c2904c1484000016d8500
  | 4 => 0xf7fcb7ff7ffdebcfef5de3fdadfd9fc7d7f4b7ff7ffce946cf5de3edadfd9fc15314a00f7fdc6946cb59c24001fd9580f6cc810f6f89eacf6f55011489f182c65204800f6f8868464b51000001f18080600c00064f8142cf2301001001b08006400400064f8040460301000001b080000100000f7f9861408008000001fd0100fffefffd777fbb9fef7ffffffd6dffef97f2b7fd777dbb0ced5ee3efbd6dbfcb97f0b7fd777ca904cd5ce3edad6d9fc11310a00d775c2904c958c240016d9580b7fafffd777dbb8ded7ef7fffd6dbfef83b2009d777d3b0ce54e6023196da70b0310000d775c2904c1484000016d85000100000d7718210481080000016d8100
  | 5 => 0xfeefffffefabfeff7ff7bffffff3fafffecdff6fef8beeff7ff59fdceff3daf67e4dff6fef8aecf75bf19fdce7f3d8f45a05a00fef8a6c765bd18a4003f3d090ebbd489fffff6ffff7ed7c314bffc737fceffff6cfa3d6ff3fb7bfffffb2faff7c4dff66cf83c6ff3bb19fdce7b2d8f6780da006cf8346ff3b918a5003b2d0967c4dff66cf82c4f71bb19fdce7b2d8f45805a006cf8244761b918a4003b2d090680d4806cf8346ff33a11c1043b2c036680d4806cf8244f713a11c1043b2c03448050006cf8244761381080003b2c0100001000fef8864601080000003f30010fffeffff7ffffbdfef7ffffffdfdffeff7feffff7ffdfbcfef7ff7fffdfdbfef
  | 6 => 0x10006cf8044601080000003b20010f7feb7ff7ffdfbcfef5fe3ffbdfdbfcff7fe819f7ffdfbcfef5f613799fda7cff7dc810f7fddebcfef5d411489fd87c65314800f7fdc6946cb59400001fd8580f6ce810f6f89facf6f57011699f1a2ce631c000f7fdd6bcfe349401001fd8506600e00064f8152cf2303001211b0a00e400400064f8040460301000001b08000f7cc810f7f99ebcfef5d011489fd83c6f6cc810f6f89eacf6f55011489f182c6600c00064f8142cf2301001001b080060100000f7f9861408008000001fd0100000000064f8040400000000001b00000fffdffffffffeffffffdfffdefffdff75b15a00fffde6d76dbd9ca4003ffd590
  | 7 => 0x311000fffdc6d64d1c8400003ff85100101000fff9865649188000003ff811083b3009ffffd7f6cf5ce60231bffa71b0311000fffdc6d64d1c8400003ff85100311000fffdc6d64d1c8400003ff851000010006cf8044641180000003b280107d4dff6fff9ae5f39ab99fdce7ff59f47c4dff66cf82c4f31ab19fdce7b258f497f1b7fffffced60dcdce3edafff1fd10101000fff9865609088000003ff01100101000fff9865609088000003ff01100001000fef8864601080000003f300100001000fef8864601080000003f300100101000fff9865609088000003ff011000010006cf8044601080000003b2001000010006cf8044601080000003b20010
  | 8 => 0x6b1f480fffdf7ffff3eb5c1253ffe53ecbb7009fffff7f7ef7cf68231bffe71b4b15000fffde6d76d3c9480003ffc510690f480fff9b77ffb3ab1c1253ffe13e4905000fff9a65769389080003ffc1104905000fff9a65769389080003ffc1107c4fff66cf83d6ff3bb39fdef7b2f8fe7c4dff66cf82c4f71bb19fdce7b2d8f4fefffff6cfe7deff7ff7ffffffb2fefffceffff6cfa3d6ff3fb7bfffffb2faff680f4806cf8356ff33a31c1253b2e03e48050006cf8244761381080003b2c010f7cd810fff99efefffdd01148bff83d6f6cd810fef89eeef7fd501148bf382d6f6cd810fef89eeef7fd501148bf382d65205800fef886c665bd1000003f38090
  | 9 => 0x5b15a00fffde6d76dbd9ca4003ffd5904b15000fffde6d76d3c9480003ffc510690f480fff9b77ffb3ab1c1253ffe13e4905000fff9a65769389080003ffc110fecfff6fef8bfeff7ff79fdefff3fafefecfc90fef8bfeff7ff71d16dbf3e2fefecd810fef8beeff7fd509148bf3c2d65a05800fef8a6c765bd1080003f3c090ebbf489fffff7ffff7ef7c335bffe73f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcd739dabfbffdf953c37b1baef1f3a67fdfb9fefffffdfbffeffb7ffefdffeef34e8064fbd77882bcefe876d24cfdec934a802450c42002ac2d8064504cad48814680041bc66802886728601240edc09d95b9deaf7bddfbdbe67b7bbeb15ee6f1008004004000028824006010000c4081048044025150828864207212005c60914680041bc66802886728601240edc09edf39faffbffdf977cbfb1feefdf3ae724e0060fb97788034cbe816c24cf1ac124a00205084200024098004404ca1080edf39faffbffdf977cbfb1feefdf3ae7edf39faffbffdf977cbfb1feefdf3ae700000000000000000000000000000000c9539daaf3bddf953c27b1baeb152a67
  | 1 => 0xa4a2822fd8e2909378bd90cc86da18e424a00205084200024098004404ca1080edf39faffbffdf977cbfb1feefdf3ae73efc765fbff7bffbcffeefed76effff91e7c7051bee6b7f88772ee81762efd39162c60510c42206883504e01142ad5181e3c70519ee2b7f88370ee81562afd381a1c7050068037f883406e815220e538120c60500400206883404e011020c5183efc765fbf77af6bcffeef6d74efffd9124c64502515286887424f213025c719db5ffdfaf7bdfffdbf67ffbbfb35ef7f1a5c70502604276887426e017024e519120c60500400206883404e011020c5181a1c70500600276883406e015020e51824e0060fb9f798934cbe81ec26cf1ae1
  | 2 => 0x41410d80211d480404020132290502030000000000000000000000000000000041010d80011948040000013209010202000000000000000000000000000000004101098000084004000000120900000200000000000000000000000000000000edf39faffbffdf977cbfb1feefdf3ae765e10f8fb97fc8074cbe817e2dcf1ac3b6aee27fdce2b0fbfbfddecd96faddfc120c60500400206883404e011020c518b4ea866ffdf798bbfeff97eda6dfdeedfdfb9fefffffdfbffeffb7ffefdffeefb4aa826fdce290bbfafd96cd86dadcec34a802450c42002ac2d8064504cad488a4e2862ff9f798937cbf91eca6df1ae5edf39faffbffdf977cbfb1feefdf3ae7
  | 3 => 0x5b1d7dd007196f6c83406f335921e71a120c60500400206883404e011020c5185b1d79d00608676c83406e135920e51a120c60500400206883404e011020c5186ff57f9fbb7fef474dbee97e7def3bd36ff57f9fbb7fef474dbee97e7def3bd34b557d90231d6f440502693279252313020460100000204001004800102001104b15799002086744010068125920211202046010000020400100480010200110edf39faffbffdf977cbfb1feefdf3ae765e10f8fb97fc8074cbe817e2dcf1ac365a10f85095b4806409801760dcb128224e0060fb97788034cbe816c24cf1ac124a00205084200024098004404ca1080edf39faffbffdf977cbfb1feefdf3ae7
  | 4 => 0xe5e38faff97fc8077cbf917eaddf1ac724e0060fb97788034cbe816c24cf1ac124a00205084200024098004404ca1080e1838fae41194807788d117e89d102c620800204000000024088004400c00080c10389a040084004300110128910000600000000000000000000000000000000e5e38faff97fc8077cbf917eaddf1ac7120c60500400206883404e011020c5187ffd7fdfbf7fef6fcffeef7f7defffdb36ec665fbd77a86bcffecf6d34efdfd936ac62550c42206ac3d84e4514ead598120c60500400206883404e011020c5185b5d7dd0271d6f6c87426f337925e71b120c60500400206883404e011020c518120c60500400206883404e011020c518
  | 5 => 0xedf39faffbffdf977cbfb1feefdf3ae7e5a38fafd9fbd89778bd91fe8fdb1ae6a4a2822fd8e2909378bd90cc86da18e424a00205084200024098004404ca1080c1438da0619d5894340311b2ab150227edf39faffbffdf977cbfb1feefdf3ae7e5a38bafd8ead09778bd90de8fda18e6e5a38ba5484a4006709910568dda1086a4a2822fd8e2909378bd90cc86da18e424a00205084200024098004404ca1080c10389a040885094300110928b1000268002802040801090300110808210002400000000000000000000000000000000e5a38fafd9fbd89778bd91fe8fdb1ae6f5eb8feffd7fc82ffeff977faddfdecfedf39faffbffdf977cbfb1feefdf3ae7
  | 6 => 0x2046010000020400100480010200110ffffffffff7fef6fffffff7ffdffffdffbdffffe671d6f6fffcf7f7ff9f5e7dff38feffe4519686ffbcd5f7f99f1c7de328c62540400206ac3c84e4510e0c598fb9ffffe47196f6ffbcd7f7fd9f1e7ded30fe9f04408606cb3415e139930c51edb1ff9f04608676cb3417e13d930e51e120c60500400206883404e011020c518ebd7ffbe631d6f477d8f797ef9f523d7eb97ffbe43196f47798d797ed9f123d6cb17f9b04208674431017812d9302116ebd7ffbe631d6f477d8f797ef9f523d7cb17f9b04208674431017812d9302116e5e38faff9ffd8977cbf91feafdf1ae724a00205084200024098004404ca1080
  | 7 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb5ffdf0679d7ffcb7437fb3fb35e73fdb1ff9f0468877fcb3417e93db30e53e120c60500400206883404e011020c518120c60500400206883404e011020c518a6a6e23fd8e2b0d379bdd8cc96fa19f4efb7fbbfdaeaf7d779bdf8dedffa39f626e4661fb977a8434dbec96c34ef1bd1eff7ffbffbffffd77dbff9feffff3bf726a46215084220424198484414ea1190eb97ffbe43997fd7798d79fedbf123f622846214000020424188484410e00190cb57fdb0639d7fd4350379b2fb352337efb7fbbfdaeaf7d779bdf8dedffa39f6cb17f9b0428877d431017892db302136
  | 8 => 0xdb1ff9f0468877fcb3417e93db30e53e5b5d7dd0271d6f6c87426f337925e71b120c60500400206883404e011020c518db5ffdf0679d7ffcb7437fb3fb35e73f5b5d7dd0271d6f6c87426f337925e71b120c60500400206883404e011020c518ffbffbffdeeaf7fffbfdfedfdffafdfeb6aee27fdce2b0fbfbfddecd96faddfc120c60500400206883404e011020c518120c60500400206883404e011020c518db1ff9f0468877fcb3417e93db30e53e120c60500400206883404e011020c518e7a7efbf495b6847799d597e9dfb13d6eb97ffbe43997fd7798d79fedbf123f6e387efbe41196847798d597e99f103d622846214000020424188484410e00190
  | 9 => 0x36ac62550c42206ac3d84e4514ead598ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdffbfffffbfdffffdffbfffefb9ffffe47997ffffbcd7fffdbf1e7fef38feffe4519686ffbcd5f7f99f1c7de328c62540400206ac3c84e4510e0c598db5ffdf0679d7ffcb7437fb3fb35e73f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000001040c0000008204000000410100000010828000000841000000042060000002102000000108080000008400000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488080000024400000001020a0000008102000000408080000020400000000c20a0000006104000000308180000018408000000c202000000610000000028828000001440c000000a2040000004105
  | 2 => 0x708080000038400000001820a000000c1040000006081800000304080000018202000000c1000000005082800000284100000014206000000a102000000508080000028400000001220a0000009102
  | 3 => 0x26882000001304140000098206000004c1020000026080800001244100000092204000004810400000240810000012040400000242080000010104000000708280000038410000001c206000000e102
  | 4 => 0x4681020000223080800010984080000848202000040710200002010810000100840400000901040000046881800002304140000118208000008c10200000460808000023040000000a0208000004d105
  | 5 => 0x14011028000a00880800050044020002408201000120210280006340810000311840200018122040000c07102000060388040003018402000180a2010000c011028000600880800030044020001002205
  | 6 => 0x18241010000c01080800051a0408000285020400014261020000a1308080005090404000281220400014071020000a0388040005018404000280c20100014031020000a018808000500840a0002804202
  | 7 => 0x202610200010124804000800c40a00040062030001c281020000e120808000701440a000380a2020001c049028000e018814000700840a00038042020001c011028000e0088080007004402000340c204
  | 8 => 0x98071028004c030804002601440a00130092050009801102800163408100009118402000484c2050002426102000120388100009018402000440e201000220510000010234808000811a402000404d201
  | 9 => 0x118061010008c03080400460084040023002201000aa0710200055008810002a1a04080015010204000a80610200051230804002881c40a001440c201000a2051010005100881400288044060014402202
  | 10 => 0x1a00110080095340810004881c404002440e201001200710280090034808004801a40200240062020012002900800900088140048004400002344c2050011a021028008d00881400460984020023048202
  | 11 => 0xb0184618080114038810008a00c4080035404204001a803102000d024081000680984080034049201001a008102000d002880800680144020034009202001a004900800d0018814006800a4020034002202
  | 12 => 0x56402130c122a2600460b15038043058a8140218145402120c09b00b008608d4024083026a01204180a64d0040c10b0081a0608552300c3012a818461809500c230c083468020608162300c301
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 153 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 153 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 153 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 153 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 153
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
  | 3 => 2
  | 4 => 92
  | 5 => 576
  | 6 => 920
  | 7 => 164
  | 8 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf6dbf6e1822be3b5
  | 4, 0 => 0x7bf09baf7a0c2eec766f9cbf7544a92973e275257050b47f7048a6886e5771c56be4a2245f7b19005d049b6158fcf3c157db48f255e9f66b52ea60765221dcb651f269df50055dcc4fdfa6fe4ee29b014e8b974c4c578a0848a1fa484844e5e246120ffe417eeeac3ff8366b3c66c87f3c0ad53339823e9b30120a47300387852faeeda02f9134142f5f73002d9f502a268b2649263745792496e9522266e489218a55dc21530689205a5b261e5e956d1daaa1441cdf18c51b5b799c1ae9851d198dd481171bb97816bd492b10076a440d0f83550cabf5dc0bb764980b422836093aea7a07914097071712c606cd66ca057d763202c701ac019e51f0009f50e0
  | 4, 1 => 0xeedbee30dfc2e485df9d2db7d522cc9dd4e96208cdc66319c0d41096c0b08e78bb527d26b0bbdf92aab077b5a93e2f64a2f2117a9fbc90fb9c26c0b89b94648f9ab349e19254373290d9ab0f90d763bf892cddc789256924886ce73e87cf6ad38589a3637e9640d47daa70027cb708af
  | 5, 0 => 0xc9e9f430c7f464a0c422fc00c2f51810c2babd70c23a6990bd7feee0bb008dd0b8c8e370b7c9b770b7944d80b3fda430b39a9bc0b34b2490b23e6520b0eb43e0acce5720ab3f8960a4d0b890a1dcd1409b9220209b2ed12098f251b0959edd5093d84d5093047db08f2f45608c521f608b2adec089f1e6a0883f15207b2a54b07ac692f071712c606eea61006ccf2a7063b37c8063861560633712f058fe465052d8bb504ce5c3603cfc18f03a1c3bf0372fa8703247d9102e7b67002a94fd302a440420259ec40024f2ea20236916f0232e9fe01caeab401c655ce01843701013b798500e5fa0e00c38a0b00b627fe009c527a005c8828001db1d600097318
  | 5, 1 => 0x1cdfa5b91cb011e31c60c3821c3afcc61bedfdf91bdae1ee1bb2d4161b93d0bb1b7760691b2ba4051b137ff81ac3e95f1a97ca181a0504a719fcdcbd19f9705e19b1494419a17946197f34f6194a7fca18adc3db187b4f4b18661a2a1846dc5e17fdaaa517ccf91117c5b2fb177c7a701769bfa016d353c2167e2dfd165fe773161a623015e37e35156d90461567c445150c60ce14aea8941485a1d314690cbf13eb632b131a25b412f3181e12b4a65d12947ba6127f762612526f8812042eac11d71130112f477a10eac24010baceb010a0f0e510752dd71016d69b0f49110e0f16e0500ecd34540e9f115a0e723ded0dd849400da67f360d5292720cdf7c58
  | 5, 2 => 0x2ba1ad5c2ab6ff172a9fc29f2a6fd1a92946bc502930494c28fe883828ee30d82899ebd22876bd56285a28b028311a2728161510281201962800360327914ea72663c546265e62f7263c53da259d7a83259329c42542eb5824e826d424dee64f24bd473824bbcc2024867136247dd170246710b72458e9f2243a8ae223713846234a8e7222a6ede1228a7d2d2274524321f6eb2a21cffcb021871f71212fcb43210b6cbb21023b5220c5ec25208ece932076a159205f93932037c982202ca90e1fbc546c1f5201981f1b87021ed4a2011eceabbd1eb3a2881e92f0a11e8492181e7baec81e7295d61de6cd981dd36ff01d7634881d4847551cff94eb1cece3de
  | 5, 3 => 0x41d12f8441b8594141b132e141b11f95417eeeac4147736c411aa98c40d63e52405d27ab405b87b1402a3cd53ffb7b8f3ff8366b3fd1cfce3fa6f26f3f4665db3ef7d1ef3da997ff3d5705913d06e3c43ce3b5ae3c90fd083c7be4b33ba04c273b576e793afda6093ae4839639f2802139bef70638b0729d389c601e386bca563747fb803703039936d11eb23675bb3b362255283604bf73356acac6353124fa350f674f3467c126342c702f33f48fa133be2d5d3394f98e32ecec3032451a5631e9b6df31e376ee313d6e723128f36b3121ff2430ef22c930514632300387852fc056dc2f0324612df188f02dce71ab2d557bfe2d3e48dc2c7102be2be03533
  | 5, 4 => 0x587e0b2258764dca581d3f5f579786c45793eeb556d5136356bcbe0c563b310e55c645ef55a6e3a555902b1355198bac54b5aa995446352b542dc61c54265d6d541dd899540a77cb53d2e151533f56e3530fd16952b46df2527a5498517a5e2a508b73734f185d384ec7f5314ea178524e8f4c1d4e845c624e6cf2734e588a194e5591d94e1de5924da156524d7962934d7851524d6973b04d4dba5f4cdee1c64c066af64b85b2064b8267fc4b7df4b64b127a404adc9d054abc92104a7827984a434dd7485c05ba47f803f547112aef466777924666209f465417d645bf31e14512769644149bea440e78bb4365767242d07a9842916ba8421ed25741d5db60
  | 5, 5 => 0x7167d63b71096a1b70acec2870570893700eb1f76f86811a6f6d493c6d7b1e896ce020e06c98a8c66c84bd696b3254da6b1ffe0a6ac49a936ac2923169f8aadd699fe59268d7e82468ba595d68b1797e68aeb39c687585c267cebd9e67683409675f6d7266ec950866ddab6c65e7ac4f654b5aa164dbff1d6426fe4163cb9aca63ca81016372694663231e7a62497f7461cb1da4611226aa60b1e7ac607e892b607647fc5ff61ce75f10148a5e8e19525e5f51375e3e476a5d59669c5c7e24945c5fa79c5c3acb0f5c2d262e5c256d585b5a40fc5b3f2d405b226b095ac133105a89fc775a63a6fa5a4dfb4a59b9080c5982b3485926abe358c1de16588caa9c
  | 5, 6 => 0x8b58aa6d8a46466389cb0e58896882e38946e54a884fa8b78842abe787e9885b87c9dd4387bef3b785d467c085c744b1859cea2985321a0b851368bd851246e18437764083a576e9839e0e3a835002928326349482f0ea2482c1ef6d8253b4968209f9ff81f82e3d81e07cd081a77fdd816e800b81462a28813ecda380fbb4167f50e9557eb1ad947e8a50317e1ac2877d38cc897cf540ed7c1ba1ea7c15982b7b0292887afd360a7a2d01d97a06ed0578fd1a20787268e577eed3067798b9987749853a771d36de7624b1bf75f1eb0675cb48b575adbf437566ed7c74fb9ac373d4e65473d457bc73c47c6d7332261f72ed401b729a967271dfad6d71dead21
  | 5, 7 => 0xad6bcaf6ad3ab1d7acb07413aa82006daa38ed60aa17b18ca9cc80aba9b528dda897d34da838d604a835d8cba823a0e3a63f5d8fa5957949a541848ca4ca4ceda44bf652a3dc10a3a38149f7a35c1c64a352bff9a287939da1f094fba02f883d9f8dc6489e87f9809d850a559d5a847a9cdf66fe9c26c0b89b7e8a5c9b112bb09a406bd698b2dfa798628cbf974c8bbb96fda7bd96d0103e95e6da8a95de171a95c5d5f0951bae2e94f2743e94d97bb1946a5c3894209b5a93e8f47f9344ca9f92f6779692b513f19173e80691196f949110a7269108656c908f4afa9050b5d88fe4b7e28fc6f9d18eee74c88dc730938ca18aa18c87855e8c201d518bbdc833
  | 5, 8 => 0xee8d13cdee51f701edf2fa2fecdac581ec99d77febaccf4de8bd0804e67a44c5e189cec4df74229ddf17a944dec3643ede7b66b6de77c712db627751db065357da7237dbda3ec047d94180d8d75a2737d71eb9fcd6e43cbbd4cffd4fd48c2794d4851ce8d4530ce5d40cfa48d15a9857d0d7fe5dd0917d70cfe1a7acc9c52c8fc85fb8a6c6c163ccc608bf36c40b47dec27ea7b4c1717869c12b831cc102c73ec04356cfc0372dd7be397cedbd0fdf03bc954741bc41650fbb527d26bab3c136bab37236baa39f0bb86339e8b817f4a0b8002c35b7158281b70db43cb61be9b0b5471393b4f1925eb32866e2b2bccb01b24b75e9aff5503baebcd596ade5cea9
  | 6, 0 => 0x984048b097b22780975abfc092d169308fd207308d2d43708c3579508ac73c1089196dd08480d06080edcf407baffa207a6a24307659aa606f1a7aa06a6168f06a2129606790b360641460f06197a7e05a678da058fe465058847cc057e6b8d057dbf2805361b0c051c24020514dc9304b2baa50441ee42044072160426c12a03d7e92c03cfc18f03c824f603c13685038afbb3035c17b20301517902f60a2902dde54b02ccca4002b747d702a410a6028281d4022cb5ed022c346701c52403019c2c84018b3ef60180eee401622b07012bd7e2012b009400fda90400d6ce5500b85f2a00b627fe008dbb48008d2738006e62e8004ca5950031c3c1001ba4ca
  | 6, 1 => 0x110bb4371108d4d81103d87f10aeff7d106269931021267e102112421016d69b0ffa72b80fa4accf0f9bcec90f8406ba0f73c17c0f610dd00f4c06390f16e0500f00858d0eee739a0ee807b10ea2c45e0e8ca43a0e88dd680e7162900e7023560e3b05520dfa661f0df09feb0dee37fb0de2e4dc0dcb06500dbb5ba00d8a78630cce29c00cb8ef060cb272550c5d8b8f0c4f410b0c2aa6820c1b28770c16e1300c0f44970c0820c50c07e11a0be745f90bdc0e820b8be2820b31ea9b0b2c56a00b2b2d270b10396d0aec0c210ac20cfe0abad1c80a90a8aa0a8e32b60a1b0f030a1a96f90a0b5ac809da990109cc2b7309bfab8c09bd602109bbcbf4098b4d37
  | 6, 2 => 0x1c4d4cd51c3a42fc1beb30b51b8c57621b62cb2c1b0767b51afb959e1ae6a9b31aae3e671a9bf5a31a52daf01a40922c1a12ab1619b14944197e6ec9196f1ee619592c14190970a918d5e84618a0be6f1828492818055140177876821720d1bf1711573e16afde93169fcd5d169a64331695770415e9e4e215da11fe155791fd154abe5c14f99a1c14f310ef14df335814de6d0414d49efd14870aac1468f3a413e581fa13c5ab451375a6a1136fbd0c13397746132b418d130e81c812d5676c129632f7127bf8c7123608d91211f21e11f3255f11f2c8e111eb88c611d7113011b2ba9c118e27c9115886ef114276551140a461113d525f1138260111245d8e
  | 6, 3 => 0x26efd9e42665e0512636759425cb6fc825818a11257867b5251e7d0d25013f4b24a5dbd4247ed49d2457f9ee244ae80e243aca50242e91f9240ee6e1240560ff23e9c98723daaf7823939e45237f6a6f2374943923625ab623548a1e231fb8ff230c7d9822f926a722bc7a4a228c437622745243224a02d22213291f21f5701421e5d39421e3044521de4b0821c36011217f02802175542c2158725b214af3d721074a23209b4ff6201256331fff65771fea80871fb5a0b31faffa351fa6dc9e1f57c60f1f28f0971ee177821e8492181e6c74301e5c5c701e3034b01e1a2fba1ddab7b31dc1c6221db20a241ce9a3aa1cd0dba81c7559891c7437ad1c6435c0
  | 6, 4 => 0x32596b61323d745e317c85df311e854f30f84ff430925b2130748fec30730705306555bd305d61bf303f035a2f64e3912f3d66202ef81c2c2ed7125f2e9caf902e8b00b22e5f98892e1ffddf2dd0ec1b2dc49a682dbc01f72d7588a42d5a5b8c2d43c1702d2608652cdde00d2c999f432c96cff42c66de412c3b6c7d2bb5f4c92b505de72b4a5bfc2b3fbf2d2b3102182b13ed9b2ae9cc552ae6c63f2aceb4f72aa6bb6b2a9fc29f2a605bb32a1704bd29e9142629e5152029a0c4882969449b2930494c28cdfb6928c5b9af28b930c128a287f52876a683287297f2286f20bd28694fdb2848460e2846b1d62842b0512809ad9e27df7b4027c638b927c4abbf
  | 6, 5 => 0x3c30518e3c2c3db93c08d0233bfd31913bf267513ba6b5dd3b7636f53b6bce423b6818073b64af123b576e793b28c1d23b26d2b43b04b7e33b023e923adc66a73abdc3133aad94143a547f923a1ad8d539cf7df339974ba339854a67397af5cc395285c73921ccae38fb22bf38eef05338e1146038d325e738b920b438840a55386bca5638355f5838013ab937c545f537bfde2837929e373729b51b36b596bc365ab933363545e4361d64f636175e9035a46f6f359ea4163537c00334f9426a34ddbb9b34bc754634a85e03348c7616346f6cf5340fe6dc3400e6f333a252173388b18433524686331e21e732fdaf8c32f67c0032eee53b32731c7c326f9f33
  | 6, 6 => 0x4cbe39eb4cb46cdf4c8021ed4c77a0fd4c4079e34c3703314be5166c4bc1137f4b6543fc4b58f0e24b38b29b4b0d53b64aeed4c64abb5a154a4ec00f4a37194249b826cb49b7a12d49b19d9e48d60bdc485c05ba48201bb647fd92ed47f803f547a78d7146f5bfd246ea479546d33e4b46c8754846b0fd40465599c9461d2cfc45dc8d8145a9314a457e709345508dc7453c7952440e2f8c435a181d43539b6c4307515242be05b7428fccee424fa5db41d313b241d06c1e418d35384170ff044169626b40a5d2a840594fc7404a6f313fe59d563fbf56523f47c90a3ef4a0a73e8fff4e3e2222b23d8289b63d38b3ed3d048baa3ca3b2883c78bddf3c699caa
  | 6, 7 => 0x5a4dfb4a5a3a34c059e0988059869b555959fbf95916ad9958f816ee58ed1ea858e90e9258e0f56858b106d558aaa67f580dc46058040f1e57e5053057d54cb3579786c45669f0965625c89f561ff86855a2a07554ca6084546b45055465694d5463768e5460e8b7543aa4ea5414fe1c53eef37653e31fd353e1e25c53b055a053841f38532e7414530fd16952c7160752b46df252abdf68529bad9052916c03528cb665528c8c5b520d8af1517a5e2a511a7acd50ff565850db0a0c4fcb7de04f4db7324f4a8af24f4222d84f36a8fa4f17e9ed4ef7528f4ed2d6c44e8c8c1f4e77734d4e4caadf4e11a79c4e0de3cc4de5a2874db280554d75b8bb4d29cbfd
  | 6, 8 => 0x66d12378669ccd8d669a31f26668c2ee65fe5af165c3bc58652c7bf3651ee9146472153263efcb0563edc54f638e950c637000c86311f2e662bfa042628dff0c6277460362657a416229857d61e76072618f96366117e7fb611779d860e5074d60bf18c2608c7826607e892b6070ebc7606bfe986026d5da5ffe4bdc5ff6af435fa859045f9bff8b5f93bc3f5f8491825f6f24805f5479945f35c6c85ef0640d5ee7daed5eb5baec5e85e37c5e5f51375e3e476a5e39395d5e37eae75e0f9ac35db3e4d65db115b95d747a785d2506da5d0447a05bf3f2be5be894ac5be879b25bcf6ef65b9368795b6aa49d5b642d745b1283165aae514f5a89fc775a617d22
  | 6, 9 => 0x76244b0c7620d9db75ca9f08759fbe6d75736e6b7553144e74a7fbdf74410c4a7434244a73f1f26773eb8aee7329465973205e927281564c727e0865723fd76f721937e571f6c46271c4bba571c3185971684a4c7167d63b70ebb910709a48e4709055996f4cd47b6ef90e7d6ee832b76ee7e99e6ea190fe6e94334a6e80aac86e462d876e3c85ae6dfce96c6d8bd4ec6d5cbe9d6d2b11b26d13ab906c9192416c8a1e8e6bf371d96be2e9026b6bf9836b4bdbc06b3254da6b27fb7d6b15673a6a7ad8bc6a4b07dc6a494cfe6a060f8469a63b1a69895d1b692df9a468bd3f0668bc89236886623a686a4507684a886f6839ef29679fdd3867410995673f9028
  | 6, 10 => 0x84648aa28368e066835595f682ad510b82168d2981d8e03781cdf50a81bcd75681b20588819f81f98143d52181003caf809bba268092d7c88078039580538a1c8006dffd7ff826a57fa40e6c7f9d8af87f2a80f87e1781107dd631057dad8ccd7d5226577d504f137d3521fb7cffed187ccd03947cc6c9a57cb204d77c7db6987c7887547c3a39737c1ba1ea7bde9db27b6395e07b0c15be7aed0da57a68e2b57a5ebac37a5d884a79afe408795b0de47917e6567904265878fd1a2078cea3c0785ab0c47855a138783fa09b7812281b780a8b8277e024d577cfa83177c0b9cb7749853a772cb68d76d613697689d415768176f6764b631e762b54667624b1bf
  | 6, 11 => 0x95c5d5f095668cc5955b4653946a4f0c94622fc193abd37993970365936843f3916c85bd904dd6f39017e5ca8fed57768fdd1b498fcd28168f7dc80c8f27155b8f2009d18ed211ae8ec8baa78ebfa1028e862e478e7890e98e540a8d8e4828b88dce9b868dcd129f8db535b88d148d6d8cfbaf878cf5ae908cb21b538c6645748bed85e18be4cc038ac0bbc18aafbc5e8a877a328a2872cb89b67d8a899a3bcd8942a4f98858f6178840d1d9883f3c5b88036d4d87fe801e8765d0868753d08586e204e186d545b886483c7286409fd98602c54d85d1fcbe85cccb2785afaf3685a0bd708573ffdb855cdd6b8512867284db3f7784d7bf1884bd9fac8472cb39
  | 6, 12 => 0xaf15aad9aee8c98dae962dd4ae454b41ae15ea55ad6bcaf6ad54fc4fac2116deabf1d29eaba8b76eaa458930aa44cad7a94c0af5a8e73a75a8c52d0da892be35a8076183a7e86e84a7e5cfe1a7be9feba7be4e76a7bae2b5a7803bb5a73dfe0ca6b44ec7a624ae85a6010226a5f7f6b0a50d49b3a4d7efeca468f223a44d6ddca432aba1a3da5d0aa3cc3ac9a3bfc678a36b95e3a352bff9a1704155a1605e2aa11b12cea11365d4a0f4ebbf9fd7adf39e6277269e5096dc9d3204329d2d29929c8bb0799c79dbc29a4e0b0599eb08a299c8e181992db4d998ff27d998a08e6898892b1d9880de4e9807e415974c8bbb9744ef2296959f709653a0bb964434f0
  | 6, 13 => 0xd092f33bd028ea4bd007f5eacfe3313bcf0cd2a7cec1e1d5cea9ec4ccd7ea5d3cb56f506caaffd9dc9fa3f24c8ac770cc883eff0c6f234e7c5ff38a0c59d39e8c5553c05c53d8c08c53ba72cc4c2deabc49b152fc3cc50d2c38d12cec290b0aec1d1c275c12b6c0bc0398f27bf863ba5be7e781cbdf8ab5dbd330f5dbcba5d63bc82f32abc1dbcecbc15134cbb9bf1d4bab37236bab1c099b9c6c625b9b4741fb847e904b81b3eaab751b9acb73c93a2b70db43cb6f4b333b6cca5e6b6b996e1b548be64b511444eb4faf66db4f1925eb3800767b33cd2bab319b06bb2bccb01b20401ceb1baf451b104dc88b0e125c2b0d0e79db0306cc9b02121a1af21df34
  | 6, 14 => 0xf71cd78df4c6adedec19ac9cec16c0f4eba23452ea1f3642e94d463ee926e1aae88219e2e249e085e2354b11de1cd909db00ae31da09dab5d975ad84d905dfb9d88fb273d75a2737d6927b3bd41b93ffd40006c2d37ae575d32cd990d2b65b18
  | 7, 0 => 0x39974ba3380f406737bdd503374878f8365ed8e43602a4dc35fb0843321432e130e710b82f41e4922c66de412c267a9e2b3f99ab2ac1145c2a8e380129116a51282fd15627ff330127fa00e1240ee6e12213291f21de4b0821c3601121bbc3782002da7e1f1124c81b845cce19756bba1720d1bf16cbddfb167dd838158fceae1579f72614f99a1c14de6d0414b23fdf131e4a2e11517b4b10c838451016d69b0f4215a10e7023560d8a78630ca19b180bf0396e0ba2fd1609c790d609bd6021097b2278097385df06fa6a9606f1a7aa06a6168f069e79f60639a9760612cec7058847cc05616d1d0514ee4f049d523e0352024a02a510990144182d008dbb48
  | 7, 1 => 0x8e7b60388e7890e98bf27ac28a2872cb85ca60258387b1bc837dbab68203566881889d9381454d018112a5437fe9b84c7fa40e6c7f3856a27ec1478a7d448c217c8fff5c7bde9db27857196b7853142b7620d9db73d431867353b39b71c84d1a70aa25dc6f4cd47b6e9aaffb6dfce96c6ccdcd166bca2ef06b2fc32c67d2fe1a67219c7066c97f4060e5074d5f507eba5c83587a5af4206158808c99583c4bcf55d9e0475494817d53e95e62522bbfd4517a5e2a4f45f8dd4e9c2b0e4dccdb544b8a6aaa4b0f74944ae581bd49b826cb49ad0c0e4216cb1f40a89afb3ff40e363fe1c5723f84ea353f42ac8c3d1f024d3c6da0a33c08d0233b576e793adc66a7
  | 7, 2 => 0xec19ac9cdf16e2f0df0f4657dc9e6a1ed975ad84d4ab1eebd3887c6dd37ae575d2cd7a05d08351f3cec1e1d5cc3fac67cb56f506c4999bc2c400a038bf416c0cbd5bebfeb9c6c625b4f1925eb1c4b535ae962dd4abc90794aba98c89aa585641a8d480a0a892be35a8076183a7be4e76a56115f2a53a3b439e1212839836724195c5d5f0955b465394d83cf58ebfa102
  | 8, 0 => 0x9836724114de6d04
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xc79e
  | 4, 0 => 0x95239ebf54c4cd9ecdc3ccc79ec7919f00cc29c3c09ec47dccc99ecdc3955ccec8c2c6c4ccc0834383849f95cac3acc0439ea523bf830783c4ab9e9e95c0af92
  | 4, 1 => 0x2bcc2f9f159c2bc39eca5d9e42cdc5cd9e42cdbfc1cc64c3bf669e2b
  | 5, 0 => 0x737e837362005f9f2b5fb7019e77a85f80150d069e9f594942901265819285961a9e2b953e8ba70a554207427c547e015d282b911702839e92a09e01ca832379
  | 5, 1 => 0x923282b6f2b4a9e0e8973a503af5802835a9e9e6e6476902343038f425494a79f22002f438b33642b89812351751005bc00cc01a00b416329298e5466479e22
  | 5, 2 => 0x42519a2b2e15ae5e79732a9d502bb16b9e959e25caaf9c949e9e0903baccaf889ea11490085d6696af07618ab8652923969c292b89731457a70379b42371939c
  | 5, 3 => 0x1ab78396011293279c9600319e066fa790a1cbad7673955e0495955d070121239f9292920e5171809c28a08d525f9287b95942052b2b31079528a4225f2e956e
  | 5, 4 => 0x9692662350a25585950522431aa842229f64b24e2f43530fa580910c833d6e1223145d80005495234c619383939500251a1529294233739e75ccb39e73030077
  | 5, 5 => 0x6701759f01011a2268926d2f56598b0b0096079c95af319ebd92829ea2b39595308db89fcb002315cd4e59924dbe22b5a99e944e6fb38375338e9b28561a959e
  | 5, 6 => 0x1a7695640b01909e2b8f085951929e9e5d4222aa669e75504e53098e94096f7c505b91647c5d8665a389553d7054791abb079983009e859f0ba62373420e0506
  | 5, 7 => 0x58442cb23cd2b5394664b76644e156f94236c234f7f22064401549e959e89768b9281079e24429c982b849e8315098e9214836f9f617e710879b5509f92969f
  | 5, 8 => 0xa073199c9c955d56cb9e4c8d8b14559353956e4392427508935d2a8e9e220e5564ae95959ea1858c31429d8e9c0e9e92922365930e9eb5950397007b892f7323
  | 6, 0 => 0x290703060324291064017507076901070b9307283c0a45020508035e010000073e07369c222302297a33150da023050d29080b1a037803690501237203334e29
  | 6, 1 => 0x7000d1415035241151c6a06240d0b29b52b2f23430300333e0323170b10230000300b448b2b780b4629053e333e0b173923300b12443b2f233e000343073654
  | 6, 2 => 0x2a032b232e4223082f3343339d030b00233b00372b0007241d520e3e033703611e3415370f09933e082f052329235f0c030708370b2346012a1b07492400360c
  | 6, 3 => 0x72303332b0039724e0393332b230305246f290103073e44003e1b280073152415153307291a23091123070322b5102f792906233c010b2a236e230133434307
  | 6, 4 => 0x32325232b093354082433032d4cb62307433113032313430e25662f2f48439200290703330093003b0033141c6e0700151d610136241d034cb678151629003e
  | 6, 5 => 0x31373f141b529c3316130424661b0724070122231d010723222b932b00089213235e75b502031a44290702030b0c43052a4308010b6a2303434e10332f0b762b
  | 6, 6 => 0xb07836742f074307293e2200548f171c340315271512022993035f07072e4224330503372b2a3c0b420040330b053c0b463e5d3e431d2a06360e0133291b3605
  | 6, 7 => 0x309430200025d230000070c2a8d31002300730c660c052f0b5e1b9c4c36333714052f23431536900c10370f9260332333030500077613001302171d291d0d23
  | 6, 8 => 0xd02444207000b36290014af1b2f22072476b5230000010b0e29153303050736004350431d332a336a24030733232e2503051e1b430302241b07b09592083300
  | 6, 9 => 0x1b233e1c6054741d231b4e226f51795e25091429432474009d011115432e0b92429523154e330b6f1c36030b222f0523b03e2a36020b0b543b17231e43005d8f
  | 6, 10 => 0x3d236a0c0103375d931b02220c0d362d662d0b4229002429280b7136316a15232e1c3318622300091429430b1a42005e07012f0b462b19360105435323239043
  | 6, 11 => 0x1432f360b693e0105103e2b02194324008ba0233d01062405151303073301032324952a272437224490930b0b092f1d923b0802240b02003029022e03900d23
  | 6, 12 => 0xd1024332305165d23310165730902002433310032339c9c360e3b240b290b05150d330c030b3039432225622b0325102e3e330b3e0b3008652f390736232433
  | 6, 13 => 0x10c3e39242644233a0105310303463712033636070513000310029c23251346294322020036241a3610221c031b1c087902660107a02823290800431b032316
  | 6, 14 => 0x4209387302014203293d2c22070035339243230822412801
  | 7, 0 => 0x1022405390b46010213020003030324000301030d330736011d0d01030000013705010b0101010103330339021d0307073600010b4603390202052402110b03
  | 7, 1 => 0x1010c2446030001012303400b050b000101243623000c2400010224020502030023002402002301010324010105030000130b05023e1f012301010101010424
  | 7, 2 => 0x1073603050003010d000202013e20013903011324022307330024030202030201100123
  | 8, 0 => 0x201
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_274 roots_274 6 s ws hint
  | 1 => checkCutEntry dom_380 roots_380 7 s ws hint
  | 2 => checkCutEntry dom_547 roots_547 7 s ws hint
  | 3 => checkCutEntry dom_598 roots_598 6 s ws hint
  | 4 => checkCutEntry dom_615 roots_615 8 s ws hint
  | 5 => checkCutEntry dom_619 roots_619 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_620 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_274 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_380 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_547 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_615 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_620 == dom_620) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_620 goalM u ys) : RunD dom_620 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_620 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 84 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_264 : ∀ i, 264 ≤ i → i < 284 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 284 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split z5_216 (range_split z5_240 z5_264))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 336 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split z6_168 (range_split z6_192 z6_216)) (range_split (range_split z6_240 z6_264) (range_split z6_288 z6_312))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 74 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 74 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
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
def RootG (s : Nat) := ((roots_620.map (· &&& dom_620)).sublists.all
  (rootCheck dom_620 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_620 roots_620 goal_620 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_620

theorem low_620 : Lower dom_620 roots_620 goal_620 9 := S_620.noCircuit

def dom_621 : Nat := 0xffffffffffffffff
def goal_621 : Nat := 0x225022502250f0f0
def roots_621 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_621 : Lower dom_621 roots_621 goal_621 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_620

def target (x : Fin 6 → Bool) : Bool := (2472513922994860272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_621.testBit r.val = true →
    roots_621.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_621.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_621, Avail mask256 roots_621 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_621 hfan 0 roots_621 roots_621 rfl hsup0
  set out := (execN C.gates roots_621).getD C.output 0
  have hout : out &&& dom_621 = goal_621 &&& dom_621 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_621.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_621 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_621 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_621).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_621)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_621).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_621 &&& mask256 = dom_621 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_621 = goal_621 &&& dom_621 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_621, hd63, hout]
  have hncT : ¬ IsConst dom_621 goal_621 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_621 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_621 roots_621 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_621, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_621 roots_621 0 roots_621 from rfl) hwsD
  have hL := low_621 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126731__k10_aux

theorem PEqualNP.Outside.V_meta_126731__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2472513922994860272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2472513922994860272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126731__k10_aux.upper, PEqualNP.Outside.V_meta_126731__k10_aux.lower⟩
