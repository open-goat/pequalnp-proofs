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
namespace PEqualNP.Outside.V_meta_127020__k11_aux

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

def dom_39 : Nat := 0x11001100110011
def goal_39 : Nat := 0x100100011
def roots_39 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_39
def pairsG : List (Nat × Nat) := [(16, 20), (52, 20), (36, 32), (36, 4), (16, 0), (48, 32), (16, 4), (36, 20), (48, 20), (16, 32), (36, 0), (52, 32), (52, 4), (48, 0), (48, 4), (52, 0)]
def r1sG : List Nat := [0x10, 0x34, 0x24, 0x24, 0x10, 0x30, 0x10, 0x24, 0x30, 0x10, 0x24, 0x34, 0x34, 0x30, 0x30, 0x34]
def r2sG : List Nat := [0x14, 0x14, 0x20, 0x4, 0x0, 0x20, 0x4, 0x14, 0x14, 0x20, 0x0, 0x20, 0x4, 0x0, 0x4, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x101010000000, 0x242424000000, 0x303030000000]
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4796827c8572076baae8ec99059d85f8dc8e6ba62972e652d18e8201b5e8d6302f9b58b01e72fcb
  | 4, 0 => 0x62972e6501e72fcb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x9633654383138753650386536303851383238633
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2200220002000310011000000008800800088008440000004400020002000200021000100000000008000800080008400000004000000022000000220000000110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffdaefffffb739c8e9c8e63716371048c0251
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xae340a2451cb018351cb0000ae340000fe7cf5db
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 53 (i % 16)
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
def RootG (s : Nat) := ((roots_39.map (· &&& dom_39)).sublists.all
  (rootCheck dom_39 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_39 roots_39 goal_39 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

def dom_40 : Nat := 0x1111111111111111
def goal_40 : Nat := 0x1100010111101111
def roots_40 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_40 : Lower dom_40 roots_40 goal_40 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 16, 24)] (by decide +kernel) (by decide +kernel) low_39

def dom_58 : Nat := 0x1111111100000000
def goal_58 : Nat := 0x1100010100000000
def roots_58 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_58
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (48, 56), (36, 32), (44, 40), (48, 32), (36, 60), (48, 60), (44, 56), (52, 56), (48, 40), (36, 40), (52, 32), (44, 32), (36, 56), (52, 40)]
def r1sG : List Nat := [0x2c, 0x34, 0x30, 0x24, 0x2c, 0x30, 0x24, 0x30, 0x2c, 0x34, 0x30, 0x24, 0x34, 0x2c, 0x24, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x38, 0x20, 0x28, 0x20, 0x3c, 0x3c, 0x38, 0x38, 0x28, 0x28, 0x20, 0x20, 0x38, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x242424202020, 0x2c2c2c202020, 0x303030202020]
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b772c7241f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000004400440000000002020202000000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x96a62111fb5b04a4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x43c7cfd700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_58.map (· &&& dom_58)).sublists.all
  (rootCheck dom_58 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_58 roots_58 goal_58 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 4 := S_58.noCircuit

def dom_59 : Nat := 0x1111111111111111
def goal_59 : Nat := 0x1100010111101111
def roots_59 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_59
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (16, 20), (16, 24), (48, 56), (52, 20), (36, 32), (36, 4), (44, 40), (16, 0), (48, 32), (44, 12), (36, 60), (16, 56), (48, 60), (16, 28), (16, 4), (36, 20), (44, 56), (52, 56), (16, 8), (48, 40), (44, 28), (52, 28), (48, 24), (48, 20), (36, 40), (16, 32), (36, 12), (36, 0), (52, 32), (44, 32), (44, 8), (52, 4), (44, 4), (48, 0), (16, 60), (16, 40), (36, 56), (16, 12), (36, 28), (48, 28), (44, 24), (52, 24), (48, 8), (44, 20), (48, 4), (36, 8), (52, 40), (52, 12), (52, 0), (44, 0), (36, 24), (48, 12), (52, 8)]
def r1sG : List Nat := [0x2c, 0x34, 0x10, 0x10, 0x30, 0x34, 0x24, 0x24, 0x2c, 0x10, 0x30, 0x2c, 0x24, 0x10, 0x30, 0x10, 0x10, 0x24, 0x2c, 0x34, 0x10, 0x30, 0x2c, 0x34, 0x30, 0x30, 0x24, 0x10, 0x24, 0x24, 0x34, 0x2c, 0x2c, 0x34, 0x2c, 0x30, 0x10, 0x10, 0x24, 0x10, 0x24, 0x30, 0x2c, 0x34, 0x30, 0x2c, 0x30, 0x24, 0x34, 0x34, 0x34, 0x2c, 0x24, 0x30, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x14, 0x18, 0x38, 0x14, 0x20, 0x4, 0x28, 0x0, 0x20, 0xc, 0x3c, 0x38, 0x3c, 0x1c, 0x4, 0x14, 0x38, 0x38, 0x8, 0x28, 0x1c, 0x1c, 0x18, 0x14, 0x28, 0x20, 0xc, 0x0, 0x20, 0x20, 0x8, 0x4, 0x4, 0x0, 0x3c, 0x28, 0x38, 0xc, 0x1c, 0x1c, 0x18, 0x18, 0x8, 0x14, 0x4, 0x8, 0x28, 0xc, 0x0, 0x0, 0x18, 0xc, 0x8]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x101010000000, 0x242424000000, 0x2c2c2c000000]
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 36
  | 5 => 28
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1817d31e
  | 4, 0 => 0xfbefaffdf074b14cef9a1032e8951503d936fa25d77fb34dd3985309cfacce54ccf5e341b122e943aca35a2e9d27230290c9d7ce8fc6fbeb8890cd19880d518f7e53b4dd7222d34669bd5ef456b86ee3520760e24e11066c4c9f12444c7bcffa40fcc20a3bbb95d431185b822fc2b4012fa5a4882c666c211ce827af17246249168cae00128e76710851d1c60532299d
  | 5, 0 => 0xfcfdb681f09bd3b4ebd62e85e8951503da06ee80d3febf1ac93072b3b384ab33980d04459559ec0890cbf55b8a6aa1578890cd19872987d57ddc8d887b30a60267c4e58551e62efb4211f51b33ee5eda321a78e32f7d8ad62c666c2127253feb1b2067e014f038610c28b798099c5c18
  | 6, 0 => 0xd3febf1a729331ec
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x113cb3
  | 4, 0 => 0x54f2c847153c7454d201471954f478f20243cc08147113c8454810147143c847953c8471030247553c8454f200454f248471540c43cc2c24
  | 4, 1 => 0x54f2ca46153cc479520447113cc470d205454f309470d20243c808147953884708102454f20147943c84710202471654f4715408479754f4
  | 4, 2 => 0x5523cb47953484715203470f2024
  | 5, 0 => 0x153c8050070f302479c54f214071520447154cf315f7153c857153cc2d5c5d53cc581c54f215c6d53c8501e54f210054f301471a54f315c5523c857153c8155c54f3085
  | 5, 1 => 0x7153c8194054f30b47153c8094070f20247153c805407153c847154cf215c5523cc501c54d211c5d53c857153cc295c54f3025
  | 6, 0 => 0x7153c847153cc4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880088008804400440004000402200000022000001010101010101010808080800000000404000004040000020202022222222210101010101010108080808080800004040404000000002020000020200000110011001100110088000000880000000444400004444000000022222222000000010101010
  | 1 => 0x88888888880088044444444040404062222222020200011111111000000008888880088888804444404044444042222202020202021111101000000000888808088888080c4440404040404062220000222200011110000010100008888000000000004404440444044406202000022020001100111111001111
  | 2 => 0x1111111111110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x10480b008812022090160110240400000000000005fad47f4ce19e3bf5a8fe99c33c71c2009022000890295c0598f30e2052b80b31e61c40a5701663cc388148200c8110410295c0598f30e77dbfa7fbbf6feceb5749773cc7c629516d1186704000580408d10600000000000000
  | 1 => 0xfffe9fefdcbbe7fffffffffffffffffffffffffffffff4ff7ee5df3defd7f97fbde7ffffffffffffffffffa7fbf72ef9ffff4ff7ee5df3ceb5749773cc7d9d6ae92ee798fb3ad5d25dcf31f675aba4bb9e63eceb41487508864a1daf62dd7bc750295c0598f30e18a545b44619c1
  | 2 => 0x7fffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe73fe22bf9f2374671c414f1c46c807a800e6780da2639612c3d8a70000200000a006008c400b0b409fffff7ffffd7fe5d9c69ed3c27582218c19a584ab004018330b09540806200086100c0c600eea0306e400400004040049bf42bff0c43f03f7fc799e9c55622638612c388a4
  | 1 => 0xe73fe3bbf9fab77671e7b4f1dd6c8863866963aad810070cc2c7553e77fe22ffdf27ec9bf584f3fe2fd131eb0967fc5b800050000c7013bb7ef3dffdeeff7671e7b4f1dd6c817a801e7781f900c50010c701b0000a00018e027fe7fe7f7f3fd6c807a800e6780dffdffffdfdffdb
  | 2 => 0x112f70cfeef57f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x481011c202284045080081000c202184002880021010420000008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 33 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 33 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 33 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 33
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
  | 4 => 27
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe7f8e73fc577dbceb338516e0572c8bdbed9389d3febf1ace5726d3cafadef3b5b8d51bb52120d2b4aa18dfb23b27a19d140145980d044597cdba9c872987d57b30a6027997fad9729331ec6e141a7969010d284b37cd0038622ac736a177172e5b6ebd27253feb19c518d4
  | 5, 0 => 0xf07aa1cdefd9b35ede3ec524d0aeebb5ce11fda8804b5e4a7cd337f6789b6152729331ec69d022d7636f00075145408c4a69f4f636a177171edfd11c19c518d4037515a8020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x309354922288038a3313363c6b7
  | 5, 0 => 0x3203021033200000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_40 roots_40 6 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_59.map (· &&& dom_59)).sublists.all
  (rootCheck dom_59 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_59 roots_59 goal_59 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

def dom_94 : Nat := 0x5000500050005
def goal_94 : Nat := 0x4000500000001
def roots_94 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_94
def pairsG : List (Nat × Nat) := [(18, 50), (2, 34), (48, 50), (2, 0), (16, 0), (48, 32), (2, 50), (16, 50), (2, 32), (48, 34), (18, 34), (16, 32), (18, 0), (48, 0), (16, 34), (18, 32)]
def r1sG : List Nat := [0x12, 0x2, 0x30, 0x2, 0x10, 0x30, 0x2, 0x10, 0x2, 0x30, 0x12, 0x10, 0x12, 0x30, 0x10, 0x12]
def r2sG : List Nat := [0x32, 0x22, 0x32, 0x0, 0x0, 0x20, 0x32, 0x32, 0x20, 0x22, 0x22, 0x20, 0x0, 0x0, 0x22, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x101010000000, 0x121212000000]
def goalM : Nat := goal_94 &&& dom_94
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
  | 0 => 0x2224feb5954b6ab4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c546c7b938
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_94.map (· &&& dom_94)).sublists.all
  (rootCheck dom_94 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_94 roots_94 goal_94 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 4 := S_94.noCircuit

def dom_95 : Nat := 0x505050505050505
def goal_95 : Nat := 0x504050505000101
def roots_95 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_95 : Lower dom_95 roots_95 goal_95 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 16, 24)] (by decide +kernel) (by decide +kernel) low_94

def dom_112 : Nat := 0x5050505
def goal_112 : Nat := 0x5000101
def roots_112 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_112
def pairsG : List (Nat × Nat) := [(16, 24), (18, 26), (10, 26), (2, 0), (16, 0), (10, 8), (16, 26), (2, 26), (16, 8), (10, 24), (18, 24), (2, 8), (18, 0), (10, 0), (2, 24), (18, 8)]
def r1sG : List Nat := [0x10, 0x12, 0xa, 0x2, 0x10, 0xa, 0x10, 0x2, 0x10, 0xa, 0x12, 0x2, 0x12, 0xa, 0x2, 0x12]
def r2sG : List Nat := [0x18, 0x1a, 0x1a, 0x0, 0x0, 0x8, 0x1a, 0x1a, 0x8, 0x18, 0x18, 0x8, 0x0, 0x0, 0x18, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x101010000000]
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x889112a078668e32
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000140014020202021010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x95532224feae0151
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46c7cfe700c6ff39
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 27 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_112.map (· &&& dom_112)).sublists.all
  (rootCheck dom_112 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_112 roots_112 goal_112 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

def dom_115 : Nat := 0x505050505050505
def goal_115 : Nat := 0x504050505000101
def roots_115 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_115
def pairsG : List (Nat × Nat) := [(18, 50), (10, 42), (16, 24), (48, 56), (2, 34), (18, 26), (48, 50), (10, 26), (2, 0), (16, 0), (48, 32), (10, 8), (2, 50), (16, 26), (48, 58), (2, 42), (16, 56), (18, 58), (16, 50), (10, 58), (2, 26), (2, 32), (16, 8), (48, 40), (48, 34), (10, 24), (18, 24), (48, 24), (10, 34), (18, 34), (16, 32), (10, 40), (2, 8), (18, 0), (10, 0), (48, 0), (16, 58), (2, 58), (10, 50), (16, 40), (48, 26), (10, 56), (18, 56), (16, 34), (2, 24), (18, 42), (48, 42), (2, 40), (18, 32), (10, 32), (48, 8), (18, 8), (2, 56), (16, 42), (18, 40)]
def r1sG : List Nat := [0x12, 0xa, 0x10, 0x30, 0x2, 0x12, 0x30, 0xa, 0x2, 0x10, 0x30, 0xa, 0x2, 0x10, 0x30, 0x2, 0x10, 0x12, 0x10, 0xa, 0x2, 0x2, 0x10, 0x30, 0x30, 0xa, 0x12, 0x30, 0xa, 0x12, 0x10, 0xa, 0x2, 0x12, 0xa, 0x30, 0x10, 0x2, 0xa, 0x10, 0x30, 0xa, 0x12, 0x10, 0x2, 0x12, 0x30, 0x2, 0x12, 0xa, 0x30, 0x12, 0x2, 0x10, 0x12]
def r2sG : List Nat := [0x32, 0x2a, 0x18, 0x38, 0x22, 0x1a, 0x32, 0x1a, 0x0, 0x0, 0x20, 0x8, 0x32, 0x1a, 0x3a, 0x2a, 0x38, 0x3a, 0x32, 0x3a, 0x1a, 0x20, 0x8, 0x28, 0x22, 0x18, 0x18, 0x18, 0x22, 0x22, 0x20, 0x28, 0x8, 0x0, 0x0, 0x0, 0x3a, 0x3a, 0x32, 0x28, 0x1a, 0x38, 0x38, 0x22, 0x18, 0x2a, 0x2a, 0x28, 0x20, 0x20, 0x8, 0x8, 0x38, 0x2a, 0x28]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x101010000000]
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 9
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeaaa6bdee5f76e57d2613793d0d856a9c2883e40962810b487ff54454b2a0fba0d863f3a
  | 5, 0 => 0xd2fd553f87ff54456a067f6b10d86e84
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x97434a9634a932497304a7314b9754a9734b9734a7514
  | 5, 0 => 0xa97540a9734a97535a98755
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a0202020341414140000000282800002828000504050405040504a000a000a000a014000000140000020202020202020240404040000000020202020202020201400140014001400028280000282800000005050505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x489330938acc98110420260111236b6cd36e3b336dbb667b63a99b30404892410110400000000000002ddb33db1d4cd980000000000000489330938acc99f7f6edb7dfddf494932c91c4cc97bbef7f67fbbb7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffdffffdfbebfcfbbc3c6bf516c80bb8070fb876fcfff1bfdff8fff9ef631db7d15c405cc0386d82b1034b8188f7879a06870310ed053bf2d1f9dc21e180c2139c4905d477f447f8f047890c110f0e502ba4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 12 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 0 = true)
def wireS (i : Nat) := if i < 12 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 12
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
  | 4 => 6
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f35a86cd830f56f511d5f388d1bd657a31bc89902
  | 5, 0 => 0x73562fac
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60a
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 4 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 5 s ws hint
  | 2 => checkCutEntry dom_112 roots_112 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_115.map (· &&& dom_115)).sublists.all
  (rootCheck dom_115 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_115 roots_115 goal_115 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

def dom_144 : Nat := 0x5500000055
def goal_144 : Nat := 0x4500000051
def roots_144 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_144
def pairsG : List (Nat × Nat) := [(36, 38), (2, 6), (2, 34), (2, 0), (36, 32), (36, 4), (2, 38), (36, 6), (2, 32), (36, 34), (2, 4), (36, 0)]
def r1sG : List Nat := [0x24, 0x2, 0x2, 0x2, 0x24, 0x24, 0x2, 0x24, 0x2, 0x24, 0x2, 0x24]
def r2sG : List Nat := [0x26, 0x6, 0x22, 0x0, 0x20, 0x4, 0x26, 0x6, 0x20, 0x22, 0x4, 0x0]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x20202000000, 0x242424000000, 0x242424040404]
def goalM : Nat := goal_144 &&& dom_144
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8ab4457a
  | 3, 0 => 0xc7236f3bb2d4a03ea815799fa3a190689f042e0883a7b5de834a9501797d21d5710a67396a4a11ff69ecf1226858e80b610a7621594dedea4f1a65a64efb442c436e473e3c9dabb033387ed73330b9c92e4a22b22abd62e82a81f950298d6d1326c5b61824056f011db4b1051c445a4719dadaf80aa7cb2202e6b668
  | 4, 0 => 0xf8194bd7e9ebfe41d4acf9aac575a3f0af0365d2a646e105971097a095a5c1f38630421a834a95017b42302f796efee26b1130796a4a11ff69ecf12267fd935f61e48c505ea848aa5afacacf5a7c7efd59d6542757d9c6cc5504cd514a18b5f7498e451e4380be1c4180dd9e40de3b9d4078b0483e186dcf366cfcc336609bf33584cf75336817f12f774873268dfb3d24bac9f024056f01214397ae1f743c711d1223c11b7cd51e19dadaf819b03c921549a8680fce3b170aa7cb22061698920349a22002e6b668029f6650
  | 5, 0 => 0x834a950169ecf12261e48c50268dfb3d24bac9f00aa7cb2206169892
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7942
  | 3, 0 => 0x9d850da511369604e17cb39dd50e170a385424da503369434da544384b20e1505375a2ce17d4385420dd6943
  | 3, 1 => 0x2169537dd50e5614375420d951232c810e168b37d410e2694350810e169439d82ce67d4385a40e14c83
  | 4, 0 => 0x85a50b486069440212c8386050f485a2c849a1508495a50f40217d4385a501485f694485c68b4021508385a508485a60b401d69438543c84
  | 4, 1 => 0x8e1694485a2ca49a165449e1814485420746985044698512485a50c485a654485a50a486068b485a5d449e15084854204492169448544884
  | 4, 2 => 0x86050849e168b4860692485a50249e169446942c4402168b385a3cb486068f4854206401420430216943a21694485a50f485a50046965044
  | 4, 3 => 0x85a50e485a61446da5044
  | 5, 0 => 0x2168b3021694385a50f485a50b48606944021508385a5084
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80000000810000000000a8000000011000000552200000022400000004028000000a85000000050a000000001000000010080000002800000005500000000a800000001400000000220000000011
  | 1 => 0xa8000000a15000000102a000000005100000051a0000000ab400000014280000002050000000008a0000008b100000015620000002a44000000448800000009100000000200000002ac000000044
  | 2 => 0x5500000054aa000000a15400000112a800000205500000011aa0000000b5400000006a800000005400000054
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xab1fffab1ab154e54e00054e54e54e54e00054e000
  | 1 => 0xab1ab1ab1ab1fffab1ab1ab154e54e54e54e54e00054e54e
  | 2 => 0xfffab1fffab1ab1fffab1ab1fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc3041314dbad38420f3cb1c314204918caa4a24a2082c28
  | 1 => 0x6e72c7245dfbceb4e30c3041bdfeef6e72c7245245ceb0c3
  | 2 => 0x7f77f73d73d7f7db5db5d3556e7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 39 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 41 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 41 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 41 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 41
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_144 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_144 == dom_144) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_144 goalM u ys) : RunD dom_144 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_144 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z3_24 : ∀ i, 24 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_144.map (· &&& dom_144)).sublists.all
  (rootCheck dom_144 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_144 roots_144 goal_144 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_144

theorem low_144 : Lower dom_144 roots_144 goal_144 6 := S_144.noCircuit

def dom_145 : Nat := 0x55005500550055
def goal_145 : Nat := 0x44004500500051
def roots_145 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_145 : Lower dom_145 roots_145 goal_145 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000550000, 0, 16)] (by decide +kernel) (by decide +kernel) low_144

def dom_148 : Nat := 0x55000000550000
def goal_148 : Nat := 0x44000000500000
def roots_148 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_148
def pairsG : List (Nat × Nat) := [(18, 50), (52, 54), (16, 20), (18, 22), (48, 50), (52, 20), (16, 22), (18, 54), (16, 50), (48, 54), (18, 20), (52, 50), (48, 20), (52, 22), (16, 54), (48, 22)]
def r1sG : List Nat := [0x12, 0x34, 0x10, 0x12, 0x30, 0x34, 0x10, 0x12, 0x10, 0x30, 0x12, 0x34, 0x30, 0x34, 0x10, 0x30]
def r2sG : List Nat := [0x32, 0x36, 0x14, 0x16, 0x32, 0x14, 0x16, 0x36, 0x32, 0x36, 0x14, 0x32, 0x14, 0x16, 0x36, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x343434141414]
def goalM : Nat := goal_148 &&& dom_148
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdd4ddf2121e47d6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000140000001400002200000022000011000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba3228220489fb76
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b93f6eeebdb1424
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_148 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_148 goalM u ys) : RunD dom_148 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_148 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_148.map (· &&& dom_148)).sublists.all
  (rootCheck dom_148 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_148 roots_148 goal_148 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_148

theorem low_148 : Lower dom_148 roots_148 goal_148 4 := S_148.noCircuit

def dom_153 : Nat := 0x55005500550055
def goal_153 : Nat := 0x44004500500051
def roots_153 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_153
def pairsG : List (Nat × Nat) := [(18, 50), (36, 38), (52, 54), (2, 6), (16, 20), (2, 34), (18, 22), (48, 50), (52, 20), (2, 0), (36, 32), (36, 4), (16, 0), (48, 32), (16, 22), (2, 50), (18, 54), (2, 38), (36, 54), (16, 50), (48, 54), (2, 22), (36, 6), (16, 4), (2, 32), (36, 20), (52, 38), (48, 34), (18, 20), (52, 50), (18, 6), (48, 20), (52, 22), (18, 34), (36, 34), (16, 32), (2, 4), (18, 0), (36, 0), (52, 32), (52, 4), (48, 0), (2, 54), (16, 54), (48, 22), (2, 20), (18, 38), (16, 34), (36, 50), (16, 6), (48, 38), (36, 22), (18, 32), (52, 6), (48, 4), (18, 4), (52, 34), (52, 0), (16, 38), (48, 6)]
def r1sG : List Nat := [0x12, 0x24, 0x34, 0x2, 0x10, 0x2, 0x12, 0x30, 0x34, 0x2, 0x24, 0x24, 0x10, 0x30, 0x10, 0x2, 0x12, 0x2, 0x24, 0x10, 0x30, 0x2, 0x24, 0x10, 0x2, 0x24, 0x34, 0x30, 0x12, 0x34, 0x12, 0x30, 0x34, 0x12, 0x24, 0x10, 0x2, 0x12, 0x24, 0x34, 0x34, 0x30, 0x2, 0x10, 0x30, 0x2, 0x12, 0x10, 0x24, 0x10, 0x30, 0x24, 0x12, 0x34, 0x30, 0x12, 0x34, 0x34, 0x10, 0x30]
def r2sG : List Nat := [0x32, 0x26, 0x36, 0x6, 0x14, 0x22, 0x16, 0x32, 0x14, 0x0, 0x20, 0x4, 0x0, 0x20, 0x16, 0x32, 0x36, 0x26, 0x36, 0x32, 0x36, 0x16, 0x6, 0x4, 0x20, 0x14, 0x26, 0x22, 0x14, 0x32, 0x6, 0x14, 0x16, 0x22, 0x22, 0x20, 0x4, 0x0, 0x0, 0x20, 0x4, 0x0, 0x36, 0x36, 0x16, 0x14, 0x26, 0x22, 0x32, 0x6, 0x26, 0x16, 0x20, 0x6, 0x4, 0x4, 0x22, 0x0, 0x26, 0x6]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x101010000000, 0x121212000000]
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 5
  | 4 => 145
  | 5 => 240
  | 6 => 44
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde289aaf8ca99a118c2b6a24860b9d021ad8df77
  | 4, 0 => 0x6aa84a406a9a363d6a4f01ee67e5029b667dfe85632f2d695f97f65e5f855fb25d8cc8ef5cf780ee5b3f0c175ab87f6e580f2e195807327e563331a75324ca7952b72388513688d550e08b4a5071564d4e72948f4e70526a4b875df24a1fd6dd4707e89a432fc1f841ebc78d414db4ae3a3d576838ebced738e465f636d0d91b348b7baf31bf9efc2daf170f2bd60b26272a864926db153e2694f10226289c4b26083fe12545525e218057f620bfc6e720a308a01d5136ce1d091a251b9204171b29d68c18d3d21c1858ea94111bbee20fef25e30c4080eb0ab9013108956aa607a7fc6906baea7a05f3e93503a59d68039c3d1802593ce901d88275003b5451
  | 4, 1 => 0xe40570c9e33f33abe1e1da3eda3e5dfbd6e3147fd64d4363d4f7595ad4dc5447d1ae40c7cc33d94acc04eecac9dd8e88c6ecde08c20a38c2bea2dddfbbf49244bbe67e41bb9b49f2ba855975b94d8d1ab6ca36f4b5405138b4a7a131b2595564b24ff514b187fd74b10cf4e5aeef0c4dae43c8f2ac6bb627ab9b8908a95b761da80df915a7e73a34a77f79aba492dfc6a22cd34ea13e42fb9b6c1ee1988281dc974535ef935096c492d2e2a392b928c59299fcb290b3d3cb9095923a8b899f6c88f215f78660e6a88596cc7b84d436d67b179b287ae79146775487e576cdd34476838de97506cb0d720c0eeb70bdf0be6dd941716c62bcee6bcf0d856b88f76a
  | 4, 2 => 0xffea40d1ff610e6ffae6cc8ffaad0f28f85458a0f75d73aff71f7f35f28a8afff09f7f89eaf62a61ea7da501e9cec9e0e95177dee8917df3e7981df2e7858746e49cdec8
  | 5, 0 => 0x41500b2f3ed4cc1d3e3882cb3c92520a3bfb95083a3c159637d6e95537bc2e7c3728f2e235e32b4f347141ab344af0a333f46ab0328531e130e9d2cc2f17a9802d33b6432bd60b262a52cc7b290ccd512810eed527e44213277c99752643a15e24e73a0d2470c3d5225c693d1ea2f8901de444a61d1004a51af5afa71a77137e18bfce3717206e2514b95c7514a6f5471341bad210c00ac80e8a75e50dbdb1430db4da7f0d532f5d0d23f4020caf28a80c9b61b40c9294170bf184be0b891b6e0b0e14bd0a99d51e0a43b59708956aa6088c030708641918084b254b074b98d505c0578f059952620549e157048608fa018e450e00f478f100b82b4c00221863
  | 5, 1 => 0x89304ae989087680872f735386db5a4e8382c7cb827f44d88063f1847f1ec46e7d7bb08a7d22532a7c453c637a5915557a29ed5c795d36d979308a1778620013768e1f957506cb0d721e59c97141aebc6fef40946f19350a6cf5cac66bc35b826b77c9c06aa4161769a5e33c686cb6296739d00b6562896b654c2c406517e2ba634302ef626a79d5620c52cc6096aacd607a7f475e703c065dfb70ac5d103cfa5cc6609f5b3f0c175b030ade59e1b2aa5897e0d956e59a66569f078155c353fe528e3875520473505010b54a4f339e834ee2eceb4e9373ee4e40d1df4e12af994c8719994b89641b47f52d2d4699781d45c6652c4576f4214433b1b641d8adcb
  | 5, 2 => 0xc387365ec36aa1cdc35aad43c28df6c0c2585b87be126de2bd9da288bd3e2de1bc71693fbc68927bbc192170bc06e759bb4f19b0bb23d8e3bad4e1a2b9c1ccb9b94d8d1ab8f76d93b886180fb82f75f3b73fbb03b717d114b6aed16fb5b3e24bb23bee02b16ec186afa830edaed5d05faed0b187ade303bbadaeba35ac8b541bac4f52e2abe7b237abd9da6aa8d7294ba7f6bae8a3da8079a3d5e392a3317909a2a9aa499fe41a7f9fdfbbf29f5ef79d9f2095b99e2911189e08184d9cd5ac1f9a0a160b9941753198ddaca0988b351994d7eb4c93f1ac529324f5cf92ebc43e925971a6908c04a88e0bb1f88de6523d8d085f278cb8ee1c8be618bf8b885d9a
  | 5, 3 => 0xfec46d46fd96a4e7fd33fa3bfcf489dbfb3ad195faeb608afa23714ff8b0bb81f890867ef84595e7f513c2ecf47a1d28f2e769b2f1306283f06cddbdef546051ee836655ed06a379ebda6a30e951f397e907ae3ce88af71ae53df456e510648ee3a5b9aae2a822acdf9d8ac8de7dd6f1dd3260c3dc201a7ddbe76e3fdb39876bd9b0325ed6305171d5e0e066d4f7595ad4cf0fcfd3cb2011d39af209d1c72264cf3fef46cd013b0ccb763560cb33f807c9ae4817c6c85ca5c6531311c640869f
  | 6, 0 => 0xff2f4bbff5222b96ee8df801ed06a379ecae0dafe1d84cacd5fb4918cdc32c6ac6128805bd9da288b9d88637b7bfafbfb6385b37ade303bba3d5e3929f7c71e19e5a2b7996f4e428908c04a88e9f8cac85bd89af84af011484926c83804afdb771488d9970456e53610786a85d3dccc25532392f541ff2e94e3029dd4de0b8d23e52eb7d359d7af434dc7bda347141ab23b77d241ff69354175ed009152dca9c0ee9ea8c0bf184be0b24ce3b03e5f12b
  | 7, 0 => 0x86e9c2f8359d7af4165a03e5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xc9721386f4c9cc9660d921207323193
  | 4, 0 => 0x991dd214931e09d48f1161d47ab108d488c962148e74c1248ed961d48eb0e8746ab110548e749104990509946ab108449905f214588448548eb121d4991e3214
  | 4, 1 => 0x828490548ef4c9248f1561d46a7490548ed161848ef5618464b0e8b4991d08745874c0548ac962148f1961948f0de9d464b1089490d562148ec0e9247af16194
  | 4, 2 => 0x7ab108448f058a148f18e9248ed1721484f561d48eb0e8e47ab0c8546ac8e9248ed561a48efce9248eb962149904e85490d4e9248eb0e8a48284283460b0e854
  | 4, 3 => 0x8cb0e854992e09d4991ce9848eb0c8943a5890548ebd61d48f04e8348ef562348e84c1247eb0e8548f04e9248cc961e48eb0e9748e8491048f04e8148eb12214
  | 4, 4 => 0x8cc961d498d5a19474b0e8548f196184991d81d47a7490545884c0548e7490743a48585482b0e8548f0dea146ab0e8d48ed5620490f562148ee8e9248ef561c4
  | 4, 5 => 0x8ed559d48ee561d48f0508148f0161d48f190924991df9d46ac909248eb0e9048e74909482c961d4971d61846cb0e854990508546ad161f45874385490d50924
  | 4, 6 => 0x992e0a14991d09843a487854991e09d4850561d48ed4d1249904e9946ab0e8449905f1d4992e321458744854991e31d47eb108548d0961d46ac93a148eb10974
  | 4, 7 => 0x6cb1085482749054588438548cc9621474b108548eb0e8848efd61d4991ce8748f0da9d47a84905490d561d4991dd1d498f561946ab108d488c961d48cb10854
  | 4, 8 => 0x84d561d498f9a9d47ac93a148ed109048ef561b48ef559d4991dfa148eb961d48eb0e8647ac909248eb109048e94e9248e849094827428347ab1185482c96214
  | 4, 9 => 0x8f0589d4
  | 5, 0 => 0x8ed509222a02647828523c17cb10a808eb0e8748ed59ac42ad56210a09402c3a2c2a4c6ab0e9958ef562118b1e0b4587563c17ab0eacb8eb0e8b58ef9aac3ab1debc588566476aa0eac76ac96215
  | 5, 1 => 0x9b1deac42b1daad587563b558749acc8f0562158e84e921eb1d61d2a2d664b6ab10ab558a108558ed5a2124b2a3b5588563bd589cea807ab0e8548f0562132ad509d241566476ab0eace8f0561d5
  | 5, 2 => 0xd592c42801a9d241523b86ab0ea808eb0e894971da9d24ad56233a155ab458842a808efd62148ed509218b1e0b53a4963b558a8eac782b0e9858ed5a2742b325b5688563b568a50acc8ed5a1d5
  | 5, 3 => 0x8ef561d12b3e3b5587560b558742ac7587490f58f0509d24ad561d0a0d663558a0eac76ab0e9b58ed561e18ad561d241563b558a0eac76a74a925011e32c4280239d243d23bd58842ac76ab0e825
  | 5, 4 => 0x8ed58ac3ab323b5508563b542482ac77ac96215011dd2c4291d61d322d63bd588492b55874a8558f19a2c42b1daac3a4563c158742acc8eb0e9656ad192c42af5ab2588540477a84924b6ab0e855
  | 5, 5 => 0x8f1a0ac3ab1ddb5587563ac42545ac778d561d58ed561d00b1deac4e85403d58842a476ed561d58ef5a2124a023c13a4926477ab0ea808eb1087498d562132b1e0b45885664758745ac15884e855
  | 5, 6 => 0x7ad16210aa020ac3a1523b53a6492cb8f0561d58f0562130b1d6283a5963bd689d0acc8ed5a215931daac3ab1da2c3c2d63b55874a2c76ab562158ed561d30b1daac3a3163c1587492d08f0561d5
  | 5, 7 => 0x8f0561d0eb1daac426d5aac42482ac76ab131d58ef56283ab323c16a7563b5588412c758a0e8b58f0561d2aa01aa12415003d64b10a008eb10894991da9d24b2e3b542495aac46842acd8ed561d5
  | 5, 8 => 0x991e0a13ab1e0ac421563b458745ac770d4e9257ad192c42b31aac3a1565b558842ac768b10895991da9d2ab1daac3a1563ba5874aacf8ef561d58ed5a2c32b1deb558655aac3a642ab558842835
  | 5, 9 => 0x991deac42b1daac3a7163c66ab0eac76ab0e8156ad161e0ab1dab1588540476a74924e8ef561d58ed541d24b1daac467563ac42645ab55884a8556ab561d0ab1dfb5587540475874c2476ab10915
  | 5, 10 => 0x1323c13a91e0be587563b55884c2cb8f1962158ed59ac3aad561d0a0963b5588462c77eb109d58ed561d06b2dab2588563bd78b0eac76ac961d5011d82c3a91daac3a4968476ab0ea808f050924
  | 5, 11 => 0x11deac3291daa13249664782b0eacb8f0562159d1da9d24b1daac4e75403558742a4c96d561d56ab141d0ab1dab43a4963bd6a7492ca8ed561d58f0561d32b1daac527566477ad10ac76a749115
  | 5, 12 => 0x931da9d24ad5a2c3a155eb558742a808efd61d48ef562842b1dfac507563b53a4862c76ab0e8758e84e9216b1e334587966476a8492c75874b0559b1daac42b1dd355875404158842a3568c961e5
  | 5, 13 => 0x11ce92168023c1587523c158a0eac75884e8755884e8b0ab1d61d2c49663558842ab76ab0e855991daa12aa023c6587523bd58742a808e74b1246ab10990ab39aac3a15403564b0ea4758745855
  | 5, 14 => 0x8ed4e920aa023ba587523b55884e2c77ab0e9258f19a2c3ab1e33d587563b558840acb8ed561958eb0e9216a0161d2c1523b54c7492b568c961d5011de9d2491daac46855aad58842a808eb10984
  | 6, 0 => 0x11daac4265404e8ed561d5011dab4587540477ad561d500023c1588500008ed561d49d1daac427580476ab141d5971dab4588580476ad161e5011daac425563b558a109d60001aac4215004c8ed561d5012e3b5588540476ab0e995
  | 6, 1 => 0x11e0b5587540476ab0e92500023b53a4900476ad1621500d56213a1563c16ab109d6011daac3a1563b55884e926011daac508540008ef561d4011daa13a4940008eb0e8b48ed56213a1580008eb0e964011d6213a2d404c8ed56215
  | 6, 2 => 0x11daac424940008ed50924011deb4588540008f0561d4991daac427580476ab1085500023bd5885004782b109d5011daac3a5540006ab0e854012e3b5587563bd6ad16216
  | 7, 0 => 0x23b5588500476ab0ea476ab109d5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000a00001000140010001408000802a802a810001000100010000aa000000aa0001140000011400008800000088000050000005500000a0000000a0000040000000400000002a802a8000000054005400000000a000a000000000440044000000002800280000000000055
  | 1 => 0x80008000aa00ab00010001000100880088008800891001100110000220022002000204400440004000488008800000001100100011001022002000220000440000004400008000800080008100010000000000a000a00aa00aa14001400140014280028000000005000400050004
  | 2 => 0xa200a0002200014001440140014680028002a802ad0005000500050a000a000a0008140014001400002800280020002050005000000000a0008000a000811401140114011628022002280224400450044004588008800aa00ab10011001500152200220022002241004100410041
  | 3 => 0xaa00a000aa000154014000000002a8022002a802255004400000000aa002200aa000154004001540042a8008002a800055000500550005aa000000aa00ab54000001540142a8000002a800054005400540054a800a80088008950015000000002880288028002851005000510050
  | 4 => 0xaa00aa00aa008954015401540002a802a802a002a55005500500050aa00aa0088008954015400400042a802a80028002d5005500010001aa00aa0000000154015001540152a802a002a802255005400550000aa00a800a000a154015000000002a8028002a802855005000550040
  | 5 => 0x55005500550050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcd6da2ad89970d1090643251238269cd6fe3ad9bbf2f9c469a0888987090009245403668e2a000241001228228009004402440c02000241001228228000241001228228000000000000000492ec3a51abd279090643251238269000000000000000402880800885010492ec3a51abd279000241001228228
  | 1 => 0x492ec3a51abd279000000000000000f6f9bcdaedc7d96f6f9bcdaedc7d96b6d13c5ae542d86f6f9bcdaedc7d96b6d13c5ae542d86f6f9bcdaedc7d96f6f9bcdaedc7d96f669b89ac98719432901c526440d0632901c526440d06cd6fe3ad9bbf2f9cd6fe3ad9bbf2f9844120088102080cd6fe3ad9bbf2f9
  | 2 => 0xf6f9bcdaedc7d9632901c526440d067bbedff77efdf7f32901c526440d0632901c526440d0632901c526440d0632901c526440d0632901c526440d06320018124000104cd6fe3ad9bbf2f9cd6fe3ad9bbf2f9090643251238269492ec3a51abd279090643251238269090643251238269c469a0888987090
  | 3 => 0xfffdbeffedd7dd7b6d13c5ae542d86ff6ffbbfdbbf3fdb641381ac102184fffdbeffedd7dd7fffdbeffedd7dd7fffdbeffedd7dd7ff6ffbbfdbbf3fdff6ffbbfdbbf3fdff6dbabfc9971d5ff6dbabfc9971d53b965f777678f6f3b965f777678f6f32901c526440d06b6d13c5ae542d86f6f9bcdaedc7d96
  | 4 => 0xffffffffffffffffffdbeffedd7dd7bfd77f7ff77afefb6d13c5ae542d86bfd77f7ff77afefb6d13c5ae542d86ffffffffffffffff6f9bcdaedc7d96b6d13c5ae542d86fffffffffffffffffffffffffffffffffdbeffedd7dd7b6d13c5ae542d86b6d13c5ae542d86fffdbeffedd7dd7fffdbeffedd7dd7
  | 5 => 0xfffdbeffedd7dd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x100002008808131182ee2908b6a1afa33f9d3e07f5821002e801003600ff6c3fe4dc23e2af36c2ee4d42362a2d003f801803e00bf283fe49c03e2831082ee0900362021002e801003600aea3371d2e05b588ea3111d2e049588ea3111d2e049582c0237092801b10200026000001200ae2037040c01a08
  | 1 => 0xeee7f71d6f75b5ec2e5c014477404e2d023f893803f100102088930025100d0219893802d1021002e8010036000100088010024000c02110928009100002000920001100002000920001100c0211092800910000000000000000bfbb3fffbe8fff931182ee2908b6a1111808e2908a4a11018006280880a1
  | 2 => 0x4046c0096170116efe7ff9d7f77f5eeee7f71d6f75b5ecee7d11d6f7495ec2e7c01d677415e40c7c0196374156c2e5c014477404e4044c0004170006c2e7c01d677415ef3fdeef6d7ff6efd2fdc076c7fc0eff3fdeef6d7ff6effefff77feffdbffdeffd17feffc9ffd2fdc076c7fc0efe3e5ee94577764e
  | 3 => 0x40d7c01b63fc1d74054c00241f8087d2ffc07fe7fc1ff505cc062c1f80a70193c89b33de5d50c93d11b2bdc9d50093c01b23dc1d5319beefbb3df7f5aeb3f71f2fddbdd8eb3d11f2fdc9dd0093c01b23dc1d5deffd17feffc9ffd2fdc076c7fc0ef505cc062c1f80a7cfe7d99d7f76d5ecee7d11d6f7495e
  | 4 => 0xd3ffc8fff7fe5ff51dfc8fbf3fe5f7dfffd9fffffedffdfffd9fffffedffd3fdc8f6d7fe4ef5d5ed9ebf9fadb7715ceee2d1fb6a7715ceee2d1fb6a7515cc8e2d1fa4a7deffd17feffc9ffd2ffc07fe7fc1ff50dfc07be3fc1f7deffd17feffc9ff505cc062c1f80a7cef7d11f6ffc9dfc2f7c01f67fc1df
  | 5 => 0xdfffd9fffffedff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2440800081000001840c00061020001840000051030001440800051000000840c00021020000840000000040000000c0000002000000040000000
  | 1 => 0x901880c24022030600880c18022020023440c004d1030013040c00491030012440800481020003840c000d1030002840c000a102000284000009103
  | 2 => 0x4d12480d24062034900880c48492031202480c440a2030e12480c380a2030e02480c38062030e00880c28062030a01880828022030a008808240c203
  | 3 => 0x34404203d001480e444c2039101480e40062039000880e30052025103080d440a203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 81 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 81 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 81 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 81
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
  | 4 => 130
  | 5 => 309
  | 6 => 47
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x811892d8804afdb77fedbf687efb5f137d3b6ece7d22532a7c453c637a59155577e139067157f41370d3da6a70456e536a201a2069a53298694055246750d3e265f807dc608771985f23f5715dfb70ac5d42975359e1b2aa59976d4f5553b25c4ee2eceb4db18df74c4cf0d74b6624344991ddeb455c367b443b10104433b1b640eed9853fcfae593e52eb7d3c4272653be1f7fc3ada895d39ab1b09359d7af435389e6f33f46ab033bef5e2328531e130dca4b52fca1ef52d33b6432af8f45f290ccd51287015e127998b672643a15e2637b2b3244b8ba5168f619e14abbfd811d08ecf0ee9ea8c0caf28a80bd1a1790a99d51e084b254b07ede6fc001cf98b
  | 4, 1 => 0xfdac1282fd96a4e7fcbf5dd6f8d401fef84595e7f7898d7bf5222b96f2e769b2ef546051ee836655ee262806ed06a379e56a4155e4ad6fc2e2a822acdf905cb1de7dd6f1dde6e100dbe76e3fda08e92dd723cdddd5fb4918d3c51d67d30918bfce87b6d2c87e20bbc81a1b48c7cfd5edc6531311c44cc943c2a43c17c191b657c059485cbd9da288bd1b5589ba8c9d28b99e8cd2b8eeb1f1b7ca4689b27378aeb1d3b99cb0e43e62aed0b187ac8b541babd323ffa63d4577a462a1e5a3d5e3929e08184d9d9938db9d76378195fa18e5947c09fc9455c582936127be9228c4408ceb60bf8c763e838c26d1618af7630d8a3816db86e9c2f884af011483d179e5
  | 4, 2 => 0xff32004bfdb7fe2b
  | 5, 0 => 0x3660146f365cac923635af8835d857ad359d7af43529b87a3526a37f32c3007530ae5238307948732fca1ef52e84e2d32d6c62812c85cf6f2c7132f62b6f6c452afc7a622855a0562766d072275e6eed272d286a25176815238e63f322c9250d226c4c32208b17851ff693541ed44cec1e9663901c80400b1a50c41519afbd2f18f39a1e1814a4a9175ed009165a03e51599114715240e2513a4a38b1367d38c12c395a910fa4ca60ee9ea8c0d96aff70d6569740cf2d6500c7020e70bd5a0d00b24ce3b0af9fcf809c9564209016617083fedf40784a33b05c0b78905bda28e057b27da050c8df6046853a503e5f12b03dbea970388360600e5ddfa00ba7b64
  | 5, 1 => 0x6921578f667056296605a479656b8a0564b41b9063ec67b462e79b90624694aa610786a860aa48595db1e9825d3dccc25b18632d5ae726f05a36545b59976d4f58613d7d57ee61a8570cff8d5658d5fa55d250fe55b49ba9555c92065532392f5528329b541ff2e952f7774b52c4784752b90a445101f7444f34f6014ea750314e3d4ddd4e3029dd4e11ff554e0fc6eb4d0331a34c37a88e4b85bb2d4ae089f84a99b4c249dcce824991ddeb497cb575496ee831484ca1c946600af045b7823c422c969a412e8f683fcfae593faccabc3ef9f4fb3e8de48a3e52eb7d3d7e26d03d4540973d26b2343cec07d23c340b283ba1637839d73f1e397726113731f37c
  | 5, 2 => 0x9e5a2b799d8f8eef9d41affd9d2385759aa99b9499a7d4e399a6152a9998e9cd988e3b9598806e5197e5c021979de87c977115c7929c5333927ad76c90f3728a902114218f84cacf8ec7e6488e384fd68e2efbf28dde9a0e8d7e81018cedab7c8b1113388923315988d81d3c8888ac3186e9c2f885bd89af859738a784af011484926c83840f487983d179e5826fdaba814d9452804afdb77fedbf687fd12ad77f51f8ec7ec4a13e7cbbb4497c682c117bb9cb277b9f147f7b82b9167b0b83d478b3187677b5a2ba7731d8b775bd0bd9716d2a507097905970456e53702094f06f2450fc6f0819746e885a446dae7da56b9d0c196b4968406a7b10f76a3fe222
  | 5, 3 => 0xd19745bbd17cdd09d120042ed09e40f0d06b0c72cf3ecf81cec7f88ecdc32c6acdb47415cd4a1b8cc901eabec863752bc6128805c44cc943c364ab9dc2e56b5cc24a2302c1e3d85dc191b657c1774da5c0709900c0657d0ebf3a5fe2bcc411c4bc4a67f3baf22b40ba6d9f93b9d88637b92e67d4b7e056ceb7b51e13b6987444b6642abeb6385b37b517448bb48f4af3b4887bebb4715a8ab3f97d7bb3b6c1d9b2aa5ca4b1f921b0ae5c84fead951e53ac64ab31a82732bfa7eb4f85a7af8eafa73294fba6a8da0aa56c3aeda5095234a443bf4fa410c04ba4055248a3af3aa8a362bf8ca1bfd0da9ff398359f8995e19f7c71e19f2d00d69ecd75ac9e8d51ed
  | 5, 4 => 0xff2f4bbffefb0239fee16657fd26226efbb6e99ff94d6cbef9186b44f8fbd6b3f8069d1ef6a5fc1cf5222b96f4807996f3f5f24df3d65b33f23e850ff0e04e96ef75591cee8df801edadacf7ed6bb199ec31deccebf8f893ebf5e398eb03085eeaf41ce7eae7c324ea29f4a4e9d77d1de94f8878e8bd5dcbe7242968e513cc6be48c0fa9e3da5b7be23fba8ee1d84cace181a81be0142e4cdf620a34df57f9fcdf329a41decac905dbff319cda7c92edd9021ed8d827a252d75fbbd9d723cdddd61226e9d5fb4918d3cb8cdcd3a3f2a3d299dc56
  | 6, 0 => 0xf6a5fc1ce8206d5ce79f86e2e7242968e4a27a1cd19745bbcf0cd7f9c7e0b259c191b657c04c7a35b92e67d4b433e394a6cf10f6a56c3aeda10903269f5e47599f2d00d69ac8fd799a950f2899eaf0c596d425588ac36e1586e9c2f87dc08ff57dbd7afa7790ae49656b8a0562e79b905e7d18e65101f7444e11ff55497cb57543a42481397726113870716c2eecb2ce2ece88462e9d41c32c7132f62a393e661a33af02165a03e51198c2390d2dbbe70a7aafd80784a33b00b31c45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4a28041a63abc8603304470c0808671aca0020684649c19f46460420638723501c30cdce1b013638b386055463be1442
  | 4, 1 => 0x839184234521c16d73121c70838e1901820aa323a460b302504c7008dce011ae38619d21218004000800608e1037b4
  | 4, 2 => 0x844
  | 5, 0 => 0x3921801c620608030549218004615248119214001101220884400708030648054c30004250b2cc0188511854402c1180
  | 5, 1 => 0x4008000018019a2020120064853d17002c600518604020018630418000c48601104009130008060e30119118c180
  | 5, 2 => 0x4400061451911805c61844463d218604c1821810060d904014230044600500800018c00614818c008191840000200012
  | 5, 3 => 0x4e11405800480002080062000880a149614170100000670110600401118418048b2005dc00c6c6005080180008290186
  | 5, 4 => 0xd5cb25c00230000d00100619600644e70518544930008638020254b0860440821110411a1417151
  | 6, 0 => 0x9180082182000000080082080000083180000006006180182006000186000000080
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 4 s ws hint
  | 2 => checkCutEntry dom_144 roots_144 6 s ws hint
  | 3 => checkCutEntry dom_145 roots_145 7 s ws hint
  | 4 => checkCutEntry dom_148 roots_148 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 145 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 145 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 240 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 44 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_153.map (· &&& dom_153)).sublists.all
  (rootCheck dom_153 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_153 roots_153 goal_153 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_153

theorem low_153 : Lower dom_153 roots_153 goal_153 8 := S_153.noCircuit

def dom_154 : Nat := 0x5555555555555555
def goal_154 : Nat := 0x5544454555505151
def roots_154 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_154 : Lower dom_154 roots_154 goal_154 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 16, 24)] (by decide +kernel) (by decide +kernel) low_153

def dom_163 : Nat := 0x550000005500
def goal_163 : Nat := 0x450000005100
def roots_163 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_163
def pairsG : List (Nat × Nat) := [(10, 14), (44, 46), (10, 42), (44, 40), (44, 12), (10, 8), (10, 46), (44, 42), (44, 14), (10, 12), (10, 40), (44, 8)]
def r1sG : List Nat := [0xa, 0x2c, 0xa, 0x2c, 0x2c, 0xa, 0xa, 0x2c, 0x2c, 0xa, 0xa, 0x2c]
def r2sG : List Nat := [0xe, 0x2e, 0x2a, 0x28, 0xc, 0x8, 0x2e, 0x2a, 0xe, 0xc, 0x28, 0x8]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xa0a0a080808, 0x2c2c2c080808, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_163 &&& dom_163
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe63eb852
  | 3, 0 => 0xd03fff9dc4506426ba4c348db7976592ac9959cba51d5af795810bfc8601ce2d805232667c667f3d6ee9917d673a8d9b5cf9b5ac579b56ac56160f355490c4ee3eae738f33275b17314ae6a430a5e8362886897e21cba8d518806bf511e9ff6b11de1d13115464be0fadb0650e5c32860ab36c2507c7bd2702da1215
  | 4, 0 => 0xe4891993d5eaad65c68fa8bdbd77c952ba4c348da75931509e89bc0d98f79b0595810bfc8ffd9aec8e2288348d7c280b8743419b8296e28b828e08bf7c667f3d7c007601742c72746b32725b625983655bfa50225bc316db56160f3552367732507468e94bc486363d8e5ad43b7c34f7372f279136f7ee4a33275b17314ae6a42fba5f5b2dea810128a1e35527afe9c2240f5e4221cba8d51b155e29199ae2c41913137b1235eb0411d2c18f0f6ad3410cd6537c0c5aac030baefcd10954422408d8c17604f5e192001e6825
  | 5, 0 => 0xba4c348d8ffd9aec8743419b5bfa50225bc316db56160f35314ae6a4
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7932
  | 3, 0 => 0x89a4ce14c434c80ce168d391320da44338594ce6753375340dd68d385c28e14cb33480ce1694385324e14c73
  | 3, 1 => 0x24613385a44da4c3369504e57d339984cda34336530ce660d385f4cda50338564cdf753385f34e16933
  | 4, 0 => 0x96165346984d24021653369348348604c84853205485a4c048584c8485a4c1485a4c2485d6934961690485c6934853203481a4c348533484
  | 4, 1 => 0x9a16934961693485a4d040216933853206486069046da4c349a168d48e1693496168d485a40d4013203302168d3853488485a4ce485a5d34
  | 4, 2 => 0x91a4d0401a4c3385a4cc49e1693485a613401a343385a4c346954c34921693485a4cd49a1813485a34c40217d338604d0485a60d485a3434
  | 4, 3 => 0x85c68d485a4cf499a4c34
  | 5, 0 => 0x1a4c3385a4c3485a4cd4961693485a4d04021693302168d3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000000000004400000154008800000088011000000000020000000a00040000000400028000000a800500000005000a00000008001400000000002000000020001000000050000000000aa0000000001400000000002200000000001100
  | 1 => 0xa8000000a001500000010002a0000000000510000005100a0000000aa01400000014002800000020005000000000008a0000008a0114000000140220000002a8044000000540088000000880110000000000200000002200400000004000
  | 2 => 0xaa000000a801540000014002a8000002200550000004000aa0000000a01540000000402a8000000000540000005400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff99a99a99a99a665665665000665665665000665000
  | 1 => 0x99a99a99a99afff99a99a99a665665665665665000665000
  | 2 => 0xfff99afff99afff99a99afff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x42f39e38408311210ebccac48c48c084c28b31311101a30
  | 1 => 0x3d71c70c6f7bb73353143042defceebf73d71c70c6143143
  | 2 => 0x7df7df5cf5cfceecee4ce3d7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 40 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 40 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 40 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 40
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_163 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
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
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_163.map (· &&& dom_163)).sublists.all
  (rootCheck dom_163 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_163 roots_163 goal_163 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_163

theorem low_163 : Lower dom_163 roots_163 goal_163 6 := S_163.noCircuit

def dom_164 : Nat := 0x5500550055005500
def goal_164 : Nat := 0x5500450055005100
def roots_164 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_164 : Lower dom_164 roots_164 goal_164 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_163

def dom_176 : Nat := 0x555500005555
def goal_176 : Nat := 0x454500005151
def roots_176 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_176
def pairsG : List (Nat × Nat) := [(10, 14), (36, 38), (2, 6), (44, 46), (10, 42), (2, 34), (2, 0), (36, 32), (36, 4), (44, 40), (44, 12), (10, 8), (10, 46), (2, 14), (2, 38), (36, 46), (2, 42), (36, 6), (44, 42), (2, 32), (44, 38), (44, 14), (10, 6), (10, 12), (10, 34), (36, 40), (36, 34), (2, 4), (10, 40), (36, 12), (2, 8), (10, 0), (36, 0), (44, 32), (44, 8), (44, 4), (2, 46), (36, 42), (10, 38), (36, 14), (2, 12), (2, 40), (44, 6), (10, 32), (36, 8), (44, 34), (10, 4), (44, 0)]
def r1sG : List Nat := [0xa, 0x24, 0x2, 0x2c, 0xa, 0x2, 0x2, 0x24, 0x24, 0x2c, 0x2c, 0xa, 0xa, 0x2, 0x2, 0x24, 0x2, 0x24, 0x2c, 0x2, 0x2c, 0x2c, 0xa, 0xa, 0xa, 0x24, 0x24, 0x2, 0xa, 0x24, 0x2, 0xa, 0x24, 0x2c, 0x2c, 0x2c, 0x2, 0x24, 0xa, 0x24, 0x2, 0x2, 0x2c, 0xa, 0x24, 0x2c, 0xa, 0x2c]
def r2sG : List Nat := [0xe, 0x26, 0x6, 0x2e, 0x2a, 0x22, 0x0, 0x20, 0x4, 0x28, 0xc, 0x8, 0x2e, 0xe, 0x26, 0x2e, 0x2a, 0x6, 0x2a, 0x20, 0x26, 0xe, 0x6, 0xc, 0x22, 0x28, 0x22, 0x4, 0x28, 0xc, 0x8, 0x0, 0x0, 0x20, 0x8, 0x4, 0x2e, 0x2a, 0x26, 0xe, 0xc, 0x28, 0x6, 0x20, 0x8, 0x22, 0x4, 0x0]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x242424000000]
def goalM : Nat := goal_176 &&& dom_176
def NN : Nat → Nat
  | 2 => 1
  | 3 => 23
  | 4 => 42
  | 5 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x296692af
  | 3, 0 => 0xda1f8ed1d48f09c2bcb4cd3c91009f218a78fef1794fcf6577cc02bd6ff3dc1b5dd539f454443b7251db494e4ce1b1bb4a965a2c41007cb23e84437937a3d45d3738c0592f589e141e8f0989134169d40ce47b160c250d3301193755
  | 4, 0 => 0xf0543fd0d2775470d1037152c7579cfec32a2142ac7189cea41c119da073e4389ef194fd85f8e707834f9e0a7e61bbdd65a5dbb6581421e35562a3c54bb4ecbb4a66af50467d007b44b44702439450f83b1d19ef36ec667d338c9fd5314b9c5e2fa873b62d87c24f2b884a872ade795228bbdeab28ae3dc826cb190725cb587e23f9e0ae21288d272058c5971fe2ac261e7f442a1e3fced6162b5803128e64a710a107500cfc05e7
  | 5, 0 => 0xaf802d933a701104364295482fea5d49173485a30ad5507b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8542
  | 3, 0 => 0x91750e0510371110dc5063a1b50e488c391d50e4715381c30dc50d391f28e68d4371400e66d4391c4ce868c3
  | 3, 1 => 0x20509371604dc503391824e6509330910e26943
  | 4, 0 => 0x922512491c48c47142444923710479c5044a24509402071439dc5044923712491f714491c304491c6d4491c502491c5014914248491c30a4
  | 4, 1 => 0xa2470c49647144014244371a512491c50f471a50449e4509491c5054914247492370c491c6544024894391f70c48e071449a471449dc5124
  | 4, 2 => 0xa64714491c68c47165044714304401c30437144044714484491c50b491c50e4a277144
  | 5, 0 => 0x1c504391c50c402470c3923714491c512491c5044
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000545400005454a8a80000000111100001111222200000000404000004040282800002828505000000000808000008080404000155540808000008080000000555500000000a8a800000001414000000002222000000001515
  | 1 => 0xa2a20000a2a3414000015556828000028a8d05000005050a0a0000080814140000000022a2800022a2c545000044448a8a00000a0b11100001555622200002a2a44440000444488880000080911100000000202000002222404000004040
  | 2 => 0x2aaa80002a2a555500005050aaaa00008889555400010102aaa80000282d55500000000a8a80000a8a9515000014142a2a00002020545400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffb4af2636878ab4af2636878ab4af2636878ab4af2636878a4b50d9c978750000000000004b50d9c978754b50d9c978750000000000004b50d9c978754b50d9c978750000000000004b50d9c978754b50d9c97875
  | 1 => 0xb4af2636878affffffffffffb4af2636878ab4af2636878ab4af2636878ab4af2636878a4b50d9c978754b50d9c978754b50d9c978754b50d9c978754b50d9c978754b50d9c978754b50d9c978750000000000004b50d9c97875000000000000
  | 2 => 0xffffffffffffb4af2636878affffffffffffb4af2636878affffffffffffb4af2636878affffffffffffb4af2636878ab4af2636878ab4af2636878a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x500010d00afb2fff8d0ff02a22170d02b0db0ffa880fc00a0212080280410828800500ba27d70d0af02a22170d02b0202005050030df8ffaea2fc59a07d2080ac0d58de8e22d45458828e22505458828e22505048000622005d10de8800d40
  | 1 => 0xdfdffafaffcfd5dde8f2fd4fd5dde8f2fd4f45d828f2f50f04d00072f00f00500010d00abef7d77ffaff2ef2177ff2bfba77d71ddafaf5fdedf7fd7f65f82df7f53f24f00577f03f20700515d03a20700515d03a04d00072f00f04d00072f00f
  | 2 => 0x6ffa3ffff7bf6ffa3ffff7bf2ef2177ff2bf2ef2177ff2bfba77d71ddafa2a72171dd2ba65f82df7f53f65f82df7f53f24f00577f03f20700515d03a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x230052004d020800000a100000084000000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 42 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 42 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 42 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 42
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
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xaf802d9336ec667d3642954823f9e0ae2298a199
  | 4, 0 => 0xc59b7b693a7011042298a1990ad5507b
  | 5, 0 => 0xc59b7b692298a199
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2660
  | 4, 0 => 0x42
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_176 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_176 == dom_176) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_176 goalM u ys) : RunD dom_176 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_176 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_176.map (· &&& dom_176)).sublists.all
  (rootCheck dom_176 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_176 roots_176 goal_176 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_176

theorem low_176 : Lower dom_176 roots_176 goal_176 6 := S_176.noCircuit

def dom_179 : Nat := 0x5555000055550000
def goal_179 : Nat := 0x5544000055500000
def roots_179 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_179 : Lower dom_179 roots_179 goal_179 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 16, 24)] (by decide +kernel) (by decide +kernel) low_148

def dom_184 : Nat := 0x55555555
def goal_184 : Nat := 0x55505151
def roots_184 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_184 : Lower dom_184 roots_184 goal_184 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 2, 6)] (by decide +kernel) (by decide +kernel) low_112

def dom_186 : Nat := 0x5555555500000000
def goal_186 : Nat := 0x5544454500000000
def roots_186 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_186 : Lower dom_186 roots_186 goal_186 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_58

def dom_187 : Nat := 0x5555555555555555
def goal_187 : Nat := 0x5544454555505151
def roots_187 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_187
def pairsG : List (Nat × Nat) := [(44, 60), (18, 50), (52, 60), (10, 14), (36, 38), (52, 54), (2, 6), (44, 46), (10, 42), (16, 20), (16, 24), (48, 56), (2, 34), (18, 22), (18, 26), (48, 50), (10, 26), (52, 20), (2, 0), (36, 32), (36, 4), (44, 40), (16, 0), (48, 32), (44, 12), (10, 8), (36, 60), (10, 46), (16, 22), (2, 50), (2, 14), (18, 54), (16, 26), (48, 58), (2, 38), (36, 54), (36, 46), (2, 42), (18, 30), (52, 62), (16, 56), (48, 60), (10, 30), (44, 62), (18, 58), (16, 28), (16, 50), (48, 54), (2, 22), (10, 58), (2, 26), (36, 6), (44, 42), (16, 4), (2, 32), (44, 38), (36, 20), (44, 56), (52, 56), (16, 8), (48, 40), (52, 38), (48, 34), (44, 14), (18, 20), (10, 6), (44, 28), (10, 24), (52, 50), (52, 28), (18, 24), (18, 6), (48, 24), (10, 12), (10, 34), (48, 20), (52, 22), (36, 40), (18, 34), (36, 34), (16, 32), (2, 4), (10, 40), (36, 12), (2, 8), (18, 0), (10, 0), (36, 0), (52, 32), (44, 32), (44, 8), (52, 4), (44, 4), (48, 0), (2, 46), (16, 58), (48, 62), (2, 54), (16, 30), (2, 30), (36, 62), (16, 60), (2, 58), (18, 62), (16, 54), (10, 62), (36, 42), (10, 28), (18, 28), (10, 50), (16, 40), (48, 26), (36, 56), (18, 14), (48, 22), (10, 38), (36, 14), (2, 20), (10, 56), (44, 54), (18, 56), (18, 38), (16, 12), (36, 28), (16, 34), (2, 24), (52, 46), (18, 42)]
def r1sG : List Nat := [0x2c, 0x12, 0x34, 0xa, 0x24, 0x34, 0x2, 0x2c, 0xa, 0x10, 0x10, 0x30, 0x2, 0x12, 0x12, 0x30, 0xa, 0x34, 0x2, 0x24, 0x24, 0x2c, 0x10, 0x30, 0x2c, 0xa, 0x24, 0xa, 0x10, 0x2, 0x2, 0x12, 0x10, 0x30, 0x2, 0x24, 0x24, 0x2, 0x12, 0x34, 0x10, 0x30, 0xa, 0x2c, 0x12, 0x10, 0x10, 0x30, 0x2, 0xa, 0x2, 0x24, 0x2c, 0x10, 0x2, 0x2c, 0x24, 0x2c, 0x34, 0x10, 0x30, 0x34, 0x30, 0x2c, 0x12, 0xa, 0x2c, 0xa, 0x34, 0x34, 0x12, 0x12, 0x30, 0xa, 0xa, 0x30, 0x34, 0x24, 0x12, 0x24, 0x10, 0x2, 0xa, 0x24, 0x2, 0x12, 0xa, 0x24, 0x34, 0x2c, 0x2c, 0x34, 0x2c, 0x30, 0x2, 0x10, 0x30, 0x2, 0x10, 0x2, 0x24, 0x10, 0x2, 0x12, 0x10, 0xa, 0x24, 0xa, 0x12, 0xa, 0x10, 0x30, 0x24, 0x12, 0x30, 0xa, 0x24, 0x2, 0xa, 0x2c, 0x12, 0x12, 0x10, 0x24, 0x10, 0x2, 0x34, 0x12]
def r2sG : List Nat := [0x3c, 0x32, 0x3c, 0xe, 0x26, 0x36, 0x6, 0x2e, 0x2a, 0x14, 0x18, 0x38, 0x22, 0x16, 0x1a, 0x32, 0x1a, 0x14, 0x0, 0x20, 0x4, 0x28, 0x0, 0x20, 0xc, 0x8, 0x3c, 0x2e, 0x16, 0x32, 0xe, 0x36, 0x1a, 0x3a, 0x26, 0x36, 0x2e, 0x2a, 0x1e, 0x3e, 0x38, 0x3c, 0x1e, 0x3e, 0x3a, 0x1c, 0x32, 0x36, 0x16, 0x3a, 0x1a, 0x6, 0x2a, 0x4, 0x20, 0x26, 0x14, 0x38, 0x38, 0x8, 0x28, 0x26, 0x22, 0xe, 0x14, 0x6, 0x1c, 0x18, 0x32, 0x1c, 0x18, 0x6, 0x18, 0xc, 0x22, 0x14, 0x16, 0x28, 0x22, 0x22, 0x20, 0x4, 0x28, 0xc, 0x8, 0x0, 0x0, 0x0, 0x20, 0x20, 0x8, 0x4, 0x4, 0x0, 0x2e, 0x3a, 0x3e, 0x36, 0x1e, 0x1e, 0x3e, 0x3c, 0x3a, 0x3e, 0x36, 0x3e, 0x2a, 0x1c, 0x1c, 0x32, 0x28, 0x1a, 0x38, 0xe, 0x16, 0x26, 0xe, 0x14, 0x38, 0x36, 0x38, 0x26, 0xc, 0x1c, 0x22, 0x18, 0x2e, 0x2a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x101010000000]
def goalM : Nat := goal_187 &&& dom_187
def NN : Nat → Nat
  | 5 => 39
  | 6 => 246
  | 7 => 128
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfef219c0fbd32d4ef8188b69f5e4b658f4a7c461f389e6d1e7ee3bdae301ec14e10d8161dc003f03d9bd6d5bd4988e7cd150430ac3222c58c1ed3a8fbc465546b6614430a23350d291ae6a5a88d8b71d880789d084b9fc8c7eb66a3f7414f52c6964f9336462c8a661627b35603e1a9d5a42dad45a01f0b858e7c5f1410b474f39385c2828dcfd6a195b7ad51496a2bd147ab2ac1363a05f0201404e
  | 6, 0 => 0x3d2b0f413b52e0d939e73caa395eb46538169c0937c2880236f964833695becb363ea1a233126f6131ca2eb731a5a51a30a9525930a2e4e0309c0ce3300612f12dbb551d2dadb4f62ce6a3bb29fbabea28b3edc027b6cc9c275790002742a8a0272b389326be427e268fce3e255616f824f2d9a522dc4a2222db36ae22c72bd02267263c22599ba0209a11481e51df251e03f1c71ddee2301cdd1df91c0e46851b21a7391a6e98f81a06094417f4878517c8301817b72a431686284a13ae7dfe12e7204b0f9dda5a0d448b8c0d281b5c0c70c05f0aa46e0d0a33b15009e0b1020807226c06ef9f19057b8d7c055c6c690480980c043edab10366c12702e8ae76
  | 6, 1 => 0x86b8280d853e8f66846cb58f8298508b8275eeb37ee9505e7dbb74cf7cbe872b7c76bba07c2e4a1b7b3e031679c09e6278ea5ebf7837730b7772ae7876d1c53b76d142457664350b73f8e79a730b78d6722d0c04720e8b326fc7bc226f7209c76bb439126a9886566a52ca776999480f66d6512364de864b641054e862c09cc360d21a07607b59ca5b0eb1fd596705d458d6c8c45810a0ca572036c4560bd9b954ad4c6d537a43e4530cb3b44f97a7cb4f547fe94c4ed2444bb9f4bf4aaf11574a82b9ea49e74f9549cc1cbc494a452549495b6948ad984f445e1ba742cedab83fff155e3fbdf6b83f919f4b3f691b6c3f1c20c33f11a2dd3e1a88363dfba2d2
  | 6, 2 => 0xc45faa35c3abbc83c3950681c138dc98c102e48fc06c9811c00c98c3bf6d94c8bda3e17abbc468fdbba8e237bafad075baf4b285bab30a89b6acdc3eb5d61797b448b408b1d5d41db0030e90afa220a7af33a48aaccd01d8ab97c7faab261b9eaaf1fcdda7c436e6a7724322a755fa07a6c60f6aa66a4e0ca46cfb33a2e32719a2534b17a240d1b59f7b0c909d127c989cdeac879c9eefc89c84b7a89c48e4109ba202ff9b843def9a0360b199c9c3c39941fe3393d3a2d69362c7f592fd633392f0429c927e96409168240690def869903811958eb593208e19a0e68d208b7c8d1e7d4a8ce5db958c333b078bdc23338865ff6a884d673a884046a38767d63f
  | 6, 3 => 0xff6faa79ff30b509fe796c29fd647821fbfef8b6fb4e5a0dfa176512f9d09c13f8d74d7bf8d6254bf7cdb544f78c969ef62527aff56ebfc7f4df5d57f4184c1cf19fc2cbf117edb4f08e2d62ef2def3fed9dc157ecdc9aa5ea9ac4f6e9744500e936b535e8279e72e7cbb9a9e7033ddae4905defe3cb9e78e3764ab2e1909d5adfeac8fddf262fe6dc2c2255dc12233bdb5415badacc58e3da0547a8d980993cd868b12ed6a72091d35a8fe7d087c082d065ed0ad024832fcf993659ce5bb87ccdc70e88cdb8b535c7d06a8cc67464f6c5aacc6ec5132b72
  | 7, 0 => 0x7cbc990a7b62296b7b4d420b7b35d1fe731bbd6f725c78906dd95f946d4e52e86a90c1b569ab8c8267ee39f265eb53235d844b105afa38845520dbb95242a5304f6fd5cb4e0866dc4ce1e6e64c7fd29a4bd84eaf4a70dfc04a2fc11a4979593249656ec448e9f6c24822e58747fdffd541782dc64003d4223fd77cb53ea55e613be4ac673bd653143b0dd7453a5fb8e9389af75a37f56e2136c831cd346e472e345551e233f56268339225153330c95131c95a622d8b32a72a7fdd4329e206dc29186e542470867523a3cfc4226651e71e20ac6f19b565d91943b97d17b655ee1543760312a146700fc70db20f9ab6450f0569e00b31d8cc0718dce905ae739b
  | 7, 1 => 0xfefc9648f7d27408f66b0519f65de482f4d5c5ecf0537d7bee8379feead57825e7de3c41e707fc9ee12916b5e02c2911df9bec01deccbe1bdde55a01dc5800a5db726faada3f6721d9d1d6f1d72cca32d5e93bbcd459facdcbf33e0ec62e3ea9c301a74bb9d7929eb81aee53b6e1c6c4b6cb362eb28590b6af6a0245af57cabfae1cb33dadf05bd0ad54f17bad39bea2ac1b3a35a5170262a3a24136a16944b89ec082bf9eb9aac29e8d53559d54de9099ac438897cba56e97a135e59774de789560467f94509d9a9409aec99373b4d79196cede90f8d48d8e9b850a8d694dd08c218fa68b03fdee8a2be46488911e038634cdb685d4c82281b7988c7f28e16c
  | 8, 0 => 0xf9219bcde96adfeab9f5ec8eb88e7d9fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd7d2307bf4a759e843ee011901a38d81402274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x9af0f9b0cb35e2f3c1960bd3e6c22bd5e7c98f57a78d8f0cb260bd3e056a4d7878dada82f5da457abcf8f08b09eaf3c196a507a7c7adab135e1f582f0f1b0cb6a4c17a7960bd466c32c17a7c4865
  | 5, 1 => 0x82f579c0cb520bd3e1d4f9b203c32ce82f4f9b5b53e0bd3eabcf101e195eb83e6c7ad43c6c80f5b535e1f0cb05eaf3a196d549af0f2da9505e9f57abd10f0cb2e0bd3c1960bd3e6c9ad67abcf8f5
  | 5, 2 => 0x14de385e7d6d497a7c7abd5e7c706590f0f9b0cb04f1b20196a417a7cd2d482f4f095
  | 6, 0 => 0xa8f5c2f3e3d80417abd1065b551eaf3c3da0bd64bcf86682f5daf4819a6c37abcf866a8f579f2e3daa4382f4f9b6b5626c17a7da5c17abcf866015a0bd5e7d5eb35e7c7866a905e9f3635aa3d5eb0f0f6a925eaf3e3daa417abcf966
  | 6, 1 => 0xa905e9f3621a0bd3e6c3016b5526be7a7d9eaf587c786682f59af3c19ae417ae179f6a8f579f223daa4982f579e6af520bd3e6da0bd76bcf9367abcf8f0c01ad547a7cd8f6b151e9f363daa417abcf08682f5caf3e19aa417ac579f6
  | 6, 2 => 0xa905eba5e7dad547a7c78c6b5526417a7daa4d90f4f9b682f599f3619aa4782f579f6b4f579f1e19a0bd5ea8f066b0f579f1e19aa4982f4f9b600f5c2f3e3d6a4d7abcf0f6a9362bd5e7da0bd5e8cf866a905eaf3c5da0bd487cd866
  | 6, 3 => 0x13a0bd5e7d6e547cf4f9b6a91a0bd3e6da6c87abcf866a905ea93e6dab417aed79f682f57ac3c19ac417a7cd976a905eb83e6d9eaf3e3c303682f579f1019ad54a705e9f6ab51eaf3e3dae547cf579e6b5520bd3c6daa4d7a7cd8f6
  | 6, 4 => 0xb105e9f361980417ae0f9b5bd520bd3e6da3417abcf866a905eaf3e2daa4d82f4f1b682f5c2f3e45a0bd70bcf8f6b505eaf3c19ad549705e9f6b1525c17a7da6bd5e7c7866bd520bd5e79aa509105e9f6b5526c07a7daed482f4f9b6
  | 6, 5 => 0xa905eaf3e61aa417aed7a46a921e9f3655aa3d66bcf8f67aedc2f3e3da6c17abcf066b551eac3e3d805482f4f895a8f5d9f363daa3d5e90f8f6a8f579f1e05a0bd5e7c8866b5520bd727daa417ac179f682f579e0c0dad417a7cd866
  | 6, 6 => 0x105eaf46196a417a7cd816a905eaf407daa3d5e7878d6b5526c87a7daa417acd79e6b5520bd5879a7417aed79f6a905eaf3c05ad5482f4f886a8f57a73e3da4417abd2066a905eaf3e25aa537ad979f67aed79f1e19a6c17a7cd866
  | 6, 7 => 0xa905eaf3c01aa417ad579f6b561eaf3e3d805a9305e9f5a9460bd5e7dadd47abcf8f6a8f4f9b1e35aa417accf9b6a92e0bd767da0bd76e0f9b6a9120bd3e6daa417a78d956a905f3d3c6dad549af4f8f6a905eaf427daa417a90f9b6
  | 6, 8 => 0xb951e9f363da1bd5e7c7866a905e9f3601ad549b05e9e6b5364c17a7daa4d8cf579f6a905eaf4a7daa417a7cd9967abcf8f1a19ae5490f4f9b6a505eb85e7daa3d5e7c7826b5520bd3e45a0be7abcf066b951eaf3c3da0bd767cd866
  | 6, 9 => 0xb8f579f1e19add482f4f9b6a905e9f3659a43d5e7c3056b551ebb3e3daa417abcf926ad05eaf3e45ae487abcf866a8f4f9b1e21aa417abd49f6b105eaf3e5daa417aa0f9b6a92a0bd5e7da0bd3e6ca866b5260bd5e7da0be7a7cd866
  | 6, 10 => 0x151e9e363d6a487a7cd8f6a8f579e1e198054a105e9f5a905e9f3609aa457abcf8f6b9520bd3c6da1c17abcf066b5360bd3e19ad5882f4f9b6a8f9eaf3e2180427abcf865a8f4f9b2e3dadc17ae179f6a92e0bd3e25ad417ae179f6
  | 6, 11 => 0xb505ebb707d803d5e7878658505eaf3e19a43d5e7c7866a905e9f3629aa5082f579f6a9465c17a7daa417a78d976a9220bd5e91a0bd5e78305682f57a23e19ae417abcf0669b05eb85e7daa3d3e6c78669b05e9f0c0da1c17a7cd866
  | 6, 12 => 0xa9320bd5e79a0bd3e6cb866a935f3d3e6daa4d82f4f816a905e9e3619aa417a78d8f682f579f1419aa4582f4f9b6b505ebb3e19803d3e6c7865b3520bd5e79aa4d7cf579e60105eaf3e1160bd3e6c3056b905e9f3619aa3d5e78d8f6
  | 6, 13 => 0x82f4f9b1e19aa5382f4f9b6b105eb35e7d80417abcf9359af9eaf3e1980417a78d8659105e9f3619aa3d72bcf8f6b505eaf487da0bd70d979f682f579e1e199eaf3e6c7866a93e0bd5e7d80549705e9e582f5d9f0c0daa3d5e7878c6
  | 6, 14 => 0x82f5daf3e11aa417abcf0d6a705eaf3e19aa3d5e98f8f682f579e3619aa4b82f4f9b6012e0bd3e1960bd6ebcf8667abcf8f1819a6417abcf866b95233d5e7daa417abd39f6a905eaf3e65aa417abcf946a705eb85e7daa4b82f579e6
  | 6, 15 => 0x7abd21f1e19aa4382f579e6a8f5aaf3e3daa417a7cd986a905eb45e7daa417aecf816
  | 7, 0 => 0x1720bd5e7c3300a905eaf3e29805aa905ebb3ec000547a7cd8f50151eaf3e3c3300b9520bd3e6d804382f579f0cc000547abcf0f5015243d5e7c7b00a905eaf3e09ad549b05eaf3ef62a4d82f579f70172a417abcf300b5620bd5e7dac5482f57ad3ee02dd482f579f6
  | 7, 1 => 0x166a417abcfb00a935f3d5e7d8000a905e9e36b520bd5e7c786701524417a7cdb5ba905ebb5e7dc05482f579e0cd6aa417aed79f7a9220bd5e7c3380a905eaf3c3d80548b05eaf3ec02a3d5e7cd8f60001eaf3e3c3280a905e9f365dae5482f579f36e020bd5e7c3056
  | 7, 2 => 0xa905eaf3e6c7b8082f579f1e198054a705eaf3ed526c17aed79f701520bd5e78db000105eaf3c194000a92e0bd3ea02a417add79f6a9220bd5e7cdb80a8f579f1e3180549905eaf3ec024417abcf86601520bd3e6c335aa905f3d5e7dec5482f9eaf3ee02a417a7cd8f6
  | 7, 3 => 0xa905f3d76bcfb80b551eaf3e3d805482f57aa3cc02c547abcf8f6a905ebb6cbcfb80a8f57ac3e3dae5482f57ae3ee02a4382f579f601520bd72bcfb5ca905eaf587dc05482f579f1ac020bd5e7cd866b5520c07abcfb80a92e0bd5e7d800082f4f9b0cb520bd5e7cd867
  | 7, 4 => 0x105eaf547c33549105eaf567dc05aa905eaf3cc02a4d7abcf8f6b5524417abcfb80a905eaf3e5daa417abd61f1ee02a4d90f579f60105eb35e7c3300a905eaf587980549305eaf3ed524417abd61f70105eaf487c3300a905eaf3e21aa417abd51f0cf529c17aed79f7
  | 7, 5 => 0x16a0bd5e7c3300b105eaf3e19800082f5c2f3ea02f5482f579f601526c17abcf30082f57ac3e19805482f579f22c02ed482f579f60172a3e7abcfb00b5520bd3e6d8058a905e9f36c02a4682f579f601520bd70bcfb549b260bd5e7ded5482f579f1ef62a417abcf8f7
  | 7, 6 => 0x1520bd767cdb00a905eaf487d805482f579f02d520bd76bcf867a905ebb5e7c8bd482f5daf3e3dea417aedc2f3ee026c17abcf866a9222c17abcfb8082f579f0c0d80547aed79f1ed62a417ef579f701526c17a7cdb549b05eaf3e19ee5482f5daf3ef62a417abcf9b7
  | 7, 7 => 0x16aa4d82f4fb5482f9eaf3e6dc0417cf579f0cc02e547abcf8f601520bd5e7c0300b95243d5e7dac5482f57ac3ee020bd76bcf86601520bd3e6cab00a905f3d3e6d80547abcf8f1ac02a417acd79f60105ebb70bcfb58a905eaf547dc05aa905eac3ec02a417cf579e6
  | 8, 0 => 0xa905eaf587daa417abd51f6a905eaf3e6d80417abcf86501520bd3e6d6a417abcf866a905eaf3e3d805482f579e5a9220bd5e7d80547abcf8f5b9520bd5e7daa417cf579f6a905ebb5e7daa4d82f579f6b5520bd5e7dac5482f579f6
  | 9, 0 => 0x5482f579f5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa0000aaaa00015554000014140002aaa800000000000505000005050000022222222222200004444000044440000282828282828000050500000505000002020a0a0a0a000000015555555400000002aaa8000000000005454545400000000a0a0a0a000000000444444440000000028282828000000000005555
  | 1 => 0x8888888888888888444444444444444488888888080808091111111000011110a0a0a0a0a0a0a0a141414141414101028282828282800005050505040404040a0a0a0a000000001414101014141010282800002828000010111110101111102020202aaaaaaaa04040404444444440808080808080808055005500550055
  | 2 => 0xa0a0a0a0a0a0a0a141414141414000028282828202020205050505000000000a0a08080a0a0808141400001414000022a2a2a2a222222245454444454544448888aaaa88888889111151511111515222222a2a22222a2c44444445555555588888888aaaa88891111111151515152222222222a2a2a2c444444444445555
  | 3 => 0xaaaa0000888800015554000000000002a802a802a802a805500000055000000a8a8a8a8a8a8a8a95151515151500002a2a2a2a222222225454545400000000a8a88888a8a8888951500001515000028282aaaa82828285050515150505151a0a0a0a0aaaaaaab4141414155554142828282828a8a8a8d050505050505555
  | 4 => 0xaaaaa8a8888888895555515000000002aaaa8282aaaa8285555505055550000aaaaa0a0a0a0a0a15555414111110102aaaa828000000005555444455554444aaaa8888a0a080815555111111111112aaaa222000000005555050555550000aaaa0000aaaaaaab5554000155554142aaa80002aaa80005555000050500000
  | 5 => 0x15555555555554142aaaaaaaaaaaa2225555555555550000aaaaaaaaa8a8a8a95555555541414142aaaaaaaa82800005555555544444444aaaaaaaa0a0a00015555555404040406aaaaaaa800028285555555500000000aaaaa8a8aaaaa8a95555515155540002aaaaa2a2a2a2a2a5555545450505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28f92e5a56dea60e83df0c3c6f3d11d928f92e5a56dea60e83df0c3c6f3d11d9089104101688a0048398081805380091089104101688a00483980818053800911c9145349689a0048bb8691915780691089104101688a0048398081805380091b76a7beec07746cb08677565fa45774a20682a4a4056060a004704246a051148b76a7beec07746cb08677565fa45774ab76a7beec07746cb08677565fa45774a970251a4802140c10820714190406602a36a3aca407646cb00471464ea05714a0000000000000000000000000000000014004124800100000820610110400600b76a7beec07746cb08677565fa45774a20682a4a4056060a004704246a051148
  | 1 => 0xa36a3aca407646cb00471464ea05714a5c95c535bf89b934ffb8eb9b15fa8eb55c95c535bf89b934ffb8eb9b15fa8eb5489584113f88b934f7988a9a05ba88b5b76efbefe0774fcb5867f767fac5ff4ab76efbefe0774fcb5867f767fac5ff4a9706d1a5a02149c15820f34390c0ee02a36ebacb60764fcb50479666ea85f94a00048001200009005000820200808800b76efbefe0774fcb5867f767fac5ff4a9706d1a5a02149c15820f34390c0ee021c95c535b689a904dbb8eb1b15f88e91b76efbefe0774fcb5867f767fac5ff4a1404c125a00109005820e30310c08e001404c125a00109005820e30310c08e00ff37d5ffe9bbf9f17d6df3fff4defe76
  | 2 => 0x489104101f88b034a7980898053a00b5489104101f88b034a7980898053a00b5489104101f88b034a7980898053a00b5489104101f88b034a7980898053a00b54000000009001030240000800002002440000000090010302400008000020024a36ebacb60764fcb50479666ea85f94ab76efbefe0774fcb5867f767fac5ff4aabfb3eda56fee6cf83df1c7cef3d71dbabfb3eda56fee6cf83df1c7cef3d71dba36a3aca407646cb00471464ea05714ab76a7beec07746cb08677565fa45774ab76a7beec07746cb08677565fa45774aa36a3aca407646cb00471464ea05714ab76a7beec07746cb08677565fa45774aa36a3aca407646cb00471464ea05714a
  | 3 => 0xc3069081292059f1740092c28082e8264004800129001930740082820082882400c82a001644060e82920c000b21018900000000000000000000000000000000ebfb3eda5ffef6ffa7df1cfcef3f71ffcb9314901fa8f0f5a79818d8853a60b7ebfb3eda5ffef6ffa7df1cfcef3f71ff489104101f88b034a7980898053a00b5e36a3aca497656fb244714e4ea07716ec3021080092050f1240010c080026026489104101f88b034a7980898053a00b5489104101f88b034a7980898053a00b5fffb7ffedffff6ffafff7dfdff7f77ffdf9355b49fa9f0f5afb879d9957a66b75c9145349f89b034afb86999157a06b568f92e5a5fdeb63ea7df0cbc6f3f11fd
  | 4 => 0xebffbedb7ffefffff7df9efeefbff9ff489584113f88b934f7988a9a05ba88b5df97d5b5bfa9f9f5ffb8fbdb95faeeb7df97d5b5bfa9f9f5ffb8fbdb95faeeb7489584113f88b934f7988a9a05ba88b5cb9794913fa8f9f5f7989ada85bae8b7489584113f88b934f7988a9a05ba88b5f76efbefe9775ffb7c67f7e7fac7ff6e40048001290019307400828200828824e36ebacb69765ffb744796e6ea87f96e40048001290019307400828200828824d706d1a5a92159f17c20f3c390c2ee26f76efbefe9775ffb7c67f7e7fac7ff6ed706d1a5a92159f17c20f3c390c2ee26d706d1a5a92159f17c20f3c390c2ee2640048001290019307400828200828824
  | 5 => 0xdf97d5b5bfa9f9f5ffb8fbdb95faeeb7ffffffffffffffffffffffffffffffffdf97d5b5bfa9f9f5ffb8fbdb95faeeb7ebffbedb7ffefffff7df9efeefbff9ff489584113f88b934f7988a9a05ba88b5489584113f88b934f7988a9a05ba88b5ebffbedb7ffefffff7df9efeefbff9ffdf97d5b5bfa9f9f5ffb8fbdb95faeeb75c95c535bf89b934ffb8eb9b15fa8eb5489584113f88b934f7988a9a05ba88b5489584113f88b934f7988a9a05ba88b5ffffffffffffffffffffffffffffffffdf97d5b5bfa9f9f5ffb8fbdb95faeeb7ebffbedb7ffefffff7df9efeefbff9ff489584113f88b934f7988a9a05ba88b5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd61a44007fffe682f8f800344bfc11d8d208440067f5e40078d000340aec1190d20844004305e40070d0003408a81190461a0000580a0282a0a80014491000d82c2058003fff2b6d1960200003fe0600040040003fff22001860000003fc0000b000c40027f5e5485854002102ed55009000440027f5e4005850002002ec11002000c00027f521481844000102ed44002c36980c3cfa1bef892d2441535766482824980c0000196d01052441100366000c36980c180a1aa7812d2441511362480c36180c180a1aa781292440511222482c2018003cfa0b6d09202000035606002000800024f001480804000102454400041200003cfa02828828000043540048
  | 1 => 0xd29ea7dfc000d492e09fdcfff801f1fa2d6158203fff2b6d1f60230007fe0e052141402027f521481e40030006ec0c05054140203fff22001e60030007fc0805b141e440a7f5e5585e56512322eddd02b141e4408305e5585656512320a9dd02b141e4408305e5585656512320a9dd029141e4408305e4105656512320a9d902914164408305e4105652512220a89902b141a4408000c558461651232001dd022141a04080000158060651032001cc02254140003fff23481e60010003fc0c002d77d80c3fff3bef9f6d254153ff6e482d6158003fff2b6d1f60210003fe0e002141400027f521481e40010002ec0c0012ac21023be3dc9361e9c00cb0deb272
  | 2 => 0x4ebe1bbf580a1aa7a1a9aedcdd1222fd4aac1bbf400018252181aedc9c0222b5429e03bf40001082a0898edcdc0020fd428803b34000000020808a9c8c0000b54abe1bbf400018a7a189aedcdc0222fd08a41bbf000018250101aec894022225d3dfe7dfc305f492f6dfddfff8a9f9faf3dfa7dfc000d5dae69fddfff801fdfad29ee7dfc305f492f0dfdcfff8a9f1fad69ea7dfd80ad692e0bfdcfff911f1fad29ee7dfe7f5f492f8dfdcfffaedf1fafebebfdffcfadfffe9bffcfffb57f7fafabebfdfc000ddffe19ffcfff803f7fadebebfdfd80adeb7e1bffcfff913f3faf29ea7dfe4f0d5dae89fdcfffa45f5fad69ea7dffcfad692e8bfdcfffb55f1fa
  | 3 => 0x1c5a3ff800010100607dfcbb401e82701c123f3800000100602db8aa4008827ed53defdc41c236c9e163ff34f214d8d29419afd8000016c06063fc304014c05debebfffd80adeb7e1bffefffd13f3ffdaacbfffc000dc356197feffbc03f3b7d29ea7ffc000d492e09fdefffc01f1ffd28827f3c000c4106092dabeac0091b7dabebfffc000dcb7e19ffefffc03f3ff08a4bbff800018350107fecbb403e227debe5fbf5b0ffea7f1f9aefcddba33fd4ebe5bbf7fff3aa7b9e9aedcdffe22fd6ebe9bbf7cfa1befa9adaedddf5766fd6ebe9bbf580a1befa1adaedddd1366fd6ebe1bbf7cfa1befa9a9aedcdf5626fd4ebe1bbf7cfa1aa7a9a9aedcdf5622fd
  | 4 => 0xd3dfa7ffc000d492e69fdffffc01f9ffd3c927f3c000c4106692dbbeac0099b76fffbbffd80a1bffa7afffdffd13eeff6bedbbffc000197d2787ffdfbc03eeb74fff3bffd80a1ab7a7abffdefd12aaff43dfa3ffc0001092a68fdfdffc01e8ff43c923f3c00000102682db9eac0088b7fbffbfffc000ddffe79ffffffc03ffffdbff3fffc000dcb7e79bfffefc02bbffd3dfa7ffc000d492e69fdffffc01f9ffd3c927f3c000c4106692dbbeac0099b7b9e5ffff8305fd7d5757ffebb4abff272df7bbffbcfa1bff8f2fffcbf757ee6f2df7bbff980a1bff872fffcbf513ee6f29e5bbff8000197d0707ffcbb403ee2709e53bff800018350703ffcab402aa27
  | 5 => 0xffffffffdb0ffffff7fffffffdbbfffffbffffffc305fdfff7dffffffcabfffffbedffffc305fd7d77d7ffffbcabffb7dfffffffdb0ffeb7f7fffffffdbbfbffdfff7fffdb0ffeb7f7fbfffefdbabbffdbed7fffc305fc3577d3fffebcaabbb7d3dfe7ffc305f492f6dfdffffca9f9fff3c9e7f3c305e55876d6dbbfaca9ddb7f3c967f3e7f5e5587ed2dbbeaeec9db7d7db67f3db0fe692f6fadbbeedb899ffd3c967f3c305e41076d2dbbeaca899b7ffffbfffd80adfffe7bffffffd13fffffbedbfffc000dd7d6797ffffbc03ffb7dfffbfffd80adeb7e7bffffffd13fbffdfff3fffd80adeb7e7bbfffefd12bbff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2881000000084140000004208000000210300000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x6080800000304000000014208000000a10200000050808000002840000000122040000009100000000408000000018414000000c2080000006103000000308100000014414000000a2080000005103
  | 2 => 0x248810000012040800000242060000011103000000808180000038414000001c208000000e103000000708100000038404000001c200000000d10500000068820000003440c000001a204000000d100
  | 3 => 0x688818000034040c000011a204000008d10000000460810000023040000000a22060000050103000002688280000134410000009a206000004d1020000026082800001304100000098206000004c102
  | 4 => 0x12469010000913480800048984040002449202000120310100006234808000311840400018052020000c0110280006008810000300440600018022020000424101000020388000001018400000080a200
  | 5 => 0x1a269010000d1248080006820406000340620200014469010000a1348080005098404000284920200014069010000a0308000005012404000280620400014031010000a01480800050044080002802202
  | 6 => 0x1c249010000e120808000701a404000380a2040001c051010000e028800000701240400038062050001c031020000e01880c000700c40400038052020001c011028000e00881000070044060003802202
  | 7 => 0x2403101800120148080009004406000448d20200022461010001123080000088984040004448202000220710100010038800000800a406000388d2020001c461010000e13480800070984040003849204
  | 8 => 0x2c261018001534080c000a8a040600054122030002a071018001501880c000a024406000500e203000280310180012234808000909a404000484920200024071018001203480800090184000004809202
  | 9 => 0x9a681018004d130808002689240400134062020009a029010004d0088080026004404001248c202000920310100049014808002480440400058d12030002c681018001614480c000b0a0406000584d203
  | 10 => 0xaa081018005503880c002a8184060015402203000a8689018005404880c002a022406001500e203000a806901800512348080028918404001440e202000a0469010005003880800280144040014009202
  | 11 => 0x1a004900000d0018808006800a40a0034005204001a00290100091130808004881c40400244052020012007101000900188080046918404002340220200118011010005534480c002a9a04060015412203
  | 12 => 0x1aa08101800d501880c006a80a4060035404203001aa01101800d414480c006a0244060035011203001a803101800d401480c00688904040034405202001a201100000d012480800680144040034009202
  | 13 => 0xa8a00718105412124c082a07012604004540e2030022a031018011501480c008a808406004540220300228269018011403880c008a01a406004500620300228029018011400880c006a8a04060035412203
  | 14 => 0x2a9180118115412024c08a8070926041a450053030c9a80918186454048c0c2c6800a604161448c3020b09a2498105849134c082c2481c60416124023020b0120718105809018c082a4801c6041524006302
  | 15 => 0x4a8980118125405134c092a0281c60495014063024a00c0718125006008c08b28a01a606594500c3032ca2802981964d0048c0cb26801c60659340023032c8200918196410038c0caa68012604552300e302
  | 16 => 0x6c82828981b6410048c0db20800c606d9010123036c80803181b6115018c0daa0900a604d4244053026a0922698135005124c09a802814604d4014063024a9a00298125450038c092a2609a604951300e302
  | 17 => 0x56012014c0e320b00a607190100e3038c80803181c60d5014c0e30268a2607180140e3038a01c029814500a018c0a280480c604d915012303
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 95 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 95 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 95 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 95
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
  | 4 => 1
  | 5 => 208
  | 6 => 1273
  | 7 => 465
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeeac5015
  | 5, 0 => 0x4ac3412f4a70dfc04a2fc11a48c44a10489cffc7450d328143e85821432f2ebe431e872042f9fd8342b28f45418482c8401345363e3afc243d313f3d3d2b0f413c6bc5e93b0dd7453b0080023ab7d0ed38b3b3fa38a8f15a37e5344f343454c533cc264333bb7ea5330ef25f31c95a6230d2d52f30b03cbb2d353856290b82ac2786f0dd268fce3e23b88c92226651e721eecd75216fccb41edfc7471d4260e11c3233b41c1bbb571bbb2b8817b655ee178c9f0e174701e316bfd0bb15bb0355143d06df13201403110b2f8f1043df120f9dda5a0d53511f0c99170a0a2ba5e409a5881e079fda4705a5b1ac057b8d7c056ca4850403386303c9ae36006e4507
  | 5, 1 => 0xa090243e9f6df94f9d8793709cacf2c89aaaa9779a85bd3797a4610d979b56fd975def9d96848e3e912d1bc3903cd7128c6ad4e98b22b4bc8b14f6cb89eff0f986f224b7867d1fca8475c8cc84056d6a839f3e9c83362471832b95968298508b826575f280d575de801923797becdebf7b6553257aeda0787ac1b9517a0a0093793ad4d6777ab47876d1424574bbd3f473d18c7c712cf25a70b5572c6f6004726c007be76abe7424698247d066986fa26558cb7964e9d73b63b0604063a873c56228fb8c5cb24fde5c9d736c5b97873c59ff46fe59b2ccad578bd61c57356727554cfffe5520dbb95423332152c6b86e5065fb464ae433bf4ade72344acf95c8
  | 5, 2 => 0xe47135e7e3da9ae4e2cc6a40e1dc18ebe1ba4573e03418dedebe476fdd35858adc12233bdbc9b1b6d92a9eebd8a63c07d81c6e47d64062b0d5a5809cd574f113d4e95eead3c15e2cd2573cf8d2121802cf5b3ef4cf46b67ccf0d7162cef839e3cc490aeecadbdbb0c8b965ccc80134a7c7d06a8cc45e55b1c3fe1df2c3e7a595c36a9dddc083198dbf74e8e9bd46a72ebc6f4d43b96a81e2b94e21f9b937a99cb8acaccbb872305fb7ff138eb665ec04b4fa808eb1bf514ab0cf64f9b02bb56eb011e06eafa220a7ad54f17bac50b062ac303874ab1e1c2caa077967a9eb197ea9d4a121a755fa07a561e475a527fb3fa464a728a2f756f1a20deb96a18c69fe
  | 5, 3 => 0xfd33fd6ffbef1d5ffb609372fac89d69f62527aff5cc24f9f563cf6ff4a02fe8f13f2166f00c1f08eb59a011eb39a5a2e9f033efe9b6a9c2e8279e72e7fb78fa
  | 6, 0 => 0xd874c9b0d751b4d0d63118a0d58bb640d4243070d3050e80d2f50e40d232e080d1b819a0d18341f0ca11ccf0c99170a0c8c108c0c13a5a60b78bee40b4c9c260ae5db790aca90a70ab775a90a6374660a527e2b0a05ebab0a049f0609f3cc5a09eb658809c3bbe2097bb741094534ad090f3d3b0905d48d090390ad08b5a1ed0851498908199e0b07fd679307d2cc0407653bd407231fcf06c5d20906748bf106099ff805ae739b05619231055a064704e11b64049ccbda0488738c046d7d0d0446a943040f8ba004026b0903cd5ae3027a4c7302274ca80226b13e021f3eef01faf53b01d04249019b2e280192db440134fb140061fba4002bcd740022547c
  | 6, 1 => 0x19eeaab519ead2ba19d4c67b19aa5ef61968f4261943b97d18d65f5318cc313f18c456a218ae70d2187edffb1868dd0818301aba18172fd71808b75d17f23f0017dfa02517d772eb17190f9a16d91d1416c23c9a168fbb53168c246e167340ec1635cc121629f6f515d13b0515a0492c1571a12414c49aac149b618114561a1613eb7c0713e3a08713c311e51397d12f137f825413677a971352fa22133ab7ef1295a8a61262a81712243a6e11b6feb8119de6b2113a7a9f10faba9710e6ef5910d8c4d510bc82da1050eeb1101f8fee101cc54c0ff3a69b0fcf02680f4cc7d30efa62fd0eeed6aa0eb944570e9b23420e937c870e5e830c0de22c090dbf8df4
  | 6, 2 => 0x2759ec60275912642755477b2743b5e8270189fa26e8400426a94a5f26a7d8c82693cda32679b96f26749b65261cb16d26002e47255adc752527c3a0252292bb25205f6025124d042438514123fe69fc23e1958623d5027a23b97cfb23963d75234c314a232b0cdb22e7fc8a22cc6696229dc06a226cf8c422692acf22158f9a2208b2f521c5b092211f435e211b661b20f8cee720ef0eae206a345e2045ccf71fdcef291fc975061fc0466a1f9f9ad51f4baff11eafd04e1e20ac6f1df5f4fe1dd9dabb1dca61691d47506a1d3e9a801ce4d0a11ca9f0671c9359631bd82a011b79593d1b14dc571af76f701aede2491aa4217b1a7efe611a38d8141a1885e3
  | 6, 3 => 0x343f5d76343c8eaa3401af2933f5626833c357cb33922515334ba6d93341d87e3330c951331c857632c8e0da32af39c532915e33324f3ba73245f3583235777932150cfc31f2a49931cf5ade319a09363173b69d3148564b30d7a01830d5410e30950607307d75ec306fb57630283156300ad86e2f8dc5592f6a8f6e2f5eaf252f3740b12e91917f2df0b10d2d8b32a72d7a7f0b2d6900662d2b01642cae5be82c8ffb2b2c2707b22c0fc8bf2bfdb6462bd5441f2bc532f62bb691f42ba8cae02b8ea5a92b5dd8fd2af539792ab3fe9b2a9f3de52a453a3929e206dc2997c7de2982614e28d32ec728cec73328bcb66a287a5d6227cbf79727965c08276bbfd8
  | 6, 4 => 0x3ecbdd173ea55e613e8c5c383e7539ef3e4ef0c73df499fa3dc649703da32a103d3db53d3cee3b223cc473b13cc0757d3c9eac083c9cb1393c98cec33c23b2963c15df1d3bd653143bc7f6e53b879c113b2fb92e3b0bd35b3b0427223ada0dc23abac5563a2817f33a1109c739fe304639c6c8bc39b4925139b030a439ac90613981784c394bf5503933b75138c53daf38b9f6073832c1f2381c1c0337dd65dd37868d63372806df3708dad436f661e836d703ab36c831cd36bcf4db36b845dd36854018362b356436214af935f6d61e35e61fde35c4dede35bd8fde35b7008935980e713584a357350734af34d70fb4348acc1b34827706345f73d63447c3d7
  | 6, 5 => 0x498932ee497ad99b48e9f6c248e480c748b25dcc4869ce5b4853ddc14822e587482127c747fa1e764748cabc47483cca4708af1f46d71e604680a2c146678488465afb59463f7de1463a0c26460647aa45f541c145e8489345a9aa4b45a1aa1d454a20fd4549bad144ef388b44c30f8844b485bb447bce9e4476c4b5446cb854444ae943444abef043eec5d543aacc5243934ea74348c0ba4326a972431c11f542befb0e4224afd741c2ee9641bfaa8141a9607c4199e8ef417e52fb41782dc64136ab9c4121e2c040d54fd840d4c2e940be4682405fcde64034ab5340349f503fd2bdf13fa367023f6de0e93f37539c3f2532a43ee1380b3ee011903ed999b1
  | 6, 6 => 0x57da6d1057d447a157cf822457ccd6d6577e27ed57756bbf571ddfb956f97eb956abd337568e7d495669f0b8562a26dc55c76c0e55a2865c559d74af5592dd6855482c7854a254895485f4a0546f7c4353d9cd30539ebd565203eb5851f7c9e351dc199851ae2e8a517e5000513734a75100f51a50fcc6e85084eb3b50790f26504fc4e15049f7605043cc954ff9b6ca4ff924524f7a97884f2cc5764f1cb44d4ea037d74e883b1f4e0866dc4db1f9424d5eab4d4d53f2ec4ce1e6e64c49e4e84c33ae704c2e4ef44bd84eaf4bb411524b86bb114b7f81dc4b4bde274aed78b64aeaa48c4ab5e9544a759e844a2fc11a4a128b4349fd507449ef4fc349917edd
  | 6, 7 => 0x625fffc261f9b5fe61a67fea61917c206188c74b618859226134aff2612589f86119190460d2a4e760c42e3460c16cb2608a9f4d6053bbe56042d961601d232e5f8dc6625f5cbf455f35f0995f1f783c5f1a47575eaf07785e8fcdf15e4eaf4b5e363f4f5e1246ad5e0f38715dd42b035d392c2e5cf26ea15bf046185baced635b91576f5b8951055b855a2c5b60bee25b34e7345b1e978a5afa38845adb316a5ab9c72d5ab1c6ff5aacbb905a9408315a866d6d5a6d9c675a117ffd59fb86ad59a61fcc597cd53659773df05956ca025952583e594eee8259483033592f25375910d8c958d91696586bdc585852b08f583577ed5815664758132ffe580dd1ce
  | 6, 8 => 0x6eefa2986e98f9146e8280b76e5836406e10a2af6dfa3c5a6dbedb666d8e9db86d8421196d754f286d6a0c9a6d54d1cb6d511bed6d4e52e86d49eaa96ce959276cadf69b6c8979666c8815b16c4178196c38c3446c21c9426c1638bb6beb4ed06b519b4e6b3a9b466a90c1b56a8b993a6a4ff64269e754ce69c060876978114a693fc9ea6939e4a0692ed059692c7755690066cd68f17cbe68a13c28689ebf0b68718a5b68613a5568063ba867fede0667f6157267ee39f267e865a967db1ef367a26a9a670a286566eea1d766eb3da666aea64e6692ab18662ed3d9662e5c3d662b986d6624993565eb53236524ae5e64cb5f12645b96b063891b3c62c56240
  | 6, 9 => 0x7ba480947b9bcbbf7b935c217af2d96f7ab272337a754bc97a6fd7d77a2fde8079f61a16797e162d797a2a457976e772796cfd24796bb39278c226f678bb6ab0788f0e507856f30d7835483c78228bab780444a377c325fd773811aa770cbe157705731577049cf4768a4ba276523c3576408f0976034a8c75d049fd75bc92c175b64a6a7592c079759164b87548ab18753acaf074fff23b74e6dac07454483f73c7a546738fd9aa735440ee73476e487258893f721cb9b171dfbc7671de74b871d9c03b71c3083d71b4491b717e4e2271489c5c71048ee170e54dda70d8377470ab74436fd725a26fb6c4606fa5e1dc6f8b2fc76f5b014e6f0b92a96ef930d3
  | 6, 10 => 0x89ee9fe189dac0968973a603896e05c289161a4d8906aff288f1c89288da5885888d9d67887c2fb5881d2b18880c489487dd0950871d08cc86e09c9386c0fb0f869b1a258634cdb685d4c82285d3f3cd85c73d86850c08f484dd6e9a849976408462fab6842a263e83f7088283d21f538389f371830753fb8304813282c5500882b4409c829c0a618235df9c81b498ed81739c318135905080cfd2a180ac3c668090ad858069919f800e7cbe8000ff177f28cd6e7eee38427e7001bc7e6c085b7e41769e7e1bf8277e043ce77deca0477dcc33bc7da57bfe7d73df1d7d6455857d2307bf7cf2181a7cdf58357ccd15157cb7da467ca02d3b7c61a6467c1c12b8
  | 6, 11 => 0x9726f0069643a50e95b7667995959ff795819ed59531419294f48b3f9490e4e79477902c9442e2f4943ae17f941ddea193d9543d93ad2cc4938d2eb9937eb80693794ea99325af7d931d473d930e45b792d676829235901f918b3169912a0743911c88ff9117a16890f8d48d907d39d5905031c590364a409031ab058ff3b6008fdf97088fd2db2f8fa683c28f31d1008edb25ef8ed47d058e9681408e7576068e42b75d8df030768db74ff48da777998d69e1d48d6745628d3e50bc8d259f0d8cc75e008ca824cf8c83f8ac8c76f40d8c6ad4e98c3d5b5d8c218fa68bf4cc5e8bebb6668b32a04a8af1db7b8ab91fac8a7459a98a2be4648a26ba5b8a016f89
  | 6, 12 => 0xa304cd06a2eb2747a2b6cfaca2b6c478a2130047a1ae3550a180fa22a173797ea1183b5ea0ff13dba0fca56aa0cb2c81a0a4772ca09d2757a07f917a9fefdd739fc48e2a9f429f839f3b0b0a9f2eead69f0180dd9ef53df79ecdda9a9e9d5b149e7b792b9e2957839dab63389d54de909d3824d19d354c539d1a586f9d143aed9d0a80149cd597849cc9616e9c9ec1fc9c9a718e9c0899409be701279b52d6359b0dd4579ae1b7cb9a95a8c59a8835229a1b218f9a10e11599e5766c99e1ccf999dd763e99c6162d99ac4388995776619953c1c498fb232d98b6ebee98a8847598a02c6f9824269897df383097d06aeb979de8129790d5bc9739c8299729208b
  | 6, 13 => 0xaf0dcb3faea4f429ae4c141aae495cd2ae30e315ae2ff0faadbd53c9ada6db6cad9cbd8fad6b22efad58f0e0ad54f17bad39bea2ad23b591aca7d264ac650946ac5e3149ac401158ac389fffac31d9dcac1a73eeabdbe112ab1b1122aaf96517aaef51d1aaafa6cbaaa6b8c3aa748a23a9f29b7ca944d574a92e22c8a92b7524a91ffdd7a8f58e4ea8e0a6eea8cdd632a8c936e1a8a3a1fda89f0f06a82589f3a80334eaa7fd78a8a7f0f797a7ba7c0da7a956c1a753951ca750ca0fa725d824a6d151d9a689f881a689b3dba5a4f603a59251bda58cbf82a563788ba5076053a4e5cfaca4d98933a4cb1d88a483a891a3da49b8a3adf24ba3583023a31ce39f
  | 6, 14 => 0xbb94e257bb535b43bb459590bb0265a1baf97802bade4529bab9b1cfbab92fbebaa3090dba88e31cba6c38d5ba67209fba2d3212ba0f9facb9f5ec8eb9d9ae84b9d7929eb9bfc0bcb9bd9493b9b4f489b9736f5fb972ba21b8dcd45db89ae6efb89762d1b88e7d9fb8817721b869af75b7e8663eb7c4c3bdb7bf4947b7540012b72e5638b652e896b58fe44ab58631e5b56a0911b556b4bcb51f892ab4f7fe9ab4c278d4b472d833b427bc99b3c83299b3b79946b368fcf6b3682d05b366c638b362f4b6b2e09d23b2bb88e9b27bb531b2260a6bb1a3da30b14f6cdcb146c7bdb0d681f9b0588846b04041acafe08b73afd3cab4afce7564af985204af96aa89
  | 6, 15 => 0xc9993a53c981e19bc8f204e7c8c66d5fc85ee1aac81f8e97c8037b87c7c28e74c7a3f10cc77c1925c74b6eb9c73fa86bc6e32d97c6d77658c68fb06cc66322aac65606aac61cc3a9c5cda1a8c5c18794c5bf74dac5748736c5692bb7c4efe745c4b9bd37c486baeac46fbcb5c459863dc40f57a6c3d9e91fc3c15dcbc3b825d3c36a9dddc2f3ab62c2b435f5c2386310c19d13acc1993723c18eba84c17fe893c17b271bc173dfacc15dc24ac10fce8fc00b1552bf9b4d1dbf317ddfbef05f39bed38855beb1cf6fbe9df0f4be96ad05be8c3970be7c53e3be441a03bdac654dbd934d47bd6f929ebcbbf95bbcb43c9abc391e2dbc0e6d45bbdfb473bbc139c4
  | 6, 16 => 0xda3f6721da363fe2da176a0bda0309a7d9e061f6d9d1d6f1d9b4e4ecd9b4d8c6d9ae9f18d99f4350d930c24dd8f87cb4d8770a81d8597d25d7c1ea25d7829712d7457652d6ee2071d6d7ea33d6cb7c2bd69b2eb2d631f18dd5f2b8e7d57e359cd57d8bc2d542ddc1d4cc3432d47ef07fd455ffb4d44516fdd4351547d3d2c530d32a0463d2f8d1add2e0fc8fd2c84910d2aa6745d26519f1d2170171d1877251d135a619d112f85ad0e3555ecfdcd38dcfaf19ffcf8ba40acf3876bacefca99bced739a2ce118e6fcd5ae871cd113a93cc8ba017cc5f1ea4cc4d0fa5cc20b838cc0aa7d6cb7175c0cb100c80cae84373ca7d597bca13d238ca0de3f7c9e179d8
  | 6, 17 => 0xe645f086e60bb74ce5fb13d6e5ae5336e57c54dce5486162e5262b93e5223ad3e4e63bdbe4b543a1e4707366e45e9b11e386c55fe35287a9e2dc6315e2a11aabe28fb63ee2800f71e27c79bce24a7d69e21e3cbbe1f5724be19b9b5ae13d3016e130f235e12916b5e10797a8e0b36170e09f28bde05d5bc7e02c2911e025acc1dfe98311dfdb1ed4dfa9aa57df9bec01df878baadf3735caded2f50bdec44907deaba4fcde59e6f8de5659c7de4030c5de3b59edddfa8a64ddf9394cddbe502edd672103dd2e4048dc572ccfdc4a21ccdc3fd92bdc0b00b6dbc130ccdbb01820db9adc85db83c0b3db5bbb53db4b17dddb449a95dae8565edacd2385da9279a3
  | 6, 18 => 0xf3c1a38cf3b6b8dff3a3ec26f24a8a18f226cfbef1e57815f1da8a92f1d2df89f1587ac6f11d1603f0fea3d5f03f79b7ef945754ef5c1248ef206f5fef0b26c0eecd9d3ceec501ceeec40143ee9a3e45ee9056a2ee591f9fee25bafaedfe8b15edea631fedd0af98edbcef73eda33940ed5d92dfed407288ecca297eec781e65ec57b090ec45beb6ec0049f8ebaefa78eb905554eb8a6713eb89e088eb776096eb425b79eb3178f5eb243947eafde500ead69ea0ea7f712fe9fc872ce96adfeae916f631e84d7c5fe824cb82e82492e3e7e3eda8e7de3c41e7da12fce7765d78e76af781e718df22e70fa72ae704235de6efe625e6efd524e6892fabe6722318
  | 6, 19 => 0xfff4aff3ffee91cfffe67a7dff975a82ff854910ff381ac7ff0fa4e5fea8ad87fe8377dafe1ab73cfe191fb2fdf80402fda3951ffd4f6edffc9732f4fc8eda18fc7971e2fc7323d6fc081213fb0d67e5faef75b0facd5a6efa60b367fa01e3dff9d87793f95d325ff94a3a3ef93294aaf9287e23f9219bcdf905e003f9053ddef8d5b6f3f882a432f879feacf80dbf99f7c9b21ef79d5ab1f77c5361f74144bcf7277d0af6e2df4bf6c9e178f6849a73f67be79df672afa5f652dd9ff641cff4f60776e8f582c2c8f55e1c51f51dec03f4d5c5ecf4ac8325f49abda9f4881ecef4494456
  | 7, 0 => 0x275849e82747676426d2e27b26b500b0267fab54264b221225744f9e21db51da214c6644204ce38f1f7c0f2b1ee62d651eb9d5f81dec13431dc3af571bb1da701b56082419a66dcb18c456a218b675471804e7bc16fe44cd16d39e6616463ad9163958e91619e36c15e07c8a156fc061133c174a129cf0fc11f3356d11b6feb810c9375f10c692c60fcbd32f0f9f7bc20eff21c10ec7ac510de22c090d603d620d4089fe0c99170a0c9289f50c8f8ce20b5e997d0b281df30b0d3e1c083b58230838bf6e080f00b6080324a107715fa306c6225406c15cd7064f7d620629c0a7059b0b8a04e11b6403a4ab5b036994cd02587f5e023b7c8001d871d80043396a
  | 7, 1 => 0x4a7d49104a5d770a4968b5bc490f2e314853ddc147cc3cf7463c5ecc456314314515da1745093d4044fabd9644f41d0b42a4d7b041c788de41add2ab41ac8afc41682c4a40d4c2e94082b7d04031f7c54014b6a63fe85f393f2ed2b23f087e6b3e55aa113e3c9fad3da594033c2f2c4e3c04803e3b4a048c3a7cbc833a6b1b7138fce69d38eb2da8370f05cb36fe234736f7b8d134f5143734ab6a4a3490b0e33441efc13430462c33170ad7328a33f0321538483182827d30d8c6ee2fbab18b2fb477982f8e5a1e2f0179542eb68aad2e57c6452deafb612d70dece2d4f1bbe2d0b3c932bcc83902b8d307d2b68965329fd525228d6cd9d28b7b11127dd5e9b
  | 7, 2 => 0x74685c7d736dd1a172ba69b972b13d5d728c1fc37284e5f0709df2ce6f0a97d76df76dc76de239ec6db4f8616d738d916cd278686c737673696f52e968cf341767f6157267347f4166a04211669c8384655fb6a16529033c6505540265007d2a64c2a1836304fc6862a5bcad60bfae8a60921c7d601e48095e948cb55e5d17965e56e1565e2b7e095e1f4b135decdf255dce554d5cb7dc245c4358d95c0800fe5b9ef24d5b478ae55a81a7f059f4d09f58264212581a250b58155f8e57e2781e5719467856f90c6b56ccb4fe54c0ecfc5494958f52feffc1528e11455157cf375089a9ff4df35b904d54d3a94c8498174bbb3c214b4bde274ad47ae34a868108
  | 7, 3 => 0x979de81296cb22e996c7b56e95ba35b495b3f9e795aa51e393dd575c93b1d15393787a549374892c92e7664f91ff33659179b1e4916e546f916a77719141f5f090cb0ee8906a98bf8f166cc68ef976338d943e6f8cdcff488c8569708c26b56e8be7ff488b32a04a8ac78e468ac2c8c98a016f8989b29a0b8895658688630882880c489487e10ff687271ee186b9d3308630653b85fd3e04850e409184dfda7984a4a26483a833048337133a818518767f03d98a7ee4c9277e7f6fcb7deca0477d1800dc7ccd7b8e7cb5547f7bc706d77b7659437b5fe0e67a9c241078da62207878e1b378090367776ab97b76e7eac776bb935a76a859d575d049fd75cfcb6c
  | 7, 4 => 0xb4ce3527b3e008abb3a0afafb36758b0b29a675cb28a5633b2517993b0278771afb786ceafb2c151af9bf0daaf93ea70af84222caf3f809fae3e3fdfadf46327ad5cf1a9ad311586ac1fffb2abd77041aaf9db27aaca5296aab66ca2aa8edb3ca9ad1fc7a9a85a4aa962e3a7a904a889a8270bc2a7e4669ba67e7151a650ab2da6407c03a62ee4aba62453c0a544bec8a4e5cfaca48f84a6a403bdbda2c7f440a292d48aa21ca4bba2130047a1bc92ada1958652a02e17639f91547c9f475e479ef53df79d4afa529d0f3ed89cf12cd89cef1a329bfd17b49baadcc79b89bde99a74054a9a47addd9a44a59199ffdb2c99f2e1fe99e1e87c98d6bffe97b565bd
  | 7, 5 => 0xd6beda07d6b4cd4bd612b6f2d5f364add54d5e5cd4204ce7d4191629d2f8d1add279348fd1f4c782d10a79aed0d7ae80d0c273b1cfbca813cfaf19ffcfa6652acf600c8fcea83d2cce4f93c6ce14dabfccad6bd0cc662034cc0ede0ecb100c80ca0de3f7c99bfe23c79a7315c795ad98c6b0cfe5c6847878c6330426c5ea55e1c5cda1a8c4699104c4193c32c3c15dcbc3b07b47c2a3927fc28d1a22c1a4b069c17fe893c009f809bf363ca3bed1e104bea2891abe623699be012b86bdd4d419bdab1f0abd4a6355bc7c23c6bb1071bdbaff8f39bad97facba4a680db9f5ec8eb90b1695b904bdddb8c779fdb7989143b6cffbabb631ee78b5ed04e6b4fb7aab
  | 7, 6 => 0xf77f7000f70f6671f70aa0f4f6e4c00af67be79df4aca09bf490117bf48a2ae5f34d38eef2fbb2b0f2cf5b43f1e3a5def19c03f3f124f1daf115197ff0da5903eff19a92efc58a0aef7eeb65ef119fd7eeafd16beea23994eea04230ee9efd09ec3ce714ebe9d19bea4e3e79e9f601d5e9c6e66ce99a8effe84d7c5fe7d99207e797c824e7895171e718df22e640298ae621e282e5228cf2e5223ad3e4f63585e3fe4f6be3097015e2d339aae2c25726e171decde0d1f76be0c13591e0006a45dfef87c1def91588dee29ef9dec25b51dd789f2ddc51691cdc1cdc17db31660adacb947adaa5b390da3f45f2d9f6033ed9e520bad86d9421d7c1ea25d70f1a9d
  | 7, 7 => 0xff35a748fdfd34e7fd89ce1bfd68232ffd4f6edffd34185efc0dce55fbc51578fb3ca939fb1051ccfab9f06efa9491ecf9b78f6ff8a8b3abf89ee378f7e3568cf7892ad9
  | 8, 0 => 0xfd6d7d12f438b0ceef945754d1229a47c872f5e8b0c2758f8159b529616ad6cd5f32b75e4a8681083a2c7bed2957f7c720b8053b1a3d9d9112ad22850c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x76
  | 5, 0 => 0x339f5622a0f1b04d0c72bf8107a31405bf16619157613289bc270585c4a12831491816e48c451e0660385410df5eaec26614e8981ae988c241707753b806fd779c0ad19801b1e0b6
  | 5, 1 => 0x35b7a06622a1a5e607619d8a7077b92df46504141c26c7401c271513c2826e60ab740e813b411d62787c081a2a87421766b09bc9d0ea128061a070f9da0853071fe0a6c7889a2f08
  | 5, 2 => 0x78994ca477181cdef17a104c007300940313810a5c4274b8597edd833ac88ed8d054d0657a9acd6f10a9a4c6603d158160681036230729be5a6bb13380964722440a0fb70af18707
  | 5, 3 => 0x51a220fc7b3a62654318a9fef828bbdd8e7
  | 6, 0 => 0x5a864000e058257625128693a03000993c1e028a402a51514c4a02598942c255c1214c012d018de7742804028252b68800753a542c404b9ccb602430e5760516070026500068024f
  | 6, 1 => 0x7018026535b40be58570044a640d8942c13053080202050143c08008680c055b1a892091501c54260e02d8840130244aa93b800ca260d8013a00000081c973006d4a2a0401954a4
  | 6, 2 => 0x252144e3c02ae40026200940c0260940264f5c9540a7307004120722000aa19350150cbb0d894b09d4d1780c820229982000c1bd0600009400a53012d04a085b9303401030586a05
  | 6, 3 => 0x40020546103b5478c4330945e6013818d605400994a0e4aa6c14261e0181202298680e011d05860d413ae4f4204e82cf81e281ac349c0f3000c0200809920e03858341329810142a
  | 6, 4 => 0x139980a06048a804013a01c3c65100e9689700a7c38015f1c8f4010281810024a815400804818545f0281c846b5b9080034099f4e807298140e6a22200321a038242600138440c16
  | 6, 5 => 0x62a6150252212d26d102a9494270c2e4041b1512c4e2a211acd2070d9401005030192e600d8145e2a1306d6cbe030240a0213140167f60110a6c63b2d9040912818d61e202902009
  | 6, 6 => 0x2a940a694eadcf0013a2844c795d1a4ca0e01064a00b3781d00a20b021769b629a8c0250f14d4a53328008865029a90625040699a530d04c8a6b378a98e601301c7cb12a8689625
  | 6, 7 => 0xb001740a2806c3cc00b06ca602071002c08031aca61327818c0a55c059a4962a828146b13894381a32af962072587c38205c00176ad03111740534818f00803311b00503980121d
  | 6, 8 => 0x39ac4e07030794a07150a8960900b40040505000a001298954605008591a002806c0ec532869761a2b11088a512b000c3365358601a00a18f40002818004b0089cfe5b029803465
  | 6, 9 => 0x131ac36b900ae0340a17870143c029103c06001f0f20e30294a67813038362000898ea075d304d21c0394c0c4200994167e5c89484bb0d0a8301e028dc0e2404804d42a0490cca80
  | 6, 10 => 0x1301d966e02968865752928f4b10386c122635a312028040680852358040018042ccca1a328287816358597e532585c4a59010940e270306c26c95a2600c091fa0002691281c0201
  | 6, 11 => 0x298953c2660825761a02898140d3b8e84c65420183042010a80401258a9a8b80f0240069220d0420a028144e270b82c92440289c0a0612a7412500f01960054ea1c36a10335c3e88
  | 6, 12 => 0x371383c02142683c012c2ec5e085d004d25905181820752a3c2abe06078348e26078e6203004d4a05040884a02262e44a29300149a010f291a60022304a099099e4e8c2450819884
  | 6, 13 => 0x3e019b2011496c240f0006c12d3591ed0cb54e01c4e5c5d898007b132ec1c01328982c146116886012b8004c4f13ae4906503005761a0e9ad7ca000015701a16860ca2510000022a
  | 6, 14 => 0x36818101a5da980a500e02002010b81428165525438a40280040ac4c8b44a570481984640286810202c8580a000d80410770e2ed086503014e2000d0200e7e130003802009102a09
  | 6, 15 => 0xa61840204a5c0007422884abb00ad0a6b9010191608290e8a607150152e180d1bcc21a029b80a4c4d0180ac803aec0c016786cc0a515078b6255f01438263ba544a1703110a072
  | 6, 16 => 0x46038002612a484e204a814f001008f1126f5a1e80c0503814d61c04960d607600e80a6f0f1740c253882c124a3f2e04a025401c987c042640a010782d385c42181227b04879b665
  | 6, 17 => 0x4a6520d9ec0adc0b0041697010041002028080e021d128262002b5854ba0089960260286c0ad30391008180302508533584c02010b0380acf28018b8720b1b42e500f2ed4c09
  | 6, 18 => 0x37b14002a1001c26083a0144e0e1581c261a6084c64600ca9416a14aa904a6b13aec5427040200aaf0f0053c060f01cda2a5207966312433854713bb1c108551114123a0414c0c27
  | 6, 19 => 0x505d80488080d81802270d8189e08558f000af0f2e41e165d824100e129956c201c0680c13051900a36118185405300940c7d129ac023c5b1ac4c94248701c2a
  | 7, 0 => 0xb8140030078040a001e8bc16200004c0c010009c0a010c8b83834040843c08058140c010c80068211d84c02271800c0c130789c3034138841013180047617038042e0f008105e02
  | 7, 1 => 0x703827028bc383d0e008020f05800383d010140419100004205008b81e30170e804211e8003c070c0f40221000047a0f1d8140c34000847613178007427180005e010e070602f
  | 7, 2 => 0x138645e0803820002f1e0c0261c1783c4e1a028e8021c0301426271e82c0a270c8f07605170b8261c0009c042f000140c050c0ec0a19008d042341083c04271d8c0260f18014000c
  | 7, 3 => 0x820022500804000f0e01834050781c003d098ec682f170004e090e0247a060d070043a02894000b0280434011a0647a02000142605138004001028080a05038ec0234108680013
  | 7, 4 => 0x98181e1c0589c78190e01404000084c0a2e0c8bc1619138247a180c8184a1e0e0bc02340d020422e1682c26080d06450000989c5e3b008c076090002474250402004090e0f00a05
  | 7, 5 => 0x98245e01128040000138f45c19000f4021c0401400131385c16010086426011a0844e09028044a1a0287004250284c761a138bc68211804c003c028185c141389c0001098707a30
  | 7, 6 => 0x138b8021c128704e1905880003d1a0ec1619000785c2f00864003b008f4001e1a08402130084c1205138800a000c83c4a0701000601a02804382f170183c05008702e00028704a13
  | 7, 7 => 0x30098b80a010c00826080403c3827008001208
  | 8, 0 => 0x80002010080402010000400010080403
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_153 roots_153 8 s ws hint
  | 3 => checkCutEntry dom_154 roots_154 9 s ws hint
  | 4 => checkCutEntry dom_164 roots_164 7 s ws hint
  | 5 => checkCutEntry dom_176 roots_176 6 s ws hint
  | 6 => checkCutEntry dom_179 roots_179 5 s ws hint
  | 7 => checkCutEntry dom_184 roots_184 5 s ws hint
  | 8 => checkCutEntry dom_186 roots_186 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_187 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_154 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_164 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_179 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_187 goalM u ys) : RunD dom_187 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_187 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 z5_24)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 246 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 246 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 (range_split z6_144 z6_168)) (range_split z6_192 (range_split z6_216 z6_240))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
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
def RootG (s : Nat) := ((roots_187.map (· &&& dom_187)).sublists.all
  (rootCheck dom_187 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_187 roots_187 goal_187 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_187

theorem low_187 : Lower dom_187 roots_187 goal_187 10 := S_187.noCircuit

def dom_188 : Nat := 0xffffffffffffffff
def goal_188 : Nat := 0xffcccdcdff505151
def roots_188 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_188 : Lower dom_188 roots_188 goal_188 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_187

def target (x : Fin 6 → Bool) : Bool := (18432333659556041041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_188.testBit r.val = true →
    roots_188.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_188.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_188, Avail mask256 roots_188 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_188 hfan 0 roots_188 roots_188 rfl hsup0
  set out := (execN C.gates roots_188).getD C.output 0
  have hout : out &&& dom_188 = goal_188 &&& dom_188 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_188.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_188 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_188 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_188).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_188)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_188).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_188 &&& mask256 = dom_188 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_188 = goal_188 &&& dom_188 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_188, hd63, hout]
  have hncT : ¬ IsConst dom_188 goal_188 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_188 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_188 roots_188 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_188, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_188 roots_188 0 roots_188 from rfl) hwsD
  have hL := low_188 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127020__k11_aux

theorem PEqualNP.Outside.V_meta_127020__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432333659556041041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432333659556041041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127020__k11_aux.upper, PEqualNP.Outside.V_meta_127020__k11_aux.lower⟩
